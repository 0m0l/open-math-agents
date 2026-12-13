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
def mode : Nat → Bool := fun k : Nat => k == 4
def answers : List Nat := []
def valid := selectGroup trial answers mode 7 2 8
theorem G (xs : List Entry) (h : xs.all valid = true := by
  simp only [List.all_cons,List.all_nil,valid,selectGroup,checkGroup,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, valid e = true := List.all_eq_true.mp h
abbrev g0 : List Entry := [(2097152,[]),(3670016,[0x28403ef7f48a4153d75a66]),(2260992,[0x523732c60430c2876]),(3571712,[0x804d51b8208912]),(3833856,[0x408001313d9ac23f675048c041089dafc814742834012dfed8a0801f8640042f1c8387611281d9753a2921419b8fc8a5114490c54a928105180125f6207ebe009ada82572802eb18003d9ea10cba865ba8c6]),(2113536,[0x8080bdd5cd4228f0a74a62])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g0p : ∀ e ∈ g0, valid e = true := G g0
abbrev g6 : List Entry := [(3162112,[0x92c74bc00300f2868860001257a42]),(3686400,[0x461849835deead21583e8a3c8381ce8a8f07b0a1450696140013d9a51244a88659575e005c6f622483c11c834cc7914470083176144a4a]),(2244608,[0x22292e428704e]),(3293184,[0x400672d9011252de]),(3817472,[0xb101ab8ba122dc5b3d18a0001313906a4848c1dc5a5352d1d4032511c70c009f0f902a850ae3619442000d79f22155302000591e61a104542728133f6a5c2b9e8544203f3ac74b6]),(2277376,[0x2111190e7b0e398844e62338049f7506d54c48620a8c774488648c6141b201253b1c6042003a51c8548b2ce9c88b0a52a2008c0f4244c016dfa4a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g6p : ∀ e ∈ g6, valid e = true := G g6
abbrev g12 : List Entry := [(3325952,[0x12a3a2b3f52928037565004084811b7213b118706a8212a1be448f9d0a21809411439cd4cfa20204805a3c0d13401591b044918e889c4e812]),(3588096,[0x18485010cba23928cf108440235d3f22c45028c831791b90a222acbe6c140986004cf3ab4430004969d01201387e802214001f6f46490405b1dc589264731708295846]),(3850240,[0x909188e9d790a2d126012a822868a85b289054100486d7c827222052b7b9043120de44cdc84a41492d4220039aec248120068d2000e2ada06a5043218e6b58900ee19a8154806,0x280042935caa00a6126bd2a42284d87a1a502f5d32800410001b03428e03f0096ef3400a11429133772f4129415b11112c54b4680a2852f54834610002b06908830922]),(2098688,[0x30a401d82db2487ed3801d89a8c6]),(2885120,[0x2242f3daba5362000441f42a]),(3671552,[0x5018d18004687441007f3dd2051bb7a40409173002382e8e88420061fdea25485271ed1450503060c544803476d404221b569a3019a00971a834417eec01223d39250ca946ea2c8101fa1c02])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g12p : ∀ e ∈ g12, valid e = true := G g12
abbrev g18 : List Entry := [(2196992,[0x284b634be869280031ecd2a]),(2983424,[0x11471b23e008d3e84e]),(3769856,[0x6661d0a061146320c5bb4620039c6d9ee489484480c9da0730c01911ba308613024487ec00246eec764509007bbfeb11021246888c95411019bada484688600addeba856]),(2262528,[0x11221490dc85801393f404a8a0051b9b00a25c186a392a21c97591487605236a1450d78c50d5fbfa8726142412a4027bf4510d04c2d7a5a4a7e06ca9a8f145cab7ba804224895a]),(3048960,[0x98ec700216744201d90601075424389f4ca507089409db60085fc8a50e93ba2541081520e74250409228178f9b391c4880012e3508949125204792c72091240a000069ec21454039f9e42a]),(3573248,[0x50958a474a9180950802ea4bd0a45ea436aa35145209c482c801973a0924622f251f44023a2fb31590e62ff981400443b66cd02281095094451ee])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g18p : ∀ e ∈ g18, valid e = true := G g18
abbrev g24 : List Entry := [(3835392,[0x88920caa1eacc2351cd1f9f745064b1ca10330a7a805237e3a22280e347b9024a1035a8000361ea5111cf3491c5004deb652622101284824a009d2da8155822a520406cba74217a8d452,0x4cde84000ab2d9618adc8005e8ba5480578c860886917212a4203ec48075844227dd3524850047af45a2eef4002db7902314894a08508919098a552c8ebc888801e6db0da408aa3d18600873ea02]),(2110976,[0x621ac46904a3802ec02]),(2897408,[0x16bb490b14006ead42a]),(3683840,[0x12c691df42c4003d1ea25207c36428344d050ac00debd53200871a252108ca2f461a40135ff4c4a192e39a0e3001c13962908165f8bd0440989f28e6]),(2209280,[0x604282a693462]),(2995712,[0x2b062ba8018123a7a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g24p : ∀ e ∈ g24, valid e = true := G g24
abbrev g30 : List Entry := [(3782144,[0x940bfd0bb1e50575350d494f742a4b48cb2082b28aa3b10a1d40caaf639429402523246c8d14635040008c9eb8a15136ead412]),(2274816,[0x403b3f0005abe41b48539f082280108d0162301a2a384146485013790e4030c77a301020842158453d98941143d28a0a80c4885142403737a3142737ca0940929d2a]),(3061248,[0x10c2857a1008cd6a9d5045b5c7c85112709add2ad0850267446d82aba6e687bc7263e868a003ea5ea1d1421741b61a28d7a463220c4d3f50611430107eda182429c3a]),(3585536,[0x54826dd44845085908cbeb84493a400c26d7222045527e8023e0ce9294184a079ef904506b3390504886449d220a428cc08306164ce63842d2876]),(3847680,[0x6808a186554004b73e8921e27d7042bd678204c422852b0ac43054e8428450431600704b189202fc2e001feba91080ab8ea11f47229c4024bf415004d4e98d0e4ab001b0b602,0x224650921550c01532e86c610765b8761034a2e000ab5ac3412076c5a8144a28501a30ff6414a08028b55fd2065151594505c2d6fa08a092450c2ef78016f762960a0000827a1484e10e003457c84120257f9e43a]),(2115072,[0x3113ec280925f305094200156ba68801d63a8ace0c48a1d2283499a660c32282c42d7307500ce010629182891100eb006d810102539100340700076ae441001148d5a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g30p : ∀ e ∈ g30, valid e = true := G g30
abbrev g36 : List Entry := [(2901504,[0x1024be61411400034b7427a14eb66100073872294a0d556d088117b467a1100da7f906c8074fee251105bb483504a1619c8a4a000911d292149251a241ddfa7b056]),(3163648,[0x8009557d295000f377b011802374b61a805f5610444708a010f1a97aa247a30a243225a18c404c64d8e889057fe5a28f7e461a5451a08da10b4518e]),(3687936,[0x2805945c8016bb8095cf635842613402da09a28e628d54ce000e9bd044053568a223cd7a384222f6481045238a4840058dd98c819c7c80a5049309510945710a77321198208a2642,0x25000d217a32802a32fb12d45405042331e398572118464d487504aa24594205400be5db14502085000db306cb7ea025c6a0c840fba44b108a4aa82000130ba12304687e948a4c20802]),(2213376,[0x128630b5868a352cbfea1140628ed42413cc020654a4400cf235e250004b13c8b4aa224419788e40a22040a9f97ec01400891f529427203401a8a6]),(2999808,[0x22000198f4021102200118750650506c88841db3a648147180042cd929091889514252b4c840b0a3a531077a84200a99a57da1405867d173200896d98e]),(3261952,[0x19b18400a35cd11a05a4800746e50448a2d210ed9840587913002c09af792006d14e4088652a4260ac0c41a547441d1aea0c8408ef434895034c2818000344ec86])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g36p : ∀ e ∈ g36, valid e = true := G g36
abbrev g42 : List Entry := [(3786240,[0x832c7c003bb7414e161515ca88893b90c42103089008cc734a3020c2718924407ef63229048f69cb528a0aa2284e2072c7d20506e017973060a21298675d2829280008dda7741e216cb6,0x1005956a10b01107b4a8c89280578ca12fc885ff6e3d1594504308a1003f6d9098e780020ff4808024c2fa15918992500287de8c91851091a480a7b06a0540e7278c10a284801d42ef4c50c4400a979f446]),(2246144,[0xa79322bf40301237fc8b4a48b48d35250358f80285bd05289a084506180845442a1a481091128000bb1d1b261720b0bb229aa19b5d71003ecfec42]),(3032576,[0x491196002d0896e6bec871e88801902bd3b4295313b01020a1162892449001069ca1da803f041d3d24056d61083035da3a87421208200062db50084404ee1e9841fe0260ee5006]),(3294720,[0x88ae7c821c5aa118663d0014e56c2238a2864e23f4892a24188182ce92fc94cd508cf0ca08c0800a52f28018aa1a5294600122bb05410e342a]),(3819008,[0x4a58a21608a316ec8906700641d8e8451452300830bc8842290e502700c11a54a120f0e86e388c34758b5528000227ee3844502f84218410f248210d2d4df91a8dfbcc141291442,0x4951d4552133c73d800cfae1085c14521c452a6ce4610301e46c77c8073df908e505f8d8ea51100bdcd1221647a084050f6fedc43c4a1add0e340200e1dd0d8b9af0049cf208108103290148c6]),(2278912,[0x50d556e4782051a92450c40843cc141a88003242e829a04a8b0398002d7680a0a24db19310207da429dd6311a8a6248001639c891240b1bff4c9500f02dd90d1121910919e9428120052aabe02e442,0x890fa1b1d8c2100214b4872531205403257206482db51cb891849148410a097057baf4a912aa2fd9d7a158220442225650a190948521020a32437a3a2582088bae6dba42])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g42p : ∀ e ∈ g42, valid e = true := G g42
abbrev g48 : List Entry := [(3065344,[0x3000cb3ea08442e44196f75d3d22877317407a62612ac284f80b000c2fa8168149fd1475b00c843a2888502868d5305009ce3c824a0908a4e96a312624104283488002566c5640845149206027a171b24a07e73a868b6,0x28450410ac751e89401349c814a04628af0868ba2aa120d6b65e42181477e428c42118512426b3801e0ba8842283021015bba162e5fea59437887a2a4a88201723c00142f92064b42c0436650308a16a]),(3327488,[0x666b2149284483413a885243a9e8ea2d2feea0027bada164a62be24bb8026174b142892a445c91a1d14b490a8e45000ccaea29cc239c03a091114bc481c887e8440675d402,0x43214070be5068401357d254514f4b01e1475eaa98cfb04120750e905a8c105284e9c44231d1763be490a4889226797f429535ea03e3c9ba1ba1248fa72]),(3589632,[0x3a0010a3941b9084a731010245280039c9d22543308950518502843208881cca6c549682222827729409597175444de18412292a011008f99ee31281001b83ab6804367000968ec3a,0x45fa6d6111968449f021694992ea5e10430658953ca045480987dfc8f488a6a5b2daa681c5f51884287113a3663a43aa3b520182842206440015b4d8431ede85446]),(3851776,[]),(2097280,[0x1fa0ea4243002c7b82]),(2621568,[0x115d2a82])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g48p : ∀ e ∈ g48, valid e = true := G g48
abbrev g54 : List Entry := [(3670144,[0x1228b69fc7623f30422855204021c504ebfb3080a49c155d65824013051183030019cfcd2841908ed3fc51024d0f349020020ec7328a1577da]),(2162816,[0x4107dc00537e845049000332fd2]),(2687104,[0x13f72775140007eb3ba]),(3735680,[0xa50de35054228efcc851000817fa50966ce6900146bc110052074a324067997c590c6d540844140b96a5242400fb0d7e315402e829e4a1c4ba00160fdc61112]),(2261120,[0x8a4b9486a4769845d242aa2aa5019ae0781ea43aea7020286c8d40976541018f36f086342eaa50059b7c18ead1283111145b076e9d09735e9a]),(2785408,[0x140400383321410c05e9b8b49d18da61604d942a15a4443005100243faa1062c3a1000126b884210bc8f318942247603e0951484018b3a0203d2dd36])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g54p : ∀ e ∈ g54, valid e = true := G g54
abbrev g60 : List Entry := [(3571840,[0x20880102b9886b00174a1c508a49213d792831cf0134a402b12f98a6d0544bea11e542227a77619100340e3004a42985a6f96d0a]),(3833984,[0x1044da00405bea219cc00f0bd4201525a515202a06bc241114b1d39421202cb7fa02a4488805373d88984ba218316e2c01643f9844601d59fc9c400133ce60505e0b4fa,0x1476d3414160c9791d1a48c545988e418b20c312a68b2ae494500b4039a608002a17444a09a23705400263ce88fddc862b21055abb8a4400a98bb0e431a8978e70ea120fda]),(2105472,[0x2862094a33d25900da4f3082]),(2629760,[0x14a00242bf5128001a7b8a]),(3678336,[0x200b5a788c6dac29250003e23edab010f58e42b5072bc8a48a0b8cac0062b6c2730a183f39e0a4110088ad95556edd229cf97a08034c07ea90c02267d3cac0002a6f482a]),(2171008,[0x12400d98f62aa24e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g60p : ∀ e ∈ g60, valid e = true := G g60
abbrev g66 : List Entry := [(2695296,[0x8821357d8005e7cc6b4184b40004f7e402]),(3743872,[0x189805049e116c0035afbb91144418e461d017bdef9147989ed9c882208a0220b08eea563f54d4a03908d8aca030aa98a208008e2d141ba306814000ec39812485156]),(2269312,[0x141083045000317342c23ad115132df755f5624282a0c0bea9250622d3350dca98002377946244461964c88463053cd52]),(2793600,[0x1020228402837f220cf4004484e8198e3282805abb9150512e8421105d44dc84a5150242abc8d210008e9dc908805e7cff6e1951803756c1874d547512084b41376f92]),(3580032,[0x101885e8a8a24b450a248969a50742d334486883079a8620390af74943825518220034053e1006e9fec800bb085e57a00067f7864b041826]),(3842176,[0x89212498938c84bc0300271bf0b18c7dc84001653b29830691403c481648d3228e4905944a2ec8440082c785495124c39fbf68824152563fd01bd4c0016afaa,0x418c7a62461b59fd24ec8d72290a0406790bb101a52c002963a080fcbcc2622218312486095e9c521840bf557044202abf8842746288c208154be84e891061130ffaefea])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g66p : ∀ e ∈ g66, valid e = true := G g66
abbrev g72 : List Entry := [(2113664,[0x402043aaa85598cd4a484c0680089ffd98a1b20a5bcd882501150ef8569506044d5062a52223520fff44452018d490312a24662]),(2637952,[0xa8006e0f04491d002593f12308ede61e21146ab1428033a1c8695171a3882fcc6042458f47e0ca0c11028e4c749a213b486801bbe8d909024e3ea]),(3162240,[0xc00e40d988f9598444050478001fb7109012b50d08e83b21a06482a6bd5d06d270301737f05cdf8c32768027c2d5330d845246287fc380155792]),(3686528,[0x144880f798102460c744538450375a600085fe16400566349318053b2912a10455184622a2a2cc900005b7e8567db6013d83f1500777ea0922201b206f4ce1141881ceee8a,0x200c2fca008049c6001021d0511857b8fc520ea766c34d022244800253ff4c2978031bef4c10114d08a0008267a205396f0c42ba6e005c4b30210007f17304901878690a4c880100fd520075e6f9a]),(2179200,[0x145061d0823ef9818065401db64e8502c016418470830c2051fed8ec8c8700b10714c55d51a9f43246085cff4cd920414d1080c9b3f34425598880129b93586]),(2703488,[0x22311e8a4c224018e60d84444a2aa903970af1542a4a847de03f52110150522d302c564444012a5eca82004ccb44840808208cb121ab02f048a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g72p : ∀ e ∈ g72, valid e = true := G g72
abbrev g78 : List Entry := [(3227776,[0x9c790e3c564745061668803170f23cc0d7886368b04950d16f3309411448348bc8480768b8a2072d68c470aae9a14b41904882001d567b328680c112a08470da7f0e]),(3752064,[0x801c29f023484662f64410b018b4920455845140388df8b49212481306e0035b7ecc2083b30f65411061b6f7352800c9afb2518100aa1b8a4096bdb5184795a6152f4ef62005f0782,0x2208005436fa488991000419eab29cf5754091970d86250d9250000497e0421daee3c6812801b297d609ada5d951071566058c20024176311b2bf4d79222112]),(2244736,[0xa864321ccd62089a30a1221ad7b48b08a41a204c93aa2943a4907ad8c01b2dba204017d59010808ae8c12af442108512b40c81fc761890a]),(2769024,[0x4ae9206413e2912c3744be0e60d2e101fb3b2450636403c7bea95bcf47a8403c170f6860e04212c14427cd868401e0fe0290dc8b2]),(3293312,[0x30ad1410018d73dbca0b0e01af63bc1482264809eabfcc4480080fecd886d34f474984a32500eb323aa452112f36a25904c97d041fe8ca]),(3817600,[0x20572e6a8300c433b01230a32d4f8e4501244a2044c1c4a449b06f0026a6cc78793f12506995fc1c4a24aa4a2250d18231760044bdc5203f7d9846,0x8a1401068762124a290634504cc80cfc00acbe4104415d379832508a9417fd9f46e04047df9824a51580dde4fd7931212cd91b4a0056afe0a25e6302082b2fc38250b2])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g78p : ∀ e ∈ g78, valid e = true := G g78
abbrev g84 : List Entry := [(2277504,[0x9284aba54100f2c71c181bcfbea17cbc00641e22010f2e6ca1420adec071661801cf7d9e97c42001a5bba4b14a066cd7b31960631cbd010181460863bea8a,0xab4244f163001a8ee88802477e246100112afe2304082a11114456126677e08844ceda8044138f6004109c04b210600092eec1080230e621080d3ed88d161ac14082008ddc04a8f2]),(2801792,[0x14082ea213d010610736dd2a4a06207ca22400f50d1fd9200fad98125944c38e3de548c6610000b3fb87501795f522000dbfee9009b07466b10076572214e6002846f7608222892a1188e,0x1425abfdf073234cba2fd9d420141840403d1ff209841a8ee9c8ca013d5e360319d6c85a905974c220983bc1f222456111000d2be890320c3226e10b2eb613811114c76]),(3326080,[0x418d2416b08e0aae18c392e9094eed1793018be3dda822e8e0079a3b11623367cc061dc410422771144d2d9545514511000720382502277ba930009eeb642,0x3037f1940d66031f39a5348145778a430448250d9cc73540034ff20e62e008bfcd2400193b304a312d693141f10b020149efc5d181c40f800276787af09c031fba634131dc00947cc22c2554b101706]),(3588224,[0x92f8c491108a3e90dbfc037ff550cbbd81866537febaa0349fee18208a5dbe7f2310041a47530a007bff0a21d7a74a230cb88c00207f808708ca8afa80574bca,0x28a06541f331400331f87888913109c4261e4934735c20b2185145950a004c1f049293fc04867c9764a86020105ccc4222056f2c6625928e2406c96000fbbc9a0b83be6e]),(3850368,[]),(2098304,[0x14020c63fd4208672])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g84p : ∀ e ∈ g84, valid e = true := G g84
abbrev g90 : List Entry := [(2622592,[0x10940922b0e0b14006707a2]),(3671168,[0xc28463d49081a22e69800c1de8228045bf8434f7499850a0e22880051c75622917355da2624a09e42f0004a4f492ec289b9082678cc52]),(2163840,[0x85af74d46294e]),(2688128,[0x80df3b284a2]),(3736704,[0x2000560f02d49b80510a4409a2d50368c120484c456d515241010c04400ed1d461640ff98a0004b4721ad3b2081ea2fb9210015d26]),(2262144,[0x30a047d88a14125b6f002f1ba5a4cb7a58027235b09e484019bfd0a408f57647005ed9c060d40fbee500099be89284590e95802e6e966a088b5361a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g90p : ∀ e ∈ g90, valid e = true := G g90
abbrev g96 : List Entry := [(2786432,[0xc64880a99fd2900093374448974a105a96889a3c2e4009acbc0c25d0c94a0e96390003deffa8aaaa40e21da2a225a194fd62]),(3572864,[0x2795d0a4ad836918411b2ca1821000e75760820944a7c13a40e2fd1c4881df9cc95493644200ebacf9a62485d21fba084a2]),(3835008,[0x22306216c583ac89a0d3723c1d019486967b20a4840136c6ad92d72406357bf528255cd01e4802f141d190bd07448755a1f11501ba39b352605ac7b58484b3cfca,0x202d1e61d4966501597f321830150ad1fee9082d8d3b308a858236588aab3da1524d3187000a8bf252080083fc188954e87d0451928a00e23238a9f8f80117fe2416c03b358a0a34002b8a]),(2106496,[0x480016ede820c2ca]),(2630784,[0x5454224004bb38a]),(3679360,[0x424f7c0a822123b3003b34fa8156b800a85c9989424882013fb2f92508016bb56aa348c5fe85405af70430db40d3fe8d2800bc3b822480022b38a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g96p : ∀ e ∈ g96, valid e = true := G g96
abbrev g102 : List Entry := [(2172032,[0x20063c5d2450a00ca5f8a]),(2696320,[0x88a8405ba93b20a1250b1a6d2a]),(3744896,[0x8f7d003a83eea00c941e695150a8c490998a68c002a1ae88883c94444006317f4aa9206b43f0a9c1291400453ba28202a93a2e]),(2270336,[0x801337e9af495104081993da817f79b4427d904200d22cd96f510299762923a4330ca4440045bec0269b940859110865a220a4100041efa29fdd1422]),(2794624,[0x314489000460774500f00b70e26264e778b180c9f3a14848ec850683fd28555206457475100024bf9084295da50481ee4eaa848001b9b8a]),(3581056,[0x951c502bf474eac804d724fca293503b6f825000f4dd95044dbf04405a78bf9292830ad8ec008453b24a080479ec46a0344e00871d5418e7217a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g102p : ∀ e ∈ g102, valid e = true := G g102
abbrev g108 : List Entry := [(3843200,[0x30121ddd9cc20d0d289b77c0a218b219a3ad7a289522511d207ef7d615206c6e8127dd67c411c17f3044f74ac0061539b2aadc04735f146508a0a0a18c2149e782,0x67deaa96061a215b91a108001c8bc124536c00f44e6231382494135063d089038c5414900e9fe463884a5a505e7580249be2900b6274715250e45f10e8a1888881b237a130893ace]),(2114688,[0x24af42051cfdb514a28000ca2d72228111349444585e0d15d9451141017718b54a2499910adc80216bfe222880fe79340b52697640017f5e4450006009cc72]),(2638976,[0x14400ed5c9202b01fb089070af986112002925e882004140fe186020b9fd18e074e7a18d1880aada7ea1002e832230c4803d77483895121471509c03263a3a6275c0088ae0d10be6d27ac6]),(3163264,[0x2ba54404243d5080037a9d042411820036f6992120c3677212b48187118b0a691001bf114011171b43dc509eb0c32821810910b47d4a00b22ed2]),(3687552,[0x8a2decc19583a000405b4291284c4e3294029d8ffe5490408c424944401efdc54b1b628bca108240ee50328c10a110806c6bf2420804efefa4748c30aafe413a,0xa1001decf2686151d460063033377312c9120c10f77a6002d07b0511000c5bdd980009c8f68428002c1fea4280558a7e08c058574d2a0746d080b75d60b0800227ecb4401b47f8a4d3744ba]),(2180224,[0x1ee0c01a7bd0149452891131dc8888049074245e56d0610b09d000566e992800a48bd944a15cac9c12057232ae920619ddd1d35c944805c8998a109008ba37a0a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g108p : ∀ e ∈ g108, valid e = true := G g108
abbrev g114 : List Entry := [(2704512,[0x8888481889c4d0103867980a88001a3f54a0019e392498430a5a733ba21050330cb11e12ab112510009739c12035dddc20843d5760a]),(3228800,[0x128a98a61c0023aff2283115a0045fe420901bed39a604dbb00875e9530994c000362e81a02531a85c451490bc12282020d5f430a1e6254107133b0b2]),(3753088,[0x80810926884b10602c09c639a624984ded9c8082c20aa384e6c514124ebf4320c400909dc8456103255e30021144a2b04502dcd36c442300c7aaea0c4779244403d05bc1d09787c6,0x14007c1fb88a93a046284208002930d3be20210db11ac15164200466749899075884007d1e2100704e000c0bf5e61000f29d8af28f0c5c9e02ca7908a16b2428700100066cdc8d6]),(2245760,[0x221882216667c003a4360a58401ba01c848c754506130abaf042204fff4420c284e8db312840083de4901434bf3508499a6ad20c217420e688b201e2484a4c20a01635efa2]),(2770048,[0x211b74007713d0608050463ee914124aab8c61c82176128d06e4e1144a3240d7fec5098eab00125dec3088c2a240007f7dc228ca]),(3294336,[0x2140b7ca99825192ed96619314c8043e7a5442500040af7521455a8016eda6ca89d085bd220968c00cf1f11004293aa249624323b7e6942e99233092])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g114p : ∀ e ∈ g114, valid e = true := G g114
abbrev g120 : List Entry := [(3818624,[0x11405de6bf08174ff8329bf30c210f361e59141105a0bfa280bc46924402e577d114250ca48c41015276002d9dd1241d773e9149669346b411215430850a2,0x11018440220301f172115b214284a20a082a852c76deaae14151c48661124d88c79aa8c6a8580d800b6cf1649234b9d2aa46090c42]),(2278528,[0x22002440fb440129b8c7388024a790a04ad1a72194918930849000d44fe8c118c8848a624141a80fd1c41002abfff1508276d1969fb0c2c7d118400c78a229250073133da90053efac6,0x1142ba8b3501107611a258300c218b4a01da5d22820ab8e6000815e510002303fa210512ebd8c9258228488605a8500043bb9a46000a3dc4c00abfd224629b773f8211800302f76]),(2802816,[0x22a00505ef46107f59e68e75c4100865f4d619818024a7b2500f107e05042152248c526428d9d14735ea8ed3c846725d30760f801bc3663d8c3e4b7e044de8c92a366260b2,0x27403666392460f6cee00254bc1282ae99204045d4a0248f0005abf64941a6b839b90011a9d1310816127d1909d40c0037afa154c801067ff9b948a222a84a010015cdd551005c13e314e5082]),(3327104,[0x50a84a9acc19c842579a848924550aaa5e4a20005f4e6888c5da271b7c924029bc6952d46c5920f847330486d9134200fe4721a04c3e,0x1410d1126250924245fc868a805883ba1b242823c004abf249600cc49b922110f65bf7a485fa04451102fa5c834a001085a00ec3c52418c2309c495208902e072699e]),(3589248,[0x11a1430db379d045051602260d36125160130c445860801e25b2d246130820c2a4a525524417c8be6401058ee98b046cb07d43b0f6101313e8aa,0x907c8f30005dce855e49122354315942b966454460e2c4914aa5fe3112a9001645e52846106011813809a4c0015579a114019724f6a0564ef7de4163fa9a]),(3851392,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g120p : ∀ e ∈ g120, valid e = true := G g120
abbrev g126 : List Entry := [(2098816,[0x44081396d6f304982854901b91f91e3ee0030ab92269300a13d3522566b0009e3e92413ac104cf940760a114588085df4a911c93ea249cdd8f54440477c80093efe0402088d1a]),(2623104,[0x2880174bd091f301fae819c240021a68911529a20119d53652a14224a080051a8d7880200744c9551002e0af76490ca48075d57565440a120612a]),(2885248,[0x636e50c544d994d848900d218002b0702298ad86f9085e1c4c40465f40d1127e82ac16a52106184449097b1986203d9dd1c442a0ee00129fd128004343a2]),(3671680,[0x201a1a7d22821091900b141c86202e39c59228482128d6831c2112b984408943f89f6b405287012ca58123a5d93fd6a14fe5f59a2f9008105c16e7fa2,0x228a93ac2028d3d14a8892246b849742c444005b4bf262188c7140808c27f85403a3722c21c024441da65ff52234e8910c011802221cd280ec860099bff7a40c50505186]),(2164352,[0x100d79c8b296141881252c4911106091840461c66ec00252fb2510210a2f4c302def40007a3d021c010574411395c58c0117b792a28aa]),(2688640,[0x3107f32a710cd4d8eea0a2264b18a4000a92e52400f4d904492179fd522454801c2ff4e622369003daf3480017bfd1a82266260001b1baa])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g126p : ∀ e ∈ g126, valid e = true := G g126
abbrev g132 : List Entry := [(2950784,[0x8f9006e75d99514f213ebf072804f211d488657441b901206508731200d53e29285110c021145b5088c10400fd6ff941508e25800e9cd92444c0004b3736]),(3737216,[0x288192bb412aa2293122e901529d572466ddc0159dbb291a3d4ffa8ea9eb32225cc36d0e369a5222d51422ba71b50ed46b8b8d5a88a3d0f844a4aaaa,0x2239ac006fee240884e37d1802829ee89544109b680f29985c2180a4a8400758e092489820000fdbb25091b010da1881400a3c76335041675d090662]),(2197120,[0x3093c9229a006dbe88800f961a844a2285215441243892b08bd00010bf52923563d8d334ad228060f5f1093c3a2]),(2721408,[0x1205a7f74c08926a42850a5418349416055bd7365211e40ae452810d5ef8b500c81df8a0c21451b10dc001557e08a30c08008341e08404f8a]),(2983552,[0x9f4b7d120907e500029bf266280276ccd86e50351cfe8a0a427000c6cfcc210015cdd183f6ee845309d6069ae5e6398974444c84404450fa]),(3769984,[0x5131230c01e32fc8617e004e6f9aa801104f08105752803721bfb28204be914420393cfbaa2808041e7d050e1001237b82548448a00eed3f08c0827bdd413f3a8555102027df06,0x28479d63224d50c6bf1e9ce402907756880c998000c7ff96912809051b3e1024912a013483c55145211f0ba65e437af005a4f431c9eec2b00fcb5d3555ae593d125000bcae40a49466])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g132p : ∀ e ∈ g132, valid e = true := G g132
abbrev g138 : List Entry := [(2262656,[0x45013f5bbab52032621b1d2504367d74224a22ca0318f482411535477874c105ea8ec85443a583528c2494922a08c6da48e19904632202cc772220023f0fd2,0x4fee50ca4002605da722080c73ed14843088951000492e89001920bd249180772eba452649042a73d86d502af3e6882923a5991505ece77e592202256479204edbc250a844f5c1d74ee00163be2e]),(2786944,[0xa52f44049e680481bcc121007b44f28800fabbdd12900cb8efba845040aa422f213ad23500353f3493111175084e87bfc03cc76d28432e7310a28455852132112886,0x1031af40aaa3a2400d9f4f642ed8a2e91045950a145f8d04b37c6900fe73e69600818c9242cc8817049c21c41f380407f664127dc4521261295048dcee27ba]),(3049088,[0x8a211f7a311485055e82f454400236bc1508e1d1100a3a5308a0800040afed5049c86002597d92282e075b4291800eedc440448a30c30920302f564c545248200ee2f48fe9d18b1045000392f36,0x1226849a1007562022b3001bb7602219d6e003f5d8e55149c1120009adf1a0e3ba58b29243549c0044ff522279e44050d37c8420e9b8923a500ea5fec12018e1fcc62a5d40a8ee]),(3573376,[0x24441d425d284828057075643a3c01f19d391823490800d8bd55efdb40a9314011e7e1ae34eb44a813847ca8c694c50e9387d60d51d4aaa30e,0x9455abbbe191cae82241b08805bcb688889731e9427c8317f3202f51a24a12601d7da950029ff6490145078282dcb30b211246114416daa4ee9600a7bd65140b7ca9c9515130885d574bda]),(3835520,[]),(2107008,[0x6850d5dd4880028dbed5016aa2ec648801413da24819a5f37e4940013d7fb63ec4002fe7e0900131f38a902ba9ce8c8043927d44508a20890642])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g138p : ∀ e ∈ g138, valid e = true := G g138
abbrev g144 : List Entry := [(2631296,[0xc27e247ed5011fe3edc4802ceba2a440109b0ea842001909fb225a3005dcfe860d05015aeef98f54d88611d171dec448cde4410844e3882191001e87a0a4089cfd742896]),(2893440,[0x4aa88218000947eac8400572b650a0870eaa1963da69461b12f92a0848a90a8a5910c4b254a46084b32a8a50a1f6]),(3679872,[0x261256f401d71e584030d275d193bae88607d1dc8608a4ca23874c701578e8f2807ebd838eec612455baff4508a083beb7748901a001724761e86af6c69494844b0aa,0x8376ae0022f7630900387b92218028b4e7e4c455210429361ab084413a9eda93484250191f938241a613cc1b340400162f725092444811048e8044006beff3511022288a]),(2172544,[0x251060897bebc910031ece4aac26084603203c43e5f4c23238e2dd484bdbd52402d53f30ca4a242bcf203f08a01004ad0428f6]),(2696832,[0x288880fb9e7868026fc7b2400e593c84ba50643b500f249e14080e0fbe85c428510412200d0b33d390419ab1d142fee94745ad0646d283bc5aeca31edede]),(2958976,[0x180b6fedd441119fffc490800e71e093cebe51017ed7b9112aaa9fcef6003736410003f3bb2de2200b108d8c404ed4e888c64426b3d515579046506000b0ce0e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g144p : ∀ e ∈ g144, valid e = true := G g144
abbrev g150 : List Entry := [(3745408,[0x8c12828604b612e689329a4904a47520c2ac89a1140026271084876b95766a3180e552d411499eb9660548115534044014f5dc5511001ad77b0124088a5250b26108a72,0x214016306962201c779314151426140af7655146f008673fa8000537e494c5c802aafd4832ad909422a8ef64100257f89515187222078290dc2a8007a7f0212ae]),(2205312,[0x9006d9b52500116fd92b047122083108200f6bf442259f261807067414400c188d9040dabd7470450840b3a0c892b0f5b80761c0014eb810c62]),(2729600,[0x114c449f44045ec007f7fd61c3b680d8da5060023a6898c26ca4324c08a1425a3d2a15ebba7625115454017ed7e8950345e79a]),(2991744,[0x16109ac3c044a18905a2049900e9010f48c7ad606623022608400b27fc945b2483952ebd24a506e83fc9620940242e6a1a902212c36463a]),(3778176,[0x3e93800592742d085fc191800457e8a0d3a58d2694445d18f84a5845c8c2201eadc6309186a2282188104080ce40d1a427ab0828581243c9269f9d76523d5bb08a,0x156ba00e4cddca8041469c49a1f005fde810223b771f126024961e8924004c2bfac10c2d182a2000e22d532f1fe2506209ec664856312f554c104504452b42937b64a402036e8b280364bd2]),(2270848,[0x941280c81e4d3409645c81862802504f7440c91a8562ad7001727d21f9513ae23401045992305a8040bf44d80ad1cb660d217a22249950192bfe3c9098e44610286f26,0x2292856d00619f64abea048936c174a18303560e8eea22afe480565f5142a52a02bbb57914340d1c04eae412ceec0a1940829298a4c3c42255863a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g150p : ∀ e ∈ g150, valid e = true := G g150
abbrev g156 : List Entry := [(2795136,[0x204c2eb8a1409d3264249110037cf3484b69ff492104894141fdf31e501e40a3cb211c5f2142514d10ff4224809ab1e629554420c29454153110086fb7cce2,0x345d0700353de090022ecf4a4021e7232df4408a5c000b57b3540a17e5aaa289822926020cf60440e55041018bc87c48e115002007724845d88e695801aabd51163d26]),(3057280,[0x75d701401a35d1e54143bf274204098821426a0c4a24cc1a1f0171b300aa3ea0f833986844858e3910882e3bfcaa4245064a9fa0006b6f8860227feb026,0x4c55c94bde5af0fac38c7bc84620feafd9690a00020bdea49422671850c6848d1200389fea405ea5d21c0098cd1245edf624ee1055f5280028e9761c4001537b1d147c1d5d8448011f64776]),(3581568,[0x910c37c4fa56a68903cce3d10c2ac8f8338c08908a47648849c012b356281088072867ab81031033acbaa30503d21861086489d34c5dd864bbd3881471f5251557198204e0ab382,0x442005b04ee3042f0e7d104a20403e809209430795e2e228069f0066210892658002387f885d76a00c7caeea474027c9a9fd201733d058574414a041111a7f62ac430598216010b9e6401240ec76]),(3843712,[]),(2111104,[0x11038c998230814424760610208a8a086f4518401eb92c70e160012d1fd522200058cf04608ad1e0980951654086180045ffe2931228576]),(2635392,[0x2000c1be4c4480662df612511811100d247046149a20129bda9428005b86444413d9da748004aad43232774b5400886fb2a68101148114b804fc7ba])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g156p : ∀ e ∈ g156, valid e = true := G g156
abbrev g162 : List Entry := [(2897536,[0xa0c114513a1e731af486052a3bf464400509f2856cd4129220001187c24606c5a64804e4f344159b30007fdfea342883250614c528421015d2e8afa]),(3683968,[0x91006dfbe6d04e0718247292d110d1a3003f5e084a7e432248208cde3f42925c40045ee8862809201ce22a17b09009766c31d5027f211c1c50a8822e5fb38503100820c3a,0xb04e8b9402b4df68c20015c6d86a02297042d548258c00d4ff5cb06116d110fe6fe000a4998810f05723af110159180030bea9108e1194855c7797a52274c3245c6eb2]),(2176640,[0x147c494000124b6029044405311be6101e01d749000b7ba34424007a1f6ab9465560aa3601ecb10186c4a0027bfb0853462c3b6e4201dbbcd3a]),(2700928,[0x145032d56524818e503c9c89223f5fb8a92c800100fb052240d055c917aefc4401de19099a8aa0011c5fa14004ecd30b40892a20001a03da]),(2963072,[0x424809c4d46a94800e27a744905b6a3d95051edda4450801ee9fba2208bb9981685c1de000823d460299ec84a00b5cdf64a325e20150b612]),(3749504,[0x502a56b702e03a8a0fe897f242050915fe31445353240491013aa44013f34e28af1a22252349090776fa29212e77a8110012c1ff631955d2285d8a01ed770ae,0x28163da849241680095db5497005518fb3590a000096be1885dc00d1ae42d217c400859d540d5bdf4e88802329d545044eb40c74e2601c5f300a93f58abe3240130b4ba4089b79a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g162p : ∀ e ∈ g162, valid e = true := G g162
abbrev g168 : List Entry := [(2209408,[0x206354ea44009856601f22385180c89d64445002a8dc7424003aa7a3a90464168002353d05abe8009389ee8c003899c45475553dd2800b1ffc22138aa506849823bf43a]),(2733696,[0xaa30210c2a108422140844d2042a524916f788a450004c4e69185d4edb10298d73c9c08201659d3a2000a3ad0b205692fc5016a86f36]),(2995840,[0x8227d6000d4fc9474142b2f8de2942d1200a668ec94110a5cf1700c20240ef8cc11e67808250514579aa62222000581e04410e0184405b41e2d0348bd64213820806b1c3b0ca]),(3782272,[0x455042504201a21a21197952886408a02a1e3a2a60007e9d53420901fa9e848c69f2d23003871c10d55d12142520af33b150868281e1c23b2,0x12228461000abdc59806fe700146ae4a4800e95e98a72c0bf89340010e49b11125613afd04a1000c07a2304305ac7b98523005f0c20909140d21fc925000361f2536ca13fb0881f5ddc8988014dffea]),(2274944,[0x1090242caa482508bfa3a2211417681d1a11163063208020e80c22aaa4039dee444183440136dac103fcc36341000f05fc11211881de124400842cc5146,0xa14001517651822c20947077289ff695d3291cb2721a1c24903f69526100ea81f0523d3a3720c0a2413ca83c112038a62e0f9820abd14480571734861f1800e317b6c24984932626e]),(2799232,[0x12f96924c173aed52a8017d38089a210c610047d7254420021e9fc411335124018ffdb0cca13fc8c002717a0b1091a54900527e96520007c073162cd7a92b482683ec16,0x805c4d113431684bfcbe552c292680f7f2b4c280313978308f5c00092feca0b0060de4590943740f4020310ba10aa0b08e40002c0ebc229a91e1d3003df8ee2056ef606091007f15e862003fbd22])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g168p : ∀ e ∈ g168, valid e = true := G g168
abbrev g174 : List Entry := [(3061376,[0x42545f2829a2402eef652448aa800654645c87033cc2491dffce4f324852aebe00794e902d7881260de9500e8fa710401aaba5ca8aa0c5a21101c172e8a888fa,0x28a109959ef5128b222511892888ea3089a022e1c9d6041090027ae9d181089d41a2ac003977c49002666e088a14488b020c020400513cd80a241aa8890053aff2]),(3585664,[0x50431279aa0e8d23100845f484b8d203f90d78560125f2000e21c82128006213643c959de16621008c1e6951423252fe8eaa004159ee1de49c5084218f44a04c158e613a0880a23bf4cc878a366444c2,0x905006fea6a282200651bf09110d2611000b57c12ab8b0ec6108210be4c0cb0ef4513b7dd115b90b6504449be1d20610b424008efb29c917902be2d9690f870465f38010f8fae]),(3847808,[]),(2115200,[0x416e2c006b3eca1003c27581332be5e3cc212a18688008c3d155428b2405d000e08774817fa000d5471640ace3932129aa80119749220baf5ee01243c5eec304a98ba4083ffb118a2,0x31012b430698ace444149544281808901b8d4f44298661e220019cfd1a4084086ae3d597a5dd480225fe3129b5748323160141723314500009e3eda0828772000e70f8e]),(2639488,[0x942e987401b4ac81ccaec19ef622210461a61210ee73c09006adbf94460c0aa021e85019e16005acbf154070848a40824a28100916,0x2101875fcc02a0862aa34013b00f0a4400ab3d0a688695e34e31cf4d8c340c0944110396bd889229a85da808f8770e92e89442c08900be15d625282736bc56412f192dc6a]),(2901632,[0x2db3a36241141bfe68954811a5d2091126922000e22e692d721024522dd820fe954c1144c90a312a00b1b0f30ea4922c0f5285017d2ea90005873b88c66,0x4023baea30a8b8973718884320c261ad466215001607994206629783c906828f88a10ba875d128408add3e420e15754f08a0059b7f08ba2222e44000f817268b81f4c952])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g174p : ∀ e ∈ g174, valid e = true := G g174
abbrev g180 : List Entry := [(3163776,[0x880008efd214a2318c0ee68a94d422d056e01d0d8a201b975f441f6b49a11200bfd7905d91152e952b6c844401d9e4d82c868b272124218e308906912e503c5fde48c48210053e6502bbbf67a,0x8941201b37ab4a03b39d48903612ef6f2580121fc54000d5ceec44200cd06994219be88c1092b310430b2a4182a891efb0a88469d85ef0482031c5a5e4211e6]),(3688064,[]),(2180736,[0x921230ca544a0b7c334284e21000b5ede12a99821a039100045a6c852140961b001aabc0902208460c56cd89b3dfec007e1982610842801a64e89a303825749a4881c6bd20054556,0x10880541de8480029ab67aa0210fe843283907cecc6ad01a7f1a852c21f7620f05020bbc00114b9095010f7fc0123ffecf4da24128c0232537d133f73490e9480f910004ebec3490b8a01103fba]),(2705024,[0x2629245c6500076afea2007d87e088002d07b088c00248fa89203bf4b8aa8714c4581502c55e8892d48410029a7c52202c8c9f42820003f5d3a4801ef03aa9423186,0x253c228019f67822108000dace8a50012d1a83050403d73d8406e4eb24289b4ae4949462c501592f94310081040f677f90a420021fef62042eecf44a41c175d8d086124e]),(2967168,[0x55268ae3a76d18f1140005b6b8900717e948c0f11bb16309b95e90881104474540264f748440227380073e7828009127d01910fec749564a06873e542111592b73f26320a0100639c8a2,0x49ca22aa48f338c0030bf429a40fcdf46160afb789402800c7ed02610830c228779468a522ec38054d7c9284ba251025092289e960828fa]),(3229312,[0x63bc8a2228e2a30261506744990296fd50b12f9809a09684467b9772110e59910284ac93003c0bfb69003647a0e11232f5be88a1148a1d5606438b492,0x400d81f20fd7f6e240041e7400b57ce1510a21ad0c198a414400ed868c77c02c6f44219289212e2a4420b34525049146b79b10428665092288800b87330e488d2])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g180p : ∀ e ∈ g180, valid e = true := G g180
abbrev g186 : List Entry := [(3753600,[]),(2213504,[0xa244032cec350021c1a8856874a17184621294a410328d6bc82c7b002943613a00d1a7744a194282244400347fa4e8668300477f6a8806c0b000abffc8883c27a2,0x88453003ac746a895d5a7155004187b102027c111003c5f072808509124aedd59f400db7d4d4500203e45090470e858f22002225a50c2002255d86c4550b04a6351214458870672]),(2737792,[0x28485450c8128fd0e9285060fc033f810a0a0011caf4921d86f800f82732582a11d3b4511449088b82cf93c5083391b1821188ea00688fa0886d312e6116886defb8b4242a,0x28400102b639816f53001af7d8894011eacc1044943f0f7cbd2391c8d2400b65b21480262afe44481288982e6fcfb45bfc96007326894455118882310ac814ec249942030fba2a98406c0ff82]),(2999936,[0x284885a000b8dfc252190a4e90248c44929cb3e9cc5118397aa9425d605326b828208155d0ad767c480084538a8446323151143c02141c8541074a388734932,0x284014f9c61ea00869c1100216390888c56300a699b8944109464800b95f474628ec6d881541e894418ebbc8924243f228223add51a1107e93f2015438015e3ea4449f9845044920c760a]),(3262080,[0x28a8d3a6ea212e322306a8844de36325005ddf9180e09d364607d10dc8480b43dec44a28a90092ba816200f31f52415512801201021143ee147f894481681bc2,0xa8901011882f1ec2462332d5941494004a33b263092042b8df8c80d8bc1f1101411f689150117ceea9287adedbea44449c9dd84ed2e82a02419d9511417c72f4c8c30016c3c84909a]),(3786368,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g186p : ∀ e ∈ g186, valid e = true := G g186
abbrev g192 : List Entry := [(2246272,[0x1207d76d8c90a80d5354d3322123d5c00144381852c4401212fe648df350959a45231b44502484bdc600047ae4e109854bd38008993448a000b22d224b09844807d294230250a2,0x282828c2409de8e86d415d86bfc611062de3002a5f8510700bb4a86012ece8c66424d2a90408b47000d71d4a262500ae000a7be0c04e74d33020b660c2ae49870440689c88a]),(2770560,[0x14158245031aac05f6ceca24b060a50402c06e6393092da92539a80f5d60008dde8afa465d000958b82490beca3e9a0460c2ba8041fc2082431c8a0501565e,0x11308aa00d69de0e10c2312410aa120099be702411808a000e29dd02825e4de3da4a1d40184a9e55011379048e12e7465b19077c6fe08a4260209d844f67007bfeaac18002fa796]),(3032704,[0x6260504111be96bfd92cee0c9011a4fd098410002cdf8918507f1d25c04b63912afdc524d044c0ab2e9194000dfdb1c4aea850a0880413b98a204277d0b1142f32df4796,0xa11bf3683308540348bea88051ee0010673148805c9ce6a82521e442830506001d0ff88c509e119e0f004f5ed024888d79bf23c98001dab9b2158fe4a850062bb8ab0099afd11583a601086e92]),(3294848,[0x17a2e00555d9a94150231cc00107fc2a01541984444d21a1f4224955340a17d240d3a6ec7523412080b9fe904a80501197a293b6002217424a000a187364490424c2d6,0x20dd87344029a7c912001013f250800c31d51048b0c0041f750a4da00215be844909f7808f5cd88aaa8104aab24307d86284601bff7b8b480cbc730aaaa]),(3819136,[]),(2279040,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g192p : ∀ e ∈ g192, valid e = true := G g192
abbrev g198 : List Entry := [(2803328,[]),(3065472,[]),(3327616,[]),(3589760,[]),(3851904,[]),(2097160,[0xb2a98006d39a16])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g198p : ∀ e ∈ g198, valid e = true := G g198
abbrev g204 : List Entry := [(2359304,[0x4111080ab2e82]),(3670024,[0xa04e3bfa1ddf0113f825641232512169215f89400668fd237fad000e1c7b088a40a7b77742874787b0da10502d495124dc8123648410077dc38a]),(2129928,[0x140014274ba8802317766]),(2392072,[0x4980848c4a]),(3702792,[0x844052497b0eac128cf1001257658e736018c198964801463a0a1e904f2220fe099826c218690e4bf618092fde61d59652409013d0f20c2a]),(2261000,[0x112002191b908673fa49110458c34a204d6e6940c07b3ead4029742fd14f11475327c955580138f8c0a22113502b66ca6251433d40310706])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g204p : ∀ e ∈ g204, valid e = true := G g204
abbrev g210 : List Entry := [(2523144,[0x908e5afb0910fc646d1382e911197100c8a712402495e62c7fa890e1485755ff986080b8a318408062cfc61e53a4884967e00230392494edbef2a82]),(3571720,[0x908300f21877a44d0a1059bd5e11c13ab5466545231aaf30ea89388a088d0f7c610802fff3068808c2ece22e467d2]),(3833864,[0x5d92400c301ab48003edf2205f0e091243c1142002dd8f4aac0944818544042ce99393a825118db328bdd5845115009eeb482260055a2f16a2,0x4886000a8bb29407cc7aa94289744114450b192d98e921baf43a566082cba86ce44a3e90e626b776221100801ba7f1510026efc448e5466d80b010472e6b01e40270cb183a]),(2101256,[0x1480cc10eb53f6c892]),(2363400,[0x5010bf36104040ef64a]),(3674120,[0x1104a1b4a842c2667c2ecd012989fea434fb072422b0103408d1225a4049ac861a9800d55b084fae0260fb02c2024c7f20ce289a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g210p : ∀ e ∈ g210, valid e = true := G g210
abbrev g216 : List Entry := [(2134024,[0x21ec5a28a6aa2]),(2396168,[0xa0a04405abf5824189cb9806]),(3706888,[0x99559831a929888106798981b30e881a267018b2895954008023d152a4ad4280add2e6889cf4c6480f5fe776]),(2265096,[0x20ce0ec82228004b47850058f76d2042972a10880acf9124494008aa1e8840179bc92a007d6fc226a4583a08286626020eff50118792]),(2527240,[0x400869e42292c44584b20028b3285be9412506c889f12a1097486132486102e0f5493c57444451ec946]),(3575816,[0x1283c7c7fd5932c90025dec524092be8489798502813885c948000636e84a48c2455742261801825d5504ba])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g216p : ∀ e ∈ g216, valid e = true := G g216
abbrev g222 : List Entry := [(3837960,[0x22894501643e89308993362e82401bbf987482615800591d21711146020834c9dfc64a0880885f97ef8b0c00cf9b9290dd3a6e0942128b44a211000bf3ec66,0xa848d0152f9030ccac103296a28a83e657e588c68d8b8941181405ac5f228108017c3a0c920a081315644f220193198c420906be45234a18be3a66607f4acc52]),(2113544,[0x2926210edb0eac463a8044cf9948c20886e966a127df628e8964adb0959001dd2f1520c1fa35a624067d4d8ec920ca77b81275a2182fd807a7e6e]),(2375688,[0x16122b4fe455ac8ba5f4d800609dc520234f0024bf146007ebfa42a000271f14502135f5c44820982084b8c8ba502180976bfa1aa49883b0db902a807497a2a2f2]),(3162120,[0x1009ee7e48446022106a96f708ef900097bfea0844b803a52c39170c1063d00815f45d0ba6958a68e0d74141421ca5644d128009929a318a2]),(3686408,[0x88b20ac609a9010f3d4136e48869c398c2842929bd3bbf140129c39249411620275f492402f93c94001800fc90316e4275208862921411ceef612,0x88a40f2bfed44629d86225225e44811c00b228930008cdd59973197734902a246fc4104285522b3016474ce68005b4fd410c535134fc015cb628ca00033b7f2]),(2146312,[0x11801e87a6390442b488445fe22205249fb24104109f7f2484f3ebe9581046ef518aa22001d73c1d4409ddf20430c69244410016386ee280844986f9a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g222p : ∀ e ∈ g222, valid e = true := G g222
abbrev g228 : List Entry := [(2408456,[0x260a1a96605549480bb9e9052149fa000a2cd42284c448173e69591084a00167fc90fd1d0c961103ed7920864b3ca0c30c4885920410932802703fa0a]),(3194888,[0x5040884409400e776c34884cc8d42212a9ef134034fe36394266a2800209de660a0b028893a5009dfe81088af0608944a]),(3719176,[0x2317fc618d0641164a004511a49446018c40ad07f2a86024014c388860a50067dfd9114264a20309cf504227e922de10454a2ba884054c6bf448cc6,0x141440b64cbb0b0d785424612310024170611448a046cb5e521279981504067822801c0121dcc9243088c54322a50f434c204292111115449088c324aa]),(2244616,[0x4ebf008827252509536da20e7cb904fa01cfcf54452144598742f87e640b29b100c2a5a646298c901a5dea0a800eb3756]),(2506760,[0x12140846a382248285297c5ed869520882b5c3a29c9446fbf00e27d1510b55300449f6115522dba8124fda02782082a94016f7800572d0a]),(3293192,[0x4941428d82e9af22182101953661d180aea6459f500540ca02f8c520800c5fe51802dbf602242fb2803d34e9a82aee6cb4a001b03a30a0a8f2])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g228p : ∀ e ∈ g228, valid e = true := G g228
abbrev g234 : List Entry := [(3817480,[0x88481f2beb9407155b64bcee7e02291d9a5001dda7c4aa2c40a7ff4ab021778214e4aab009236fe8150010add92e41024928060799804c40249bc9230037d879a,0x202073b32383d11204c1a64bd9510b1a7a0880dfbe68fd3d31545407b77d30a0a04bc441d87d2da025dea1082db3a30610a103957c642fe790c040b8fb42e]),(2277384,[0x420012ecd8c4aae0335fad5514e665e881a22cc22d11652968b041096a228cedab79429f93c8ac2ac08088a9006cb39220083cf4c44508514791c28b04d2,0x545000d71f48888ce6902351802a0bf225095b73e6a074cfab2af3c04465cc6098485e13d14a0082a0e902192232d48c4c50c81038a7b1924442102ecc5f82]),(2539528,[0x83a1f4d25661145000572d59d7084a2c1949dcb01c41da5240a417062897c89b234517720205052511f83014023f6be91509554305818c48231a6,0x2811001f67924ba23bf860050bec4501061fb2d0c07667e90c10ce4904090892440080e7d302006661c91262a98439e9a7c90e35a442090b7002f57a65424513797fa]),(3325960,[0x21026238b46f64608030b6f90aaa12a2026d0b50a00125f52fc4d0c452ab50c148593f043840b6dbc817c0812481a3f212bf0d49d8c84d5b5082,0x2505a47fe120238be68a1450c05f57d74902290c45007c219b47b101c5fa89225e9208506fc4a09f0153c040097a5dd95509212301f30c1670ad82b0608c1856]),(3588104,[0x300e143ccaea31a5e001443a20bc2e9e4482a03ee80fc3904b0c810225100e79e09142d6001313a3507385e15a461440d0114420ff3143003e37a42,0x10193de634b0a443691c504110a16fca553c4a128e904f07b008a0a1849401dc0e888a2e8c42f45202e6f4494011f30849037cf74910a840f92]),(3850248,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g234p : ∀ e ∈ g234, valid e = true := G g234
abbrev g240 : List Entry := [(2097672,[0x172fe017bed2111a]),(2359816,[0x15550946]),(3670536,[0x1b87f211a924ca445a242da10b122847b30a8815e3914100bf59124a218974d0280ab96ecc483d43e551230d773c003d4e8824379c79a]),(2130440,[0x148d45c3ff96]),(2392584,[0x2608c01a381d394049b38a]),(3703304,[0x4203b81fa5125148c764803132fc9268339509cf6c74c40ba01fd4c4d0899052c544bebf518b38422f57264dfb9126])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g240p : ∀ e ∈ g240, valid e = true := G g240
abbrev g246 : List Entry := [(2261512,[0x14001fdea440fd2e493206a7d436612fdde2a220860881f080828c11224513badee22828b290462aa2192c89010c6eee10a1b6]),(2523656,[0x302e67c1206c637344a2b15aad8232aa8089408182f0454d5955d74000776ee9186682088839231160349fec76]),(3572232,[0x118212803581a61c8615112f487066c00c2617679b124b21138a28d316e2524a60c552465b088976d2c0c0713ef2]),(3834376,[0x1890f0839e8c14904b75f61082102a6ecd9284230439be97b2d314651440ea9d8a1b1420439ad20eb619c701733284b12866807c9e88848a36a09002127da,0x10477fc08450140ba03e2a920c8400815e650430611a90204a82385e10a225c523d8532736e8c498620027779254284e03ba4293c67a7bc8591f4492]),(2101768,[0x2100f007262114292]),(2363912,[0xaa0c13b8a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g246p : ∀ e ∈ g246, valid e = true := G g246
abbrev g252 : List Entry := [(3674632,[0x12884ec355447fae104ccac3d59a7f21864a624a9288480186ffba490b05a3c88b40326bb195061113efa2aaa]),(2134536,[0x44768722768906687348a]),(2396680,[0x3021a099c901c4fb2]),(3707400,[0x482c0b8908c6929f2845ca4019307cc4b95800284f4d18003345d0221129b0fd82002665e1caa350aa22990013ebc9c308804bf367aa8c42]),(2265608,[0x5112bc4ff5424943126400156b40908c94a142a061ee26cf082033db4ebad903749d86910002a2f9191e9b1bd2]),(2527752,[0x1a06828a9410027bf40511f6aa321a2fa343d203f37aa7cb00b43c90a058102a35502283355143176f90ba])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g252p : ∀ e ∈ g252, valid e = true := G g252
abbrev g258 : List Entry := [(3576328,[0x1288ce7bd465a20049eb620600ddf7eb28941ab2910029ff65514e420208ba00c0dfd488318ec206e5066a40ac1e6a4180e]),(3838472,[0x86229c298c5896619311864704406502111ea2de85b1cfc22454a0c120bdce8eca10021c74e085000aa9ed218e2109c5300a42ae,0x9036d40f01007a6ef230c7540042fbbb14088860941c43920e4909430523a380cbcf34c26524220bd91a259086424803646f4683e8f5d481d6b782]),(2114056,[0x28a4234165336368061650202459364b12086e8bda627c587a88c23248b44696084834a12144507ab27773200959ddb6]),(2376200,[0x28054475d51405a437e0c4803727fd2481f68d00e04c8a18212c913ffa942097773028102499a27bf4802066f0181ce006aad4731503ff0ccc124d2]),(3162632,[0x402fe79860a10422803d80f633432c9724339644c04456fc911c2510a50d9a263bff3763b20d1ac005f5714843009a4fb2a2500064ef8e]),(3686920,[0x508921422e01ccc23121830c008fe7c630c849561f800eedf08814e0e4489285d2573a104815c81594174383342485852828218508aa3dbb00859d492fa,0x402547e96a61a0402140c7880646e8d87c07487240a09f44544422352004c9e81980010f3e997cbc168450849ed250651bc58fb4445754521040464fa28e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g258p : ∀ e ∈ g258, valid e = true := G g258
abbrev g264 : List Entry := [(2146824,[0x50da02fe53a876194a08234039ee7d09200c8dea442d2d41328400fbae9056291ddbd85ac414ebbee883938cc3091000a70ffa304a056bc61d6]),(2408968,[0xc6a99287d6ebb1b786e308c98276723a8617e83008943de40cb1b64221fb6fb0460894f8bf4cb2a094fcd1e42ea6280123b9a]),(3195400,[0x82e01e55009c5e42e49249130c503a6fca502861a8140e8fd11f24aade4755520abc501510034af6462a002a23c949c60002b83992126]),(3719688,[0x426122316cf067801069ac64141b7fb512183a96864920048e5dc842550aed940810a63a87d492f518407312d1820031b741a4f91a0f664883d2fe8a508a,0x11224851314440171bf096090da109e07d84905fc5904529250c444007e05b1198982200801f29581807c93d9aa80805748c8b3413d22933de84000f47f0a2ce]),(2245128,[0x153230304c549e2110484521e5803357431284d76862554a4907203a22517f24fa885789d924245ee990890ea]),(2507272,[0x3414007ab2744184da11406ede82250605429cad4492020d32021a8c2408c9b398c7e812d5fa90735e411d3a312820b681ae984c14802cb7cc8586f16])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g264p : ∀ e ∈ g264, valid e = true := G g264
abbrev g270 : List Entry := [(3293704,[0x1405b5398230611132a2006377dd18a420000c6de1a52fa080f5c909e1e8a16d390011d1a865408b7dfc8abdb43068c0c2ca4504191ffe698e2]),(3817992,[0x128242c36ae22822186c7e8d08fa6128961e774f912585b2419c495484bb3cd923935bded41cd5b822249a200bcedd90228a6efd716,0x10014f7b2aea29eec2c128959002c81e6945bfc07b68a60a608411475745544b9182822a2196787d912ea432c210a402cab51e8950005dcf22a21b3c8f16]),(2277896,[0x100a1fb042230006bcf343eb6011b7a5351425fc29784a122a0b124fe8c2401247a1081f008e6c8253f341328f46f1080042fec10a9584212667b8c28076156b5202c0e9152b2,0x72d7d0001b0bba7022c84021cf9a9652bdad7143a401838e80c0c8907b1e934c132a8260031dd7146160005245dc8893301bf8cc513297c8818162]),(2540040,[0x213297d044b0a61136176f02177534950fa9456525918242489d35a0480187dc99430c5e413342f8c44f2d185853498a911a,0x20552f80424d1d6301fae30d23861082282112a888ca54810c94505049a80d5ef7483c5f248a860aa01357c860234b4234c9bcfb086d25dd6]),(3326472,[0x308c45048bace9ec6430005ac11983b9bba05082210bed2c0bf94c0828220c322800db7a2964d1fadb26323031ce2826521727aa78c0373bf18612,0x14307d9fae822831568314214138c9bc24400821a768320ec17e441158628221282284c6558389250629417a6c003c5ed0a084cf8b11d982566]),(3588616,[0x81030c2c7107580d3a3fb6d86ac82888a022614e89146d8888641ed7a98a67a210c422187480ea1ea285818a1722485d4015c5a85391830d94543ba482,0x150cc504ba3bb7806833ea246196096460800250e611115d187141c73c928499843e449500501bc8238e49802a053de])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g270p : ∀ e ∈ g270, valid e = true := G g270
abbrev g276 : List Entry := [(3850760,[]),(2098696,[0x83509042e1ed0220e95f9226522872ba3754f2a0162ffaa40f7bbcd8f17a0404dd3a6d225d704a84095854b242261a]),(2360840,[0x620056b1c8b580d90f7e620039178845537aa2d8400b5afa94804430e89310b6604860e8957c20a3b695641670fdaa101cc3792]),(2885128,[0x51101041834a28101027852fb04e415772805dad9832d31ed7e6a20ac8240d7d325040b77b25089fe444a400593fc44314590dabc00d92d12]),(3671560,[0x114bffc04640445835ac4404a50ba3500edbd18a7736604269903dcff080be18004b8d5a4425c4184922394f8d530d30c018b9e088ad840947930d2,0x2804977d350884245281118d12ea47fbd051bb78c2b1418e88c2114596b491faabb6202a693a1221000d01d142d95e6e24840062fd8c54827423bf0e]),(2131464,[0x4925d580da52cc7aae2494e017d39a21420c442f7e407a07084b88943e31040026efd15f11a44017d3c28a1465d06fbf06])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g276p : ∀ e ∈ g276, valid e = true := G g276
abbrev g282 : List Entry := [(2393608,[0x4590802ea5d85485f07800474e8c52791231227128a4410274b23f28c5a1148a156462710a18033000acfec4210c76]),(2917896,[0x842ee42ec82e23e8214190114160cfc6040b61f461399d7908a8be6bb009ad0f416240bfbd104828544988a08803614c6148c08b2]),(3704328,[0x22427002cffb52642cb9a5541208ed3d3b293447a18f88a08a0006bef946cef2604146248e4000a31b0592504c40971ed89ada5494c10a967ef55c9a42809374283a,0x220015e392a2e1c09b0d18aed0a4a959237d6e639263811598e28059449d5a11705a183486504e211644100b91ba4088820c736a21e30d839a556]),(2197000,[0x30928e480098f3ac88a8c24497465024494331a6fa1214150b9e3005eec8482b6b068dabdb2c3887823428fe87da50a12a]),(2459144,[0x48483128232725e013c9716114151f7f22b0693c6608592bcb38a4fefea80d65dd08308458a7c8278c2083a4e22a009677f2110fd64d8ac315ba19200c59e2e]),(2983432,[0x800ce3a8c24a73d4a200571ba3110ded57b1c88b08c40a01be7aa3f5fae4481c9761a3cb3c011f360a9459451e49a29a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g282p : ∀ e ∈ g282, valid e = true := G g282
abbrev g288 : List Entry := [(3769864,[0x2aed04e19b118450610a2493282198e293fb00072b731457d0863283827acc944c82fe7eac811f32285046d082027899f4020d08a,0x8568fc9484c1542362b984a510f08a054b88e8d182461594346f6c181522033bf52330af220498912f1062e8884259c9d051802f7f2188119454cd8e101ecbd3a]),(2262536,[0x1006f9e9ecbf7b60b2894b201ba7f38430481058ea0be3f37f9100ef5e45914305bb78f9304534e8d0c006397112eee00923d20a65a8ed27ba827c45544ebaf767a,0x126314451299128cfc90c441222d01067946bcc248a181835806e3fc845130a2ddd7bd224d2a677d77e282d92e89242400baf1ccc22282e005abd403f2b88a2]),(2524680,[0x1480676b35ed114356862055c0f5440d4f7e0c611853979748b35b7dd5412965cc0a25d6462e8c5a24a225120035d5f4502c5df812868143a,0x502d0fd408119ac00361724713d42891a0a22084b24052be4b295609d40335fed8411312506032815092b2a820c102f60a22552128d2]),(3048968,[0x810d0c003f67420aa8c8899bed101caf8933e760061dfb24a304981aa46002e6f24a000343f42c0eb588023be42684f1d4004f57e490a69d49a0aa6161a5a8444622,0x42c1018217c8114a7b188358dd46a8304214006887b155210809e6b6c457910a0d2086d01f283be123bbe945dd32aa28512d88c004c99a76446d730890003b6f36]),(3573256,[0x14029ff07451f5402838e481a35800afbe4a62e1fa912a1a20966cc38c0c857a42982124837b38a501f0fa890802da72803e500c47ea575183388804c7d88a,0x2633aeea791f3a0928514f89ffd2502a624906cafa22226dca90db9db42d09693318890cb3840d10c710851a6da218006f53c9228304aa]),(3835400,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g288p : ∀ e ∈ g288, valid e = true := G g288
abbrev g294 : List Entry := [(2102792,[0x2a5948d4f7b145dc5f8760eb8fc8801ae1e4b4123460ce44101c9c12be186524c007def5282]),(2364936,[0x8006a13c884aa1822424884184a01a8487eb50f22940c031100b0cfeaa0ec3d9cca2031bfcb0055eec95dc4520c756d240be]),(2889224,[0x1207ccb404ecd1252540012cc685844015f6fa2982a8045ed1b4800b16754436e7d15d1175979162076b5b1869801f476128055c7a1a]),(3675656,[0xd34e008fdc8300a6c4a2247c0f750a01a848c414aad4d79a480196ba144b1a430cb187540df97830f6770429ef4c6202cb7765084041b112a,0x821fc4f91e56440c27dcd2c004aafec81ec7e4cb5b42a88801ecd75286c002c28baa48040f7550338e469caa8604028f1f942080800bc6e863004b4ed1a33534b0e16c032e6c26]),(2135560,[0xa2090f198041994f6e01abeec8899ec4a2a2e48c4a40471f500f2300b26ddd29ccc01b57683b4012d746fc419b46006daecf1418690178dec50aaa]),(2397704,[0x1403f7dca0848554854033733d08a1a09083d13ca5042952e6615b35e2c0a89447c23c243383726b06484218731d67988440d45e005037d248a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g294p : ∀ e ∈ g294, valid e = true := G g294
abbrev g300 : List Entry := [(2921992,[0x25536050c944a27a37a230c5bac13442369115215c80c419834411182106210c186a29735003320fcc23620cf9b9462]),(3708424,[0x442d063213302932c7dbe06c4cb61a98fffc80230698a08c92601e1fecc5a442211f4c44119410444eeee8a944da00681d80a92101fa2b2,0x10169fc8429fb60029439a42c6fd82420056eaf44a1f23dd081f6bda487b5a47730213be281bbfe048002573fa10105ca4059b2351492d43a24ea8e225012b4a720deaa]),(2201096,[0x8dc8e24405b3b8310a5245c50baa8a81ddfa80314851a942c22245b0b1edd608fa88c09e8a300192bbe5125fa324c11b6]),(2463240,[0x110a80891bc5d9009320d21cf409abc00b5dc12309a144673ed4bc20159ffb0c35e89100655b83a7ffd15c99488531e682d1fb10142a]),(2987528,[0x5003b6f50c4c5149220820c2288a39212aa85091889144b0d68ad493aede00d28f50464040c07bb1848494a]),(3773960,[0x2aaca140c315908011878a24519bdd40240ab07d31d1b37b29a088c054268f799421d0a4600cb3f9c8c300924c6c1582e6ca6801073c54a142818486188a,0x20142fb1d5309231116f7920911a25ed56b61159fa82860d48000f43b1d4b002029ee4650881004d1d4aa002d51d86a2800923f5109b102093f16])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g300p : ∀ e ∈ g300, valid e = true := G g300
abbrev g306 : List Entry := [(2266632,[0x225aa343062641768d84724242100f67796549401093e108804afb785090423c40ff233d020b6a400798fb0c61010ccec42af6a91788ec224458112,0x80d35c6064630a0cade630c7112e11002fbdf2a84004c9e63898f25d0900c2ed244463b4ece94e72c202032f52a4a5452aa]),(2528776,[0x14252249842a19e5c0092bc1041064c367674e0411092887c2303367d522242a82a22825e53e80c842265ffea01004dd7b0058adc5bc22e9a060a,0x1430874145148561408a6aa0a3e8d5106097924a4895922212e2e7848c39e15083917f408888c324684be11e6b1cc8632]),(3053064,[0x9000671e42020f244001bb7804001e42e69424c403a6f21449543089549244214b5d925861953746124a11bc27476248c45484065c6382602ac4716,0x50580380bbc0c2712925cc511831a6821cf001d37d041025d0ece4a6d1d69d5209006ec4f2c50222253488a9c1045263941910a5d81d8940c0d9fb6]),(3577352,[0x150c19d0a0125fa28b7bc82286d21479845000694661c48476f9da6928ad01d71b0540dc1c00403f5241f6ea9308d040cd057f12400792ea228852a22e8892,0x224621124c231492c0a4403e93b904511ea2208d8fd907cc796b3441343a4728003f4ea0dca39a75101f353b3440194e78b2222084456fe]),(3839496,[]),(2110984,[0x504a2220d4dbbe90c25d000c1c68940198f0013b34cf8cc720223068c0c86bc922828c503f887eca020a11846847853ae184a492061188a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g306p : ∀ e ∈ g306, valid e = true := G g306
abbrev g312 : List Entry := [(2373128,[0x84746111ee1ea1a7000169fc8a0925dd40227f02abf28003cf1cd4a002b1dbb90e7ef450850b022140006547a72d03f2a1941d482600bd9dfe7111101284ca]),(2897416,[0x84551d418809108e9af18a220077039a442196a890003e0faf7c6184315d1026b68b1405d84176300bcf9851005e5754c8224a82]),(3683848,[0x945954445390c42a186844a0c300446c6269080030abca902d4da222c013ecb98887f88a090439d9d12a4e4512d6300032d7e504d1c8c2,0x142019b47940da2ff444002225e562e91074619c833ae94855017e7d46bcb53ba50905c0805f1180090a7350967f44822c7e650104613f488888794f1e63a81860face]),(2143752,[0xa2418704184611830d3cfb3d50052ebb0ae309288880603ece9021ec80ec0fd84c940210ce486937c690a188b0404726f0422002a4fd4489672b63a]),(2405896,[0x514a120942528b4630a422ec91884445283190dcee09095cf5cc4cd6248001cd780884452900326d68850a1882]),(2930184,[0x9016cb98c3835c1130b10016d0e89241206850f100977dca1268410ca080fc3724d00510391291a60062cf34870f765cd866daa6])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g312p : ∀ e ∈ g312, valid e = true := G g312
abbrev g318 : List Entry := [(3716616,[0x2825842285f7d8d6461e805a85aa0a4a63a8803c60b54f2820101b7c64118798488e826e8823cf99824a0611bc2cbb344493228580207d9e601e2814c1e88aa12828e0c5114a022097f46,0x50a3220901249422874925204bfbe4160c524839e03917430c4201940fcaa822841140018b9dc95ac045ef49820604d3f0982096dd8c95005fcfe8482]),(2209288,[0x2340844a53c63115cb5c8124201e172140ff3e48803a833029142024e67922d5f6c9500c390e09202079a106b934171c2818cb10c36]),(2471432,[0x624a0c2920c5928445c7c502fe7f1100434fecc24d2a00943841045189c600b9d1c122851b30eec80d16e084d175f6]),(2995720,[0xa4242492aa9564c18751434aa000130b54f2822746030a4f0644251208001c09c58e0d400d55fae10021f5a77a012e2842]),(3782152,[0xc2830fafe5e4294002b9f6698e045c40832d24f8cd808c889b18f2240157de08898808a082240007db860b7898329ce67a3d970139198b0a8fc01f77ca46deb2100077ce412,0x1da7e410c2112725cd101aadc0a02f76c448fcea142210cb6203835d8a0a134218b888b0000ae6eaaa211880f12f51498402f57d01c8cd531b11603b63f612]),(2274824,[0x1127df000a9ed438212fd74ae290d247408ada5589050802875c18c020d382a05037ca410534aba5013dfa2926efb08910408cf08acc88a10444000689d32,0x89124104c21e104003605d142490aa3c8671284aab0c4c34d0214734a3411106215641c4a43c4055fe42222bfd9e08862c1040a3ad8a2460c4a4afa])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g318p : ∀ e ∈ g318, valid e = true := G g318
abbrev g324 : List Entry := [(2536968,[0x444430ca44002c46908a3fbf4ca37b11e5301a70e828410e6201640e42249410ea9d8c09141406494fda311894848003d1e431d5514564f19803c57fa,0x42ef4400fddd7a25d441e30b240026cf82488393e8605a904c401bbfb0122809129e6ea01773e88063af153188208e9271000985d4222ee]),(3061256,[0x29985305487b617766dc2ec10b2900184da448a1625ea6233cbf550e3822020c440a518f28282810380750413bb7efe43f0d201aa1b44444095bf84241615a6,0x886191221892703104004247062f51a500402861751ef26708d66992a1045a445041415f743d210041aefc8c245eb20894074c526a9e5621c1d06]),(3585544,[0xe14fa0b65807f7fd2019b5c08241ee4900153f54336b2129ea08101f6ff9804052d365b2842b62ce24c74200eb8c830855133b8a30b0bcd9024c7685872,0x130892404b5d9a892089a53092809137085240157dac1454905155b48069a6b18e73601639d0c255493094408124b4a7388115b42d083b786]),(3847688,[]),(2115080,[0x115dec00a6fd0c320207f5ed281a7dca0528521b2830588d0000497ecd4c3a12c1a11418592146803034f02841ec7800d17ea8434056bbbd418d87d247c2081613b01092160037a3f2,0x9169ed1e48093fefea01a70e6904482c84192bfaa2331515141d633f19128642836a03ca721272825412810b85737201036ec02071abb4a204d5e634228a]),(2377224,[0x7dbd80404c1f91e00298761128141e2ebb68843d1a454013e1718044a0cc008a4998a4d4974f108663c9a43429141040016f7c3403247541f43820a96084c92f63ba4f0efca,0x5e622a84001bff44924d3502c25587722002163a422669c85a054474658903bba7d02212c900605348e2233f3520c3288cc3ba612])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g324p : ∀ e ∈ g324, valid e = true := G g324
abbrev g330 : List Entry := [(2901512,[0xc500886a7ab92080c5128b6ac06c9f9082009e3a1844b2ccfd7a20812d082265a68c9a18f93c85627e4901713810e575dd4900a94e6a586,0x48389e00419d9026058d8dc144820e6522010974d86a2048a736e11e283dee90f8642329853c45d0bd0500480fd2b8411f54a9d599002dd3d214077ff8a304ac10300f4d2]),(3163656,[0xb0a105e0bb6d220f8d25dd0a8190c1491922843c986411ec881545d8821522829cfc00f80fa40222ba494074fdba1b462ebc003333643c46611c53b8a,0xa1d1af61561928a1c4c14b027c2179845803f1096104a457d9a23008fde69024d7ad51221541832081423742f92518ccd6]),(3687944,[]),(2147848,[0x993e8010a08b143c822c442a22867967d8ea909380058270442b2ec00530d9ece43b909c44a1804891164dc615ca936594b5b09ba040129875e9044a32e41d879a121844004cb3643e,0x150141087e47fa51261a43355e5064823c3744a450e4be95268a308cb469a40d2bf6461208c64c000783d0b44113bfbf310910fb44bef8c292922]),(2409992,[0xa001a8ee98c80d1c34a930122002a5e6012185f30c862130018d1e55609f2b69d84641f4fa3a5451108379351690f2a10059d7811449332b910165b932,0x14526183cc005d07344120e4a4ec86644c84aed24c10808cffda11753ded7081889280040c4e829e8bd61c82451242eafa0102bddd497407dffa02]),(2934280,[0x1580610418c6a54a87b6104510960101373a044c387654586c5554530130b00c7838a5928a00c4d0eaaa1a0aa419294c60204aa,0x4449203a688eec2db3a21412822144fcc142c20820009a39814451154405b9aa289280900230361a92884c5691834d9c044003ef7b2108c225246])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g330p : ∀ e ∈ g330, valid e = true := G g330
abbrev g336 : List Entry := [(3196424,[0x48052c752824d2314511320a9e1463a80f82022e4c4f54ca861890092ff0a62420873e460a304914524001ea752f28a3a214113be,0x9903d4f10b9548800c83b0150943080a1429790c244891173114bf468288411f53030615145fdb176109a08a1ea085cf6290ba]),(3720712,[]),(2213384,[0x60008616cd29a505ce0f30acbc208b0b1cc88056e43d1160dad1447c30de4e843dedc7162284812aac446353155952ce4245c8a8020851c1278b6c02942,0x1222890414020545d13854a0940c75e916f205c8f50c2a869511412fa48287ea14403908f231e55ee9814e3803f66a31240ad65d155091504009017fc798d432]),(2475528,[0x3142210fde148dbfb37a0208a28f7a4449282001ca3b092844f5ad86a212a4918ae488a0485ac5afa0b4452de9a80b311a64a2ca1089c10eed2,0x420179fb3562909c3c0214bfad2e3b0c24a03dcfa044202eaf12408aaccc4d3f9224c947828212a4076b2d3a63af45501f91c62444bd1eed3a252176002e6660cb0a2a36a2b622]),(2999816,[0x24c62c92002b5e3c0807aa5f112a9860a3a35a5621018d7d09234bb2304a20a010b78c28484a89a2012573188891928c40a768fb48966,0x12aa8628b12940ddd3c6994413f55a807e1121329c8505d7521001e81b514f4cc64137bb05d1506445182d413a2945a22c74b042810680e6032453b09092]),(3261960,[0x12a440c0852441c3b6e94c07c37a611044ff000fbbd8c2405179d29f20bf93ad5321948cb526d8a14c252003f0e9908c01409e803c4b010afa867c4acc20423bbec36,0x4930f7fc0023d7d5a0903e951b206bfe885100beaeb00490346c74c789480460948dd88efd2d2e9036ae50d489678754f001421a00fd9d0dfda0f499e4504ba])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g336p : ∀ e ∈ g336, valid e = true := G g336
abbrev g342 : List Entry := [(3786248,[]),(2246152,[0x241122528d2ac9f9900a0f3b0510802e8c1c9253e4100ce1bfca12002303d1281191641825401716e4698802b6ba4222141d0b5dcc693004261dda4121a4c9d12920675144de,0x943a31c6e30c00e84d90920125b4ec0188289db8425e28543148c001e9be40328111845964910801247a288a8080e39fcb8991c4a93c431c545e4822740c15112a]),(2508296,[0x89f420a00243ff24561a035066a1421dc93c8418742ec3f5940d1aee43011879322184903b132000e51f2cdf55802147e906771d228867dad1394240014eb82,0x480a1b7fa10843152481645d0833bccc124a848451c4cea10c9f49e225e12141b83d1250213225285909e39097307b1e6154808e69a2301e0beae]),(3032584,[0xa324102b92a57a70e5e6088c6b894c647d2e5ed0d13f1b27d6dd1118b208020d54c860a25d0d755c640f07c44cb74552a262069e3a22,0x3016d0f93103637f42407c20b9a208a2083e4c2f521502f4a5391208048713c294280c020939164fd9080a8ab3408384110df79e84e273fb6906e4d42c4a8462a]),(3294728,[0x2229129a5820faa4f8081557ea44009527a8690083160012ab48f914a118f420d3cb6334177ba38f42290e0117a01428512f942408040028f7a19f2424480863f8a,0x805a3e82088a10bd9cd82e1d69c84a5182084914481002fc2e91f1567dd19e322c194ca91446955b352900f44e701800d99fc1213d269464b15f200089bce0e7a4804063bcc02]),(3819016,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g342p : ∀ e ∈ g342, valid e = true := G g342
abbrev g348 : List Entry := [(2278920,[]),(2541064,[]),(3065352,[]),(3327496,[]),(3589640,[]),(3851784,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g348p : ∀ e ∈ g348, valid e = true := G g348
abbrev g354 : List Entry := [(2097224,[0x20aa4da05248d6]),(2359368,[0xe33f2094942d07a]),(3670088,[0x261142922714109145a582505500cae61cd222449b72e41a5090240fe8ca49412a8ee30804c1bb1449412]),(2129992,[0x1123d445d7ec300a]),(2392136,[0x21141282258eb006]),(3702856,[0x228100b8d492041112401ab1a8f6a0863845234198a006c23585882250d13a50351dd1d421442284a1c4c32b93a8b71403ec3ad54f6])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g354p : ∀ e ∈ g354, valid e = true := G g354
abbrev g360 : List Entry := [(2261064,[0x1215294905e441fa245a618664330166a09c44906886296d52c44f73e8a908234394b52709022146b91206]),(2523208,[0x14b952844444a084405b87a8554164c3d15444031b7519910b00081e8cd1a624448822673a4c6011897601228001b93504a512e]),(3571784,[0x62400b4ee8861024160f943152844061bfe41222508e98007e9d6942009eeb529521210140a6b11422211a2514760103ed52]),(3833928,[0x6004d9f51f88813d9940d0c10920a0a092986e1db3802d4740421241ba4209f8ce82942a200b5dd059112308ec6ea05111b5e1ac1844a6a44a827b3d2a,0x888cb1f9429201053a33220102fd423212a156d80c36f711464806cc5d22203f5d8541029d6818a014eb442288468c184404120a1221501aacb582819f67568db9d308428d6]),(2101320,[0x2306b62b886082143a]),(2363464,[0xa0101f960c4437992f48e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g360p : ∀ e ∈ g360, valid e = true := G g360
abbrev g366 : List Entry := [(3674184,[0x5a1522690092a242286d9045ae9c8c119d012a22440404051020a12b0494169232051f5a8149476]),(2134088,[0x141ba81641472]),(2396232,[0x1216f6fd1988a11a]),(3706952,[0x4808892456a5cac186224aac80026169d0c201f675003fc344288c922001697a54cfb813d746a5142440849604097b3a72]),(2265160,[0x4f66804108dd4400df3c8f020941888104f220e83bec97c7ab6c24c0462a6a516474687094282440b51a8218100221bd0d9af155a00822a22]),(2527304,[0x442838448d2060147043318c03b0e8d0f10c0540bf9e5214cba3624b93089314303a8aed5124960468d85a92a01214e417a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g366p : ∀ e ∈ g366, valid e = true := G g366
abbrev g372 : List Entry := [(3575880,[0x1180138f4810452d17f7a084a22856ca44c4211415a008f43d8c48801086ec723010410d110c1013a3ba046d6d8852133d282f222c5a]),(3838024,[0x2102a24914982811229ae9bb0d841804bd8ea00a08d2585542828251140562dd90410c689241210402cc4d08802ca5e869946791b48a115806,0x101a93b3598a102552c9001b175088a649d1de4f257a2a53920de59ad4a128b488592284c1e008e9d05542b1bed9e4b133969422496a]),(2113608,[0xb04e542d030d42331211602004a636863a8800d7ffe3400ab5d3d2808ad7b049464a084294806a55d9aa1cd3e92340b52804bc35022180e]),(2375752,[0x10704d42806142239aec2244112515419a5ecc65008424a15023b6b632d004c664520c12b048901800e39c214a5ce5ec02450c9112]),(3162184,[0x20eb8720d48b026a4611c11249c409ada849788210a2401421d7d93ab72242b8947450ee01087a26252122206]),(3686472,[0xa063ac72772063b1e8423415a483304421849419e983097f06ead8922c50920921ca410242c603606a0c4541650819402,0xa012168a68821092904a888055eed405e97685a22d51409124452d7086830890b2494102822acf2342252a2a412])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g372p : ∀ e ∈ g372, valid e = true := G g372
abbrev g378 : List Entry := [(2146376,[0x51242924c36261d622672bb21085404b009f8f9094b00068168d532d98003c2ec008ba0ad28005fad44a214198947086112]),(2408520,[0x2240d43e6c1342f01517d008c262a001d311e4682804607748f2442c1cfdb840520842852e42c5a306010c48058b9d2a4acc51528462c320848d62]),(3194952,[0x6f5ea0440bd5f50ea40ca17d42444c8498bb850b8de102530314754450a2d084048936843093b1848ca1043625cc6042c14a02011989b01e]),(3719240,[0x22828a04296116282d1c2061e1b94230883110d614f09c5791a853de081a88105360a25012025bf741444b0c50a4a4832eceb4b3fb190648c2320a8602,0x47df00a8bd450c56392862834cdcd8c88e3e30055ad21a0039aeb914261425402147680b4d91f8141004098788a08508a1d89888cba8485150c2822fea055829432]),(2244680,[0x160444528b0204c8a24045601a309e98a4a4d02042940ff5e44a50bc9fdb600579d63200a13a61201fd3a54a2284c10b549810819b642a0890a]),(2506824,[0x40b22e482b674505c77cc05a3e905822650895006453622491e4057239146695a90615a51c792680306fd0b492382337282a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g378p : ∀ e ∈ g378, valid e = true := G g378
abbrev g384 : List Entry := [(3293256,[0x2891c981603443010049b3c811abb25142614298404c2e4024807e7689a4245029282b2c291bff4c113051443a14128885e]),(3817544,[0x4021e3ca0ecc002acf6724c0fafee428ee7f274c248943090b28041021286900c7574b2448c2ea86c330880a3eb083324b9420a72dd8472460a0dcda76,0x264adaed600a8122f9a154a0488d0898f22298dbe55ee52608617adcc191200e579414588f200944d74309141a3aba3b111424625b54c80957d3a50941102]),(2277448,[0x9482a2358216a87f04d608844762bbc8d30676f5425448ca8dfd90631e528018450c92a2239a1ad4224e2260b0af909fcec11930d943d4c008e9b4e2acb00985a826,0x120161b650625e9294000dffb213405085819ea2219e8c30c95826448880485360a234033d23422300a9cf20148425ac28891c8444484c817a]),(2539592,[0x10c40ea1d4fff487494803334484024169d104242540769e95c61110ac40210770b494b0a0a048a08d0948a2510797fe1428237910c0a04c42226,0xa1482c90294609872760b9245242c6800b118418d80992c0c285021ed8e25ee8e58123040a0d469407387481340b5003f46a1c245b9eb0872]),(3326024,[0x121aabf9c0a400a21a26444664c8906d135090a4489057f3a86860410e441401d3a42a2f44840f4ffd09142407fea950200a98bb0d2aa000129bba0600349be,0x89242097191615119b940895291ed750659114204101ce97a65a2145b881443bc8648c85a2281e515a25440d75ad0a2188aa5254422621442]),(3588168,[0x813c3a800850d404283902920146fda0c894622b31b3925818e9006396a31c64c61059d089bb298579e4040301f22d29181828e4990d08282a,0x110a060a15105198c20ea089600c84481424398254c10171fd43a89039460e557fd25583734ba74a8a4584011ba75ca6518e0888de947f041432026d360a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g384p : ∀ e ∈ g384, valid e = true := G g384
abbrev g390 : List Entry := [(3850312,[]),(2097736,[0x34123870c112]),(2359880,[0x84a143a13a]),(3670600,[0x7486452dc4e6f90892a06210102422187b002cd3b047de208acd389414a6f7970006c3e6aa12ebc885062614a250092462]),(2130504,[0x184c758129b60a]),(2392648,[0x8a0ad52006d17a12])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g390p : ∀ e ∈ g390, valid e = true := G g390
abbrev g396 : List Entry := [(3703368,[0x42b1e8ca8085a22101c9ad4c220a4925ceac88225840d9520a14121b1756a442c50021c1a029868a815184094af4625436]),(2261576,[0xfa1f5219141260fa8b0026d3c25dbd3202f46fbf50884aa8a384264b14464b54d0881112305069481184876]),(2523720,[0x6088b20ac56d4b248c7834449a1aa90844b604b4e8410a06105f35ac400907b4144a88a5045240955124184662]),(3572296,[0x14c622297d057845640880e0174146110cc4a00829941d4375ee4424230eb20ee28453a6b518a0820a028d8c600dfdf94810534ae]),(3834440,[0x224689494317f52006820ba2ba24218214054175da811723beba41108e8d402140c82189512d168948c470bf652e8010b8f4d6,0x97957d083106a112821435082939e8c9349a508a9492847430929d6885505ca128e2226484c53480400034b787ca4416826]),(2101832,[0x2042222a9002])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g396p : ∀ e ∈ g396, valid e = true := G g396
abbrev g402 : List Entry := [(2363976,[0xa2c804a1d32]),(3674696,[0x100a7ba31102509120a5080093b39827a0811d7d4171a65e8850214032472e74051124886103881dd7ac494246]),(2134600,[0x11014112a12]),(2396744,[0x88d2896]),(3707464,[0x50884045294719ac5021a1650a2a42800302254254410481d25df27584a9294a12]),(2265672,[0x133794298856d4834863a2401a31f0245f882086628408a79f1f49464c30cf4410a1454d6208691a094fb662])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g402p : ∀ e ∈ g402, valid e = true := G g402
abbrev g408 : List Entry := [(2527816,[0xa85d79282ca1417a280a2045ec850431454c1f62d200224a085a581925ad54f084a843088082a]),(3576392,[0x4988503707f415499091102858531140254a95953d1284916b304504a0519f06884a6b8a7a12]),(3838536,[0x161d69225d4b4a0130b46942806fff250b4f4502722689722dc4112c1c70602252388d0364047d68d68286720b9fea348c06,0x10a3099c882d7fec02862988a873ab445143dc2b3f422c02542ea909cfda04aa1130852c1544a9084e32876]),(2114120,[0x10223049244c50086081ca0148da2340894248d4b1b094294890444a3a4580044635eea4050316da846]),(2376264,[0x40776d44b4929ce89250881b83a5450a58a1140dc31cb084277e1d122d121204019017bfa52185a5c1526290a6113a]),(3162696,[0xfa1941941bcba429854f55b05a24223a002850020aba9738211852d1b53eb88c0710810003a64804052b3da20e110f3cbd32])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g408p : ∀ e ∈ g408, valid e = true := G g408
abbrev g414 : List Entry := [(3686984,[0x2140122b6121f90a0c9508930c28210d3269d2442548501694196429c864eb610aa724931140134762a21465063414a,0x10a3023be109610431cc1ecbd40225121d9280812a288d00d3613a91e9481fd69cba0e9185122304286e8290491c4325a1a]),(2146888,[0x12c2c46022504041ca03482030995a00a0cd4a29288b5c4090a0ac90b070a07cb8d7a]),(2409032,[0x2914a8914a309055282869119886901d1584254208512904089331c80810524750895d17a28c10c36]),(3195464,[0xd0372840b747d1888b1245b87e8144260882068a081384876903008a92004d03663aa132806e6ec09112]),(3719752,[0xc2418853a8f4209446c83a03601d0f5109441e22412924141882777941a43048480271e8524290aa8934d12a5049288a16d9843922890a,0x1e0bc85c504622858228ac0328809a9a8423065231d24550448150928632b0dc89742484514a60e0104f4a820942902030d1a]),(2245192,[0x103cf1a048b9238b942292822828427518215205a72d0888a012edea25426268a35241129140a2d461015106837d4a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g414p : ∀ e ∈ g414, valid e = true := G g414
abbrev g420 : List Entry := [(2507336,[0x8a1a866a750d285164d016114b51222481253a7488da0642b2184c30ab4cd230ca23152e5c9482830c8c0f91ae40a]),(3293768,[0x80846450a04594b4e92341148a0d2810e4ebc90182de45aa2c58a29820b2f1848c408024d720d2305914b440ae81265a]),(3818056,[0x929e9c038802483969180487ea118851a2457ae95880b72f4a9031242a186172103a6e685a9a902615d01408c876631110a422c1a,0x641444a843af06895120c309020a1a61a0e907df9d1882df5d1a200dd3e91909961bcbd18c2546622450b441411a8112889418a12]),(2277960,[0x607444a35a800d776c6252010331e2070bd58c132505405d4284141524244170ce89a8a063798750a121410d0465358265700a,0x941228282a8a282148a154a06142512015604212a4117f22a143bc4ea1a0541414a541088601410a107e8da2f48448c56]),(2540104,[0x28c720bcc0eef840988345b514d216212405e1d4114b114001018ac9525940a2d02144c5350a0425410080528ad4122,0x25672322100d4d52a1044e41960a6210464088089214c6202163569092014a148244a8890311f516888fd9af43644e18505a50a3a]),(3326536,[0x12900281240e187cb2abf214b2601287c829244e1a7fa2a4076a7fbe04128c640923f21090a085448e4200b89a908686a31608a02,0x20a790a2e81a407e90144682650bd4834979242c12508449254a63b24c552b48922591081515cf54d456])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g420p : ∀ e ∈ g420, valid e = true := G g420
abbrev g426 : List Entry := [(3588680,[0x2a428e80b18a8ca96b20be9c81262b5981c4843484ad48110430da8179750aa822232d11a7d0c5052316862d52,0x22a0f54c61088542046069d2069a68d81072251b81e1d8c8345c7d0525f140ce24a45a99e1042181d99c5f11469424888459e4ec212632]),(3850824,[]),(2098760,[0x1228294ad640402fe7b046367282654505444d4a7c8f490b308a81d223084a2462bc48dc603a002088d028482121649e4852]),(2360904,[0x2329fd70204b0893050512cc68518210901ae3840d249aeba12824013eba8374815d20dd05088131538892f480a5ee68108a0a805e]),(2885192,[0x230484183175008acfa4089042fd8aa8b10291cea7a4b08524082ec538422e6856111184a85288400b22d10402c33652]),(3671624,[0x2040cc02b77a12d0424b9ce8b50b984204448048c30d448d03a844805c3350e20c3ee82e30900964ea34c50a0a099201a93a3104b0a8929e8492450c81a,0x9010003a21112304689a4e9450b54100130b285b48640719d3480932dc567fce487a3ea3d146b554866280c17fa8850400fb0f2312194fc2096a410a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g426p : ∀ e ∈ g426, valid e = true := G g426
abbrev g432 : List Entry := [(2131528,[0x260918506889c99ada08ab502a4ca5231488042bf6532124690907217283044c50210142522d9422120af132112]),(2393672,[0x20e5da2150850c359bd82247e9c84e8a0283280379ec74504b06222244a84b1825410a4a311c0e81975bd1039200305a]),(2917960,[0x24a32cf60a40036de8588016a344eaa8005eed432844850429084c4261692199400858d124465a53808240a248868201133d02]),(3704392,[0x1285e241731b9425100b15d160828a3b914087ffb500d374ad4729172312310612f511766848a092ca6103105a86ea125005062602,0x24a1820422029aba83549128218e9190961741210a143b28281590b44a0a0ec900dc0e10a4d040328074480042b763bf2173c84081a]),(2197064,[0x2baa8015ddf4474448ad90444a808cbb21024a3a20044897a64086b08639224a2d1b27c012bfa5840368ec34d01911f58a4281402]),(2459208,[0x41a8d40240b57d462120f568ba3a67b25831275422408612a49394340d25472c1425084ac21e85132])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g432p : ∀ e ∈ g432, valid e = true := G g432
abbrev g438 : List Entry := [(2983496,[0xa842850d4428008448a84eb40440343e4274a837c39d886615ee810a0402140916009c0d82d38f9146a4266f2a2081fd40a]),(3769928,[0x521511229249710a3c806d9b61aa1225e89201001804e2bb15e4889842803feea3d22c200f67b212442112844a00e16c20914a82004a970852,0x207e1a26492260378ba1422488508830403842f544a6a9e88938a40d7768dc403e73902a116058c2628a15befc8a511264826e9f21994a20eb1e4102]),(2262600,[0x104276952152a5b0990e77b45244200620750892d18283a85bde43aa0851c8200859a8414446f10254fa8e2870692b158985b93b0b11d9e82b075ae,0x410c4448eea02412b5da08982241042805007429409f9c00f95b0894230387cfa149004fae913110a2590906486a75cf07f40fe2b40c46009e6afb91107e]),(2524744,[0x90021fb522145a1828e0de2d126020843c0344c940007adfc9854335860b8894252090511424c18668928c60408550a52,0x485505bd5a8a450c6246a201facd7a8903203ecea399003eb72248204b00a1fa2f467d790a481d8fea352490e3e3fe8a099509d12c1a]),(3049032,[0x2856e8ca02c962d08424844dd61492a108aa625009a2c20854b5245868c9409f0b504c60a0168240e9073c4d0a084a01ff3cd07480ba76a1c0812,0x5824694849d8914f5c86205c4d13242140eb2f2128ac817ba909e41f5a9408b6f200dd17414a425298cf8321904850643b0d62a9083d1f216a]),(3573320,[0x10a75ead4898404799a248a9aa487f2a4d8041c0a54428649530a2ca41a2828f1929256210a4489132,0x3050ec8b024a280292741085051c984885e6100402e9292835500171b56a30b335bfa2c622140851c601787a126b02922b489550210a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g438p : ∀ e ∈ g438, valid e = true := G g438
abbrev g444 : List Entry := [(3835464,[]),(2102856,[0x30c9250a889079e014d3d6a1cbb4500c60010d34c50257ea1e8d22eac420504ebec532834eaed5b18615cc5d0a6004339a74a0c0c2a228ee]),(2365000,[0x4844308d2500820aba943008291c42e4bf6050402312d90c80d4b6cd4509ba8fd62d94e909022e16926721ff3b4050e17f466]),(2889288,[0x214119201ca044a80b8984c8c51ca87cef4d486edd0a20c296843089a4892c0852a4900ca2582248e6]),(3675720,[0x90214634a4fb1aed2a5089031283450a90445ed3350a141142509442a4d099852594182030082a5124c00504916c810812080a,0xc50e0fed1081391d081124d7826737e914010401e563502416b96810a00c857081128251b0daed09452aec8ea0145000f67a8f610ca250086a494850848451635915230612]),(2135624,[0x4255a83418aa768544007d3cc712305e4f806012931c5d02196f08055ac20a439130835a9221216e336951441afa5a4085c85b7e8c1e95a96])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g444p : ∀ e ∈ g444, valid e = true := G g444
abbrev g450 : List Entry := [(2397768,[0xa148d54a51f6be45a848c9a1c86b564248244a00d215e8e2020c9321c44903088af55bd2d9404254c1e4d3980a812cfd02]),(2922056,[0x282144b5036f3720d10af43582a440b29e405a4c9ec1804a7e43261141397f90e8604106d7362044105433de02926a354a90d0a8209022b1a97a]),(3708488,[0x14218040b1408fad690204c8c04fbea290820418450d0a211143021c12a30a904a08122891020e948c22278b9a046060c2552,0x4c1efeac822806012ddfa14ac2337c608208c763d310f67a48458010ceb44926228048f3e7006c0ba3ce453fbec77aa085010b02670868292252140404943a]),(2201160,[0x148728eec75a0516918220844021ade812a62c013ef8a8cc7ca850e624321060993055f2f4ae1101e817a22c00157fa84a140a9412]),(2463304,[0x9471442c1924c812244e3e95324b1698320ab28ea108648c204498ec93292510114070bfa72]),(2987592,[0x2feea4424b510a00a44c88cf50104a141482d8a6d021060b12a92a8144fd43b141420c04a1a0c131fa6a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g450p : ∀ e ∈ g450, valid e = true := G g450
abbrev g456 : List Entry := [(3774024,[0x242063d8a6432bb2009a1c7c848520886e00246358f44c225403d80d8225205109436904e3f3ed8aa0200d20604c001050858941a25064311e88485a,0xa11a16c8807255a24c33d01841a2aea0a4a2412c08448080754a05dbd5b6050c3a1210c24ac37429808e0f2b624891440a86ba0294002c4b0831412014494115db0812]),(2266696,[0x4820eba4101f50219ee5423206884000bc3d0aabe214106044885041621a48c060147bfd60ca400e91d9092729866127c502c6,0x98cec24511f1be9e54558026268cc28486620ea218b57d24300014c3673f02089422264fa09454a447400b61d1a2482dbe942282fdef47cc5821442]),(2528840,[0x1403c96c050a13210cf1a645aa74454228510184bb04a611310794d038b0848854854b124c88a4b08a2a884ce,0x103da4881016099409293ba1186b4293938cc05af6c26225e080800675d0b10290ee1024442fec119691a5a55d0a12e2005e96a0090454e289bedee4a5986ef3a557e]),(3053128,[0x184040e680808ff9ac560b94024b5e8a4342321242a81407695280637e8887c5f986aab5dc214d09d55941d1081020a0208900c815ded469046d74e845089406,0x4480efaafc7d20378ba33246d0405c50228a2143240569f686a88587a10ac44c4981a148c1610c827234222510941694122]),(3577416,[0x421476084402aeb5b42c193130c44a3050109508500ffa9d816a52c67de8c4adc84a41a4047bc7a4448ae894a12984a40a0ee,0x25002dee95d31df1183a9edaf102dd7602204827448141c10c237143b282c730e86c25af62496be8a4c027f7471240c888a746a442]),(3839560,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g456p : ∀ e ∈ g456, valid e = true := G g456
abbrev g462 : List Entry := [(2111048,[0x504a0250442ac000abaea21e84a9514224ac84a5145472904928908d422294a0965a80e11409860f4cd4020e5d0a]),(2373192,[0x12319c9f22d1140803a4ee90b02884240abdd0a09844914280fe951c266288898c2483535167eea392618e94a]),(2897480,[0x427420c53d2200659f5a200faa7528672d43aa284ac4f7e94a52348600143ad789268b5b08d948627a7d0a5915a8182ad12]),(3683912,[0x9343920108448910f3af4433113d9ac0c8a5108430a868a2842abf00411d4b1835e7ac1882c15ca62108013134c920c25844e1d4a,0x6042e4c09178717e80e64727cfb628a0b066be345f6241a868c48481228565286aee854a84900261698a93a5d0608a0a]),(2143816,[0x86f66a3097a2256471dd66c1722c0a9888a9382052c109c741e94a0b1bf1f902536c963037a38029c7eba43b207ba18414400a4fd4a]),(2405960,[0x140c1102458a8914009124c41b83e86aa2484928145f0d8cc0844a84918c84a4213b11612081637d7da836])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g462p : ∀ e ∈ g462, valid e = true := G g462
abbrev g468 : List Entry := [(2930248,[0xa00298e9c5042a98ca1d1d5810100493336b442349431942442006c6c90280825188b40fda610292699120c2141a]),(3716680,[0x522031036aed5221230826e449235c4002a3f58f6006ca2d2a8824fab547484dcd650224904ae96722de228a205aa9ac1d92a00cc967f529c202217b904641442d41a,0x4008d5e80249878a14440ef9cc252404fa288a80e053b4888a115802dd8a334fbaf1401806d82301e01b0950a308069af46631601a016bb91688094c6a04a90e]),(2209352,[0x2161ae8a54813b4a2a48c92464f3b0812a31a39a1528d491260347ea90851c55000491d8c9407e9fa1030c968096c7074a0c56]),(2471496,[0x8954de5d4a8895090291ad074db200099bad49a3061608914412c3a28558111250a1512949101b7a7b214202122]),(2995784,[0x1279c8c220c9da2a42021c216923a10b28b5a920878c519088b1c5e902188846d4509a2023f57a62a2c000b07e8b90401d7ed42]),(3782216,[0x140dbf7c8264452c8448955b05b5c1a496b151b68619c820820204c512205803b111a008192122d24c11a1c8171b97b914884225624a4c18286,0x14826500776e1044446282045a6a2511400a6af4d2a242a5458233ee920a05290ab4086422033c6b462891091086000de5af45025092802476a00e82432])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g468p : ∀ e ∈ g468, valid e = true := G g468
abbrev g474 : List Entry := [(2274888,[0x23bec314280d103f4d48437a856a12309a52c445891039f6912500a88844e22421011c3a9610e09c240460820a008105200504c884018ffe90904962,0x82669b0cb091aa4114208483598218a290048bf91ac226422188861484254548840287a9f0a404151fc8a79509e8a92263847ee4021dc5ac1083389d32]),(2537032,[0x445f4b340427d6b118083a88a121136dff699920832110c1b2f485402073f5091094008083a90379ed88520517e9d2652509c4027b07f3985872,0x284bc20260ad12822d3213882c1f448446b4ee8861200a10740d455822805c5ba2a112b6c26122040920950da20838087e8cac285e9062bba12922]),(3061320,[0x22086024889450148b550c26802f0ba35498d02281442a0509423d00fba0048986e5820a745120a292282a89309112043ed7412076,0x28215ba44342bcdcd818aa8088942806aad32228108521e7af49029495821a663e4424448e42102440b339eb0553feb60a4e84000a8bede]),(3585608,[0x4076df604a6ae448e4d094307d62925496051a51424421821861088a1a8626790013c3a74a452930a475d1a00061ffa2c41d1f7c4481a0e5029c0d52,0x16142253a064a193a012896a1d3ce8283968195d1eb522811f51a210423424480b7bad09da2f494108931d88508de413184ccaa2e09de]),(3847752,[]),(2115144,[0x25812024af404681130104ad5040ae00827b38443042c4104142d10d9b5a86544b44081b30ef01473211b483df442cb28259c8a22811f205916bbe9032912,0x41017076c166030a4f2095493cb4240fcfbd1ca460b3a36ca4b1182564a010223c5f58520002f45e0a00d3df1e309394e196062248d231dd2d109028fb5a92aa0a72c7d8f26852])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g474p : ∀ e ∈ g474, valid e = true := G g474
abbrev g480 : List Entry := [(2377288,[0x24c94084099002e1faa2681d20a43a56b4be074e44a14028442952544bd551042555f48ac18a84d9ba42520b6fa340a249344a,0x985d852dac057368c345029e5d244680816dba01860125fc8a624808c188e602d6050042e3a8d582a54b44c48030fdae08461ab00542d490a00ea15940387debd210025f1d2a]),(2901576,[0xa6c1ab81232145ee84a423471c8454011c1699d093dbca04c4043606a421402069e5ae80a88b618290832e92350ca82203ccd7512150207224610c4449d400bcdd0a,0x241400d04ea095851685288c6c41093c999430821101318645305f10a14b241280c4f5e08784516012161cf374331f30d4809693a32240c94009c5d902b6]),(3163720,[0xa088c204d7600413d13290c8840439c942a40a480197761b22009a1ea292515039443d52401a05a3288074b7a9741a64e504742d185421004c0b081a48224ac12,0x30876230018dbac911bc4140ca95b45c83440538e94049923eb017bb4031100793ea508a5044a13a2203368536d0d4564610126250723eb60347e0010e3c2a21728ea5e]),(3688008,[]),(2147912,[0x508090b2aa6c6644e6a21905135b0918224514d44225a0960d12c2110a94024a1200200dd39b05200c21d92d104209e8088598dea00700d98f086a,0x9104264c09d7ec293dcd84ec920c48038979732a52886822230c56822a800785e2f8c0246f912315d0041a76dc60095fa8d44120d18952]),(2410056,[0x1036174a30c2754991020c6321325166c21860a26408422f4988214906673ac10458a6191801ce348248218274a6884a5ee,0x805da3940d92804730f54920818bca601115a664053ad84509904d3750450900a50a007fed020094b06224440410480c11cc19142806126cd172])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g480p : ∀ e ∈ g480, valid e = true := G g480
abbrev g486 : List Entry := [(2934344,[0x203463a710184b22829e73600c6dd1511606ef481261247e103216344960414110234f58625215c928a3e50c5814430a045051880a95d60808cdd63118640db4b4872,0x2314e489219914291e28468c12a101be4e8690066e788300d0005f8717c503005082d3948d1854524900c9450801973408a85b2d3d9e0397610a6]),(3196488,[0x142c20629095a7d43515a48220fe1ff4a8468d48a1911120a06811150c563d441428214c54120146fd1b884540e25c69476,0x1083722390e182844a843016f765aa29432a2951baa4a0404db7f5a105024a2a9c73941221c82337489412a41f77d142940290a3ca14284a3e]),(3720776,[]),(2213448,[0x921842e3fc859100081cd112820481f5b5408d4cbb0481512909424021852648210243b67b08a8820e8d072804d3f4f4942c0cf4c10c16,0x62624224000929e9af282b0f1d01928a129101401a07a2254fd2a08c0704e8e90017736009522607fa1a039602113a509e43e803122864c3ecdb916a245a]),(2475592,[0x214229a3cb0544057d7510a2846832cf429280058cf4b5a00d17d42b40a02d526196e610b4a24dd1da12918e9280dcebd21491082113602fa224a442,0x2d03a40318790e54030d1d3cb9e7d8c50366ba00a00880192b621c28663040a088c747e91a28140216536ff2d5220c14414288940da09a8242a72]),(2999880,[0x222ffc1f429c7273094051d6c418d117843280220d3674623454088761d42c481054a301d835e42909ebe96151144949d1b5ee8c68c7a6b48a0881022a42,0xa142845d2634ea544c043b6f4c450c485c4d91215a4629caa284545505285003d73d1190904c218569820a09029451644ecd8e3f1108b1eaa62])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g486p : ∀ e ∈ g486, valid e = true := G g486
abbrev g492 : List Entry := [(3262024,[0x14414344031bf085222608203f4761823456f7a5b88232f5292b68804c67d34416fc6910c310fcbe7a4fb001646e8d20246f22c13841fd7a214004501e,0x4a10c1c3d9d6a857daebca162a24ea2001e174ea142b5a8441150189480580e52b5ea8a8ec05897d252bc68ce7d00089ba465114c417660618900c742879e]),(3786312,[]),(2246216,[0x125165b632717d2101307a40d2454309428881325c21e220c088904088890686fef9188828013b31134c578d17b12508a0cd2010d361a,0x4282242504c87a7d8040e9623350891103410840607458205ad75095426422fd091a0a38d1008b2f20a074942c1fa125424a128454038e3a85160ae]),(2508360,[0x256b04952f229c10b5298442547528f2201dafd2c1a2143039ae503728a291bb9008880b6fa7215b5d501c91408a1c754e,0x160a1548c4a11980882d0230401c8ed088006816a528499b5a5686135027e3d284284d084942c710f35f4a92e211444aa3842c6]),(3032648,[0x157dc03a6f6348123ce4032914112505a0aa1e8828448708d9207308140438fd3ba14242920ad2492871841ca3acfe9c213d5c6cd79140822922,0x9962f4828dd3e0a032408837d9e44451c88a37a45b10948645103f67e99114274b59281d39a875282cf7128e4bca91241a76893a]),(3294792,[0x6194484800278ea1d489091000ac1a653388b1535aa40a9d12052039e4e4323000b0ad608676fa66581a663d3c8202b203184f2314811050ce6088a8280c113a,0x1088db04043929308c4720664d9151fe922ab2a96e4942350430192143552004dd52921219182002d3fb0ee432001511f1e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g492p : ∀ e ∈ g492, valid e = true := G g492
abbrev g498 : List Entry := [(3819080,[]),(2278984,[]),(2541128,[]),(3065416,[]),(3327560,[]),(3589704,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g498p : ∀ e ∈ g498, valid e = true := G g498
abbrev g504 : List Entry := [(3851848,[]),(2097288,[0x54105bf2df51ba701b47baa06d64f411401b57f6c46129286c40e2bb44c21f3d14bc810459c91c01bff2140a250023aed5241024830d231b6]),(2359432,[0x28e6a1c48c162aaa0955744ca2ea57a1155010265d520816125d10b05b002a169da508a90a90942814471e2e98e17e1d42a]),(2621576,[0x849f729730762201064f75a1b7928a234a1b4e60010e3f284b355018542a9e57c25089022ea52209189494840c1f600115bc2]),(3670152,[0x44818504cf0a8428430760510184e7c840830df493aa4c0989d2019f7be0408bb60017879bc90229a94020ff90953044b44822f6c2421146900588da05563d60d9806b43ea,0x42082262520591e4c065169a1c600121de51284200f0bd28505888008e8cc10408d3bc8328852a50691bb42f25409e8e15c852649a3375106b18eacc4c6122822]),(2130056,[0xaa401d636731f87282c1d92803d07f910a4691348902c6e6909030467a102340c00494f55230190828c01a7be960430c96428037d7e8d60c56])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g504p : ∀ e ∈ g504, valid e = true := G g504
abbrev g510 : List Entry := [(2392200,[0x300630d468a060b7bd3c8024a0e18b9cca03c64e9074402fd0d28459444891275294111a1420d4fa6500379f4511428a020401bff650e382802fabbad6]),(2654344,[0xa1142072bd24c881835ccd520a122294d40408812324624241391000e40e050ac066c84a001257a5326121594ded90dbdcb63a]),(3702920,[0x50d014c580420f5dc0120f65084558c2a1dcfa351e24cf4ad7e300184bca40e9b80115be20bfbc59163c81644518407e8ae4a00e70b9181efa6003d9db0df2274dd12e2,0x106f47502a4303dfd8643128f02ee6e2288b2058135000a31d2d108639d08d4a08020a04691101e3b9d94c246aa00a733a067dc0509e82c40ef5ea44aa2a]),(2162824,[0x1820261634801471a816420e09b390dd3943d460295f1c8e646225264791a642017f728608a2442dd9d3231845761b40d201a35f0ad2]),(2424968,[0x44192aa82c31d1036ab90022833ca2d9c94a0001b039b57550675d740a1119689040a02673f2109830b97a0b0858610a]),(2687112,[0x3d4f625decea39f8c500611a5061b2e290c7440165322c98049a54616088c1968ddff000ae7a89088b64b79bc202915e94269051ae])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g510p : ∀ e ∈ g510, valid e = true := G g510
abbrev g516 : List Entry := [(3735688,[0xa820ed9cbd90174baca1c88013ac3b94b004504011526a08490db1d2a89808242a243b23a0ac02089021ecf77c505ea0c049846290ba64208102f3f4a1a85a9356e,0x9107bcaee94001f39a05258504c7d0a068982827eacca1c11400617e9e9073b0da011a2d9ef121648027047502f921e7c8638833986d228e20377f92248982258724c8ca]),(2261128,[0x8c4028c4e0238bb893209584a4279dd9425257f30d8430489a799502d52b6232a15941123d95145d2086080ae49a6440d2d8400490622,0xb04890422054e7d220023b8eaa4a3d884a064a967c125923fea11089925069008c2ea004ac2a508a003c29a8a40f17ae4c4831c5bea5482850d11a0653206]),(2523272,[0x14aee8a08c275fa0a92a1108c0170cf2090404409262322206f10e6204108d224015dba118125722502c5044c4a8e88423610862d3149c28ca,0xa4583222159ade8546126c480740687d8da50a130986312010228c5311204853963a14611122a1bd5db250894fc51b24a5089fcf64a54428b28e9d0a]),(2785416,[0x10678c8c8e00c02c498292426539461432234911485250b7d3d286104061224082801505b21345e675c96017141b092815616c056186,0x5311108625222eddc422216281347e606c6b374218092012e06c9492557d11148bfbacf4f213b6e4820405cd3843bb9485184292402]),(3571848,[0x890017b9b11508ef7ba8130b624828827da6260081a1160c1e8798ca010b322ab0cea0b60a508b03bf414a0107feea68a639ec8c11223000659e48800474c606e,0xfdb50431c3b2d4428f21745e8cc7c220ed0554020fbd5922101e4bd94c88631117f65299c0c00483f88804e76e9d3095d65fa48ca523726930996019c72102a22]),(3833992,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g516p : ∀ e ∈ g516, valid e = true := G g516
abbrev g522 : List Entry := [(2101384,[0x48507c13776553de4c54448d1033fb002057658800fd3a4436e72842812ef49109400298e81109a5f64283420204b685103184fd0164c041c2a83504e]),(2363528,[0x205c0fa2cc092ef6052b040a898e882bc6bc14250110401233714607ea780092fb1908066c68910a0a16161525084673e510c030ef00107f5e85025118a7a]),(2625672,[0x41c37d20c3011222cd28a022aa75141f86802ba3b1d12a421400105aebd0989a2001539e21095140048f6ea26051fcf44c280c2014f05722cbe]),(3674248,[0x2a8842d0f6772481495c80fb5a3111108becbf8a9180c083598ac63b814c0a409ceaf2a0960904da104006d5e49103b8b4894a4aba,0x144a80440125de473911102c76a7968819451643184686eea4a08b913408e6bd14df40dc7cc4442504044dd88f24103d8428c7db038405ca00eed5dd1c32c866a]),(2134152,[0x210c3ecd505801357b8078be8551458361109c7c7c24b6a51522cb88450531d8330e9d048a18460fd2fd4318609283198c4c1009c5fe87124b4cbea]),(2396296,[0x8097ee8a3071c95266f9800135b4259fe96e114953044842534220025fb67b94114724b2028c282220a1dd36ca1fd8f7329a9b55d0a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g522p : ∀ e ∈ g522, valid e = true := G g522
abbrev g528 : List Entry := [(2658440,[0x18001b1748510014b790bd08adc00f05d0a804ae751ad2321d40a1088488a08842e2a40581a42c04d04358c0b8408003b4f82941b0f47c844d00166cf56]),(3707016,[0x20c2223d790d6408104d37287a40bd074467d2e9962202b1c34c330407d40b210046a330cb09605560c47283a1083494b4125f00241e944802129077d0a0ed2ba,0x168a01226750c98390286b012fef500940c0042b34ad56552c08916b6b7a63924842248d62f67a10fdb682244e7b064400ab05a1450905a0f456a2aa42]),(2166920,[0x1128604aa7a108cc28c3c912a08ba720ff5204453c421744c6a351060c04c0bb54108010ef6952a12a2824a4304cd6]),(2429064,[0x415b0b841c891895ad9059504ace6b410bbee1014603f474320a8ba24624185022e690446912ba57d230a141462e7e2]),(2691208,[0x28904a6244282250a0c50869d092959c1b8c48a26148db39471ffdae048cdb25894c392201ac468dab00832894465062c816806c96]),(3739784,[0x111bd4ceeb0864b0058b3663c8a549062367a0a4a8416c37ca96030290159fa32206ded4012821e8840c7894511961e6402501f089f16a4c8ca,0x500735fa064440328db05548708a13873d58955405af6c0014fff3c88900801472f948a00a492050c148822e87f9e018c3b0c4951898bf5d76])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g528p : ∀ e ∈ g528, valid e = true := G g528
abbrev g534 : List Entry := [(2265224,[0x448905082309c4567c4141541293da312672ceac92ca4a0093cfc54a9e7213aa4440f764b2117e9ad4a83dff0060081430c0b30c84a2c838d10fca,0x87a681062612b46a85d44a3000c98d1b2820cde8fb04869d6ecc6484e286ae6c5595851a41046240d0afc0817e9d20892103dec25444a24d0daa2246]),(2527368,[0x41093a120e02e891428b153d0a06a06204c40e8ba8018bf580141863e340c404161561402510bc42409d5d660dc44613a4508695cc21410be2b5a26,0x20224f22a2210a0a17b28a2490c541805fd94a444211a22424a4d6418745084a40472510143f512950623a5a65740976a245a884428f40f50048019d0d2a]),(2789512,[0x15601b44d751131de42005cf340221bc84edb108c86094c56040a00f42b892909655120852486bd26c018214220a213983106e3700472b46d464219001db8c8ca,0x590514c5d28087aa00d36bb048cb5e52848e430502316da152516525390b7ce620a0800ffbaf4c0959c88c3a542c004902]),(3575944,[0x108a2a22ae89422811393a144d12474c11b015807f4e89920c6518a249495207d45dd90c4a25dea194285744015327448208d09cbea,0x1580202c1ac6118328b31445f5202103eac4869c6ba2125eca0c16917d9aa80838f4c14a2649665044540f5367b28d7c908a492e832]),(3838088,[]),(2105480,[0x1210d0020203f081244016a1d44919693dcd1d071006d27af78911c75247c322f7204812405e54dd4448951004d4faaa084c2])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g534p : ∀ e ∈ g534, valid e = true := G g534
abbrev g540 : List Entry := [(2367624,[0x4366f0861414323001afb90a084b008e25c842d092649e6ea09450908a1827ab92b4400381cf0403b5681548065fe2236]),(2629768,[0x27030004b7bc9021737dbe82054f23d5125a7a05e1f0b121444c41877f906880cb26b4441c88904a1b3a8508a33aaf2c00bb16d96e]),(3678344,[0x40754e444933104404d6bd014202ba5b09211244432508a05c080685d0047df42d2509cc41997f418cf9108a0c518444010475144432120bcb7980642942,0x109007d08c0d8fb6024269f90a1c38aba41a2108ad5002d9f42f900222ba688c448ca3a24214286284c501f18a0854509cfa1a842262080479e18018a050216906d3de212a]),(2138248,[0x22042082b2034c893188e2c844af2b08829767c9451b10a2250980ca1624241209446a0d615ccc05507e2]),(2400392,[0x2a6929afc75e8928225d20960346d468d2943a4b0a9251842352d08869e740622c32a02a2fc8512acea86c8830b7b9a76102]),(2662536,[0x424d04240250c04014c0240efe24aa14112e3217b10badb581082b1f50a0a502a5f683062a3692e67006e774824284548301187442e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g540p : ∀ e ∈ g540, valid e = true := G g540
abbrev g546 : List Entry := [(3711112,[0xa240084c36004110580292749450081b4009e1f2a50440503f285310cb35dd710475250556c681448508806871e440a8b0d0b496052096014f57f30f4a70f14e48f56,0x483c106fe094f9062931400d55d4308208400558b56ca106053a6b08a28c20f6fa0294610b8f4f648497040c52153088509121849a1936cb91a]),(2171016,[0x88c41032234f8903147321298c021215a45056eae885f8923d4a0d2235860dc36fb54741407343d96811949386c3e8a72]),(2433160,[0x296efae10208043bba869206713940d11c3e814bf5a800283df0825268a801101f5bf810094de925489200664da04a0182ce40b10a0623d8288027df427a81653b04a0a]),(2695304,[0x35c3c8d543c53f61a3042308652446411881fa7a6b31002ad6883090a1a8780596f0a99a840248f509bd9b41524a2a93a]),(3743880,[0x12428896d9114651145240d16d144aac1a225802555d2320015b3087a4643c42011eba6ac105015421250192a26a11074ac8e2,0x910213c0e8cc096ef4ea3852144a3cf0402b9f70c2082f7a02542032880056f3a6117233c000c31e5e44e2f5098511725523292905a6485086460a]),(2269320,[0x81506bbdbed912a28a010d55d94906ae1800accfa78466026850aab99b3d4823ddf44400e3bdd4404007e92d60c06140954603802ca2fb7a939a671ac8632,0x62a400aea6992080828096042a4008c1e822400e1ef4f1128e6d1882413dc82249064bc44dd904b0a1e3ba02484300a177a7c611289dbd2a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g546p : ∀ e ∈ g546, valid e = true := G g546
abbrev g552 : List Entry := [(2531464,[0x882f7a58a02182c4b7ceea5557237a03120e6b7000abaf4a142024a19d3fe44a04817233ea91107b448ad92b1c2881847f40e401b5cf48561d0148c10a0e4c56,0x8441e80245d3bdd4a4803a387ec91738a01b93003487208420d3f9028c109da24e907f2149284a7af956055fdc8a46aaf754289f65042523d08280117ff902]),(2793608,[0x20c15bac5464a4086208629890076bf90021118aaa2e29a2f6c20fb6f8205063000b5d8435ea8142b9a7f6894444a8a8c297068986808f7c8ca,0x494b88888a2cf950411a1180b1d566291bfbaf046120d7bec45062948440d69de804400f3768d281d41d3c499a904bf5f04c20fa88080fdb64c2]),(3580040,[0x108508324c4504114c0040b1a042217da4f0a1a700f29b3d5171aae84001293b0090b1a59c802f819404bcbd8c42031b7482246ac00dc7aa6400efad12,0xc526141d450218c98a0392404421698a0a428c8b54ec4951207ce600162b503005c4b4494a01490010bf68029061203c27084a]),(3842184,[]),(2113672,[0x1830980c57e964c611109581444089d725582446de42280431a425739e10110ab168c6481fdf66220532e891224dcd84046d4c8711141428211112a12,0x5a06396d640def5e94c103e23989550a164a28308ae2942885814c400beefb908a32bf53988a02906354a88a000b99a244008ddca0b5ac8286e]),(2375816,[0x82d1d90b4904b3b3281a8809a16e4c9609420d3442d0b2b40439e00823b148798c023e7209c4613aa0eaf05d251293c02239b1d20460800157b54b08c05b7cc5100a0f7a6,0x20427689524e9234804070c20caa087328080a833678014c348842555402148e84884606552f630a88e9b8a8fc8a88a12ae818524712dcb0224a5f2268472b00227360a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g552p : ∀ e ∈ g552, valid e = true := G g552
abbrev g558 : List Entry := [(2637960,[0x8971034ae9209929388a30c333300ca4d8e912800243da36d050ad0223efa17c488431c1206708de911286260a9000f826a3ca2241a442cd400054cd0ae2,0x4419f39aa74403b5f9099d5039a98d411067d790689e932871567e246691f564580a2108ba89407c904c79a25204ac373d4e411600c38ca0490082d7a02b00b3ac901a]),(3162248,[0x448932a8689f6d204011a06a5110003bb688b0ca229790509032504300ec21016ad42aa2801a8eec40cbcea0d8c24025c56ada02282e602970cca0e24c66,0x322c7798c50055ff00c0821194f10024a7b0023010244c09d444a1161526448244c2a300bb557a8408d0bc82462480a444004c1e5006]),(3686536,[]),(2146440,[0x248540488a0918292c250c22544c035ab6232b35d402803470d1a10606156340728030940715b14902a8504a587b0a9600420c2022002b8ba1a,0x9114088206908d9faaa0da5da0684da8ee100ae0e84289348a092aa134f80af1a850dc6413ae3574901c97d0fac221e6bf21121b580a49a9100a577652]),(2408584,[0x114027b834e290582880c0ee100430878c28455081108012b9ca14182729f540cbc2088903b21e5a4036af7406849049a08ac809a4e90c920800fd792a22,0x4800dceee905ecea0510b9d22eaa0208009d9a8400c50eca44208a09225420ba0ba14287c6f9b1d2c0d54dd13a01a3bfd49221519492840d02a5fad6]),(2670728,[0x7f9f2001615d119050a62853dec88b2d01d69a742b35eecc5206819aeae827c3ec1b30c13b2ac01ddf4a941800458fac7111001782e88c90c06a8ab7919c780474d9ee,0x612444690205a21ab9e810c2984c43023dc6d7a82c0ac86284cdc8a40c88309f32282a7e9744a8d26467c00ce5a9489a7fa60893a36697124c2])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g558p : ∀ e ∈ g558, valid e = true := G g558
abbrev g564 : List Entry := [(3195016,[0x4046f9a10c04c3fed045418b4422c3548922f26b68818bb36023adb11a089c213949a363318914795d11401c7474d4c46c52e8520222bd821132,0x10940ae649322802ce398c31671202c21618489880f07a644119490090dbb94244bc00de5cbd120025c3e89a0cd37cc6a61c4a42a08316920cd90400586f96]),(3719304,[]),(2179208,[0x40e87802c6f4c313fc0da34da881767b50093209095b11031735d25c9278d0512389471f22015633aea6348939e43900371e9064c4842480400f446,0x140752f0341003f0dd9954241f74902830904f0f5ee8888003db5a62ac3c102582044f8ea09f12c262540604e5045254742d4282a96cd4125007f23b290b07a]),(2441352,[0xa11002b4fa82339e04087635ef0420078bdd1aa45c1eced00074dfa945a1140507673c820803a3ea3d100566fa24d3120b9697aa408c23140640243f42e,0x110226cbba45e884804e6fa3a5048537e8828098cfb29e27409a057c1a81424d8ea853efac2c84741913efaa4892f482f4174a60c8a376292844501176]),(2703496,[0x18645044220fed7ac508a97a204442d204a8a58029b09a8a429be45063248232548d0529e4811a590a544280a421fc4fe0998b3b206f20443066a,0x19e888c6ced4023977469100671a3ebc42b6dc811653d183246e8eb600882610364c230800465d63ca009c5d588803619e8d8842000ea9ea24c644a02a5a52504217446]),(3227784,[0x549032468bd26164287284a5269d0401013be1120c08a516e6120d15d0c2806337ebcc047af4402128a8800a73f42112,0xfefa100350130840a19058b7a22f95496f6db1d30dfc6159010a17408102002509988f40542029a2ee49526cd17b1043f731440dab8027be61b450205ebbc41393a84c55708096efa8c6])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g564p : ∀ e ∈ g564, valid e = true := G g564
abbrev g570 : List Entry := [(3752072,[]),(2244744,[0x19e34218e6246625424062e08a0ae102f09dc804e2f60a9218c8a153081faf7b92041550873263d604408ee60258222100ae4fa2460847420b0d759e,0x4919026d5087a60036afe110c5bc30a0c42584460cfa8a8081d073250ea23284184211422163143480879f4088704902c372240a]),(2506888,[0x801e1e351c5010d87a0a21260204284a01382592b9845001a5bc86ba8a1c5f44c9192699400fc2ea5a04d95d5a9022222c322041462462672,0x8488f233a8510eed0222830c8810e4de40d1230a3057d3c95231d5c8a8ca10411b202d08f282080cccc20e964fc8234c462e644e011d342fd0461c8900910a]),(2769032,[0x201a21941928305829c600b12d6048486da4424aec39012008d3f4a61294182831d28d004e2132c0ce40b67c008e1d724885082a179422c0833a96c3444d0d115001f70d12,0x140aaeea5920ab6311f1e8300ddfe9122100f4b9d80ac26e4a17441f9ed500274025cd9ca0c167001525a2422e8de3f61222a4907381d11c444922975c8001c13ba]),(3293320,[0x89008f4dfc0822cc4669281cd043e281463b06a2194a40f1bb4e989dd844b02a48850324b0023a3000b65b31e460a21c941446260128d2,0xa0c71042940429c8405043350b8da8a690306b1125b7eecc335723a9240cfc2d94a454e407e9230e908a2b0493575dd3d9408657740573d41a]),(3817608,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g570p : ∀ e ∈ g570, valid e = true := G g570
abbrev g576 : List Entry := [(2277512,[]),(2539656,[]),(2801800,[]),(3326088,[]),(3588232,[]),(3850376,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g576p : ∀ e ∈ g576, valid e = true := G g576
abbrev g582 : List Entry := [(2097800,[0x1a0002a06c57509841895055017a5b108fa88586bbf37198c72830844906a93484046a78392c0a816d9f4c82c52]),(2359944,[0x1808119a826d318282a8d9bebb218e4822ad40632ce8251b65020812a3930462804f8b0c0c92342c80540d2a]),(2622088,[0x88954c00491e890241e2fa1a2290c304489000fa1e5850019f9b4c880f259409108675f4a008a83ee93b3aa3b41024a024bb8c014306172832]),(3670664,[0x25c97a50428221409110a403ed6b02649941822748a88d82908a1b080046a7d222228da04011333d0462c3fc4c2612,0x12820277f27374c4c8904c44207e067b9b080bf6e461c89d005300f491402087595079ffc1100a44fa52500bcba17aa0843307a2502e79b18220b4008c9ea0110c2b1080bf7cd7220046dd4b209284e3ba]),(2130568,[0x803c89b40924c7614004a0569588930b3ab786d8a2832f343141440090dfd19574a15069e4308891081dd03610888161c1fb022]),(2392712,[0x1221194244882c63ea498442e6128280413b9837f114492496390aaa49190273208f338d42136880b27d98492072])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g582p : ∀ e ∈ g582, valid e = true := G g582
abbrev g588 : List Entry := [(2654856,[0xa8aa450d6a01b6f425234b6dfaf608020414d93d843de01038f58c800ffb9874612804462aabc9a980fb7463126d1124a1144229f3c7602]),(3703432,[0x612331214c82b08800bd9ca00840827798c5085f13a21909009d7c210d54549364008d0d44a525749490400d9b776,0x48211450201f2822500e22d2c5888a0d2d31e00d7dd4082aae92346141008398787a11a18c3088c30403ebd50129ec200215beb409410426d8e889161521581391a6110036303d2]),(2163336,[0x9024184098d8535b38944a8f5cea150c259098fe88a60a140a29622c000960f46e0c0505492ea84208904492206]),(2425480,[0x50421379840dd103828b44c9819dda10a58c10400483eea0d1b7571149340189000c91a882240c88025fafe8126062962443de461240812]),(2687624,[0x5431449141a2531b08190c237d7b1099461d1fae8c72488d23f3ed7884283488121ae44541fd6f664506484985d72]),(3736200,[0x92480a1a0ea44444e0148c1040561bd7a10502080d91fea33f2d11a2171d0a3800829e4449125440025fb18010299e99120321cd20c2825245fd2,0x108a31425ae4bb0488b061006947ab62140c2a20bea35d112304c532520224f21180530744401a70da1e3641c8ac1332060003469c8a65c6e62be628909a80e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g588p : ∀ e ∈ g588, valid e = true := G g588
abbrev g594 : List Entry := [(2261640,[0xc4c0c080253ea0120b15d64c2aae2820389e4180110ab00ead537d6b3b0842350986ec21403fbed230800534f4ca8db08222010234035e7c2200de3f3048c281dcd9ea32,0x1607a2890390c1a54224851b48049926944441b5867a8287e210105582dd7d3c8c7931953324f50c1a2ded1265105cce8d21408803f6e412]),(2523784,[0x501c02fb28480e1dad9ae1fd39845578b43062a44bd80301e8cd4a1904a01a0dab9000681e82a60a312f2430508a505007d8761901145622988974452525911a,0x82408fa2197cd47254d4304244940840134fa17c6e3e512211a4aa2341309e221281140c4e42259066435dfc214cb64b98088ad2]),(2785928,[0x9414a09d50c0940808b3173300fdb28141122141d73dde461400c4cd610a1098e8724400880e504545989040cf3b0f200091db1d253ec0289bb32263c83a12,0x407da00d01fffa1652862055e3a15a2a5fa6489321af8846abff743252020040efcfaa041fe4138a08511142acc62df0c46361835890102]),(3572360,[0xa0115b90458264430601495da0238745480176f50aa2299505910b3964f2d14017f754e9240a7004f5e88904fb7102001b0f0008e9dd11602e4250da,0x28242b300815c60af1700604ac958f371205f5787854849d79286a6c00c6250a4c4a3d12841f1f9d05968ecc1308c2400385f55080022f74144e824189339e]),(3834504,[]),(2101896,[0xa8b8422629fe88502410014e7d391042541876c230fa1ae6314010494ee01240800bcff28c3b94282825f6788da2b66450c924ea])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g594p : ∀ e ∈ g594, valid e = true := G g594
abbrev g600 : List Entry := [(2364040,[0x257ec34937c3344958556072f67954854c17d412082113b174c549524038d46a01c41066fc3a28451114184488fdf5ece51ec8996ae2]),(2626184,[0x5130d01192894411f85d1a5023a8963650d41349405401f97a828245080c57690b31160164a249143a8a10c10903356f56]),(3674760,[0x20228b4400c9210009cd6812820e55d19a066a8e98322818883570023d6a29301024ac8828123bf3828104c112f1ce88c842521210fe4a30cf7af4942524002e2796,0x20c88da541d53ab7246594160f48d3b92a8044df490455acc28540cc18e8c1200197762945465120068d3425090020eda8144a2428500270f0c04d418d25030ea]),(2134664,[0xa80488f62898282b24822a258c2843444446904606c3147a54554f0e85922564118421000873d604d50cf6]),(2396808,[0x88e848844b490808288312e400f222a196851ee45255611224c480440177bac10c001caf4aca007dbb18a172]),(2658952,[0x875f72309438d64b051416128c2612528584e425845048c81802c0f64a4b510c27112c11ffe13196461885092a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g600p : ∀ e ∈ g600, valid e = true := G g600
abbrev g606 : List Entry := [(3707528,[0x6020013337215a282b04cf2ac08a13061000d49d23941041082295e94bebb43109453c80f10f561401000913742304c1a6c24408fdd4501002ee77529403ea2992865482375dbe90a210a,0x402d184800fd2f68448411e4a1454a20902192c30445822013f3908530404707b004068fea2a52641085284a007b77c8028fcecb05122e1cea22]),(2167432,[0x982c30d7d550994dc9a6d44c0b6acff8926fdd2c296cb4e250120c6404282089bd60d128619a108c59a8610a04047ee8931100adb722c6006572d1a]),(2429576,[0x441cc88e4a11bef26a924d906b92904003c0352f106000abdc5184864a9420271e42846a1428690ed2407d5ac2d7ed0348187ee6624e80a]),(2691720,[0x31411a4a003fdda055450a432252a41fb64141150671d4122c2ba723eb98411a1418e8421a04f9e02000896cc4a251b08b0a6a]),(3740296,[0x1230581746c8cd1d6001107e240875ea9d26908205e76f63b10952608c80084a03003993672628068596a104004aae413eb0460940a03611fdd918b0aa2c44462dee10e6,0x12148a15d0953a826e8fd0920405213de008f8e904250988aa14641e93cd59f229c3a4d3003c34e85080042fcc11900332c3904e4a10220891a2451514ea176]),(2265736,[0x49492612201c7744216050d1009665d3ca08201071d02204b7f20007c3b50e8c3b1840a4080845e88161580150b63b47c65d22284ac80a57d83494110405d41b02d62,0x8b4bfa821eb3eaa0048f7b29904b3c920b5b8007e17a2844a2e1fea08853ba4035b7912358810b0862310029d70236027263940409983bab76800e95ad6])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g606p : ∀ e ∈ g606, valid e = true := G g606
abbrev g612 : List Entry := [(2527880,[0x4b050420024771409f040004faec3285aa84054bc90508a13ea7489512a929119ee44d5408a19a44826cf610aa277445490818239a04a02fd1a88420a2035f30f0e,0x5945d82502997a8a89214528a08d2a32b04c87a42020638640128012d67708202c8ff4346111099712a288684740710066a661c8efd48f6]),(2790024,[0x558b998232944b2737a038aaba0650cf1800f0d94195446144457d3ce8d892000b99b2869a3d84409d369ca11176a18072c97a2a1210240ee85322b4a1a,0x3202d2f40029be475241161890947a31540528b653321ba9c10d29f941268120220a000e2a3a0a9120c6194282d2a136a1d3210920e3183cc21a80b4ba]),(3576456,[0x24083b990a151444842d241faec46250f71427a89dbad515b7d8220010d3b8f266184c863c6aad42912085022643032c9802e1fa494345737d2,0xa044448c2821689cd0af612480bbcfa92096a9d1194c4a0040812886239f622680101b4819feb782821823e5950008bdc8b4a0c58501220dbea22453f082a]),(3838600,[]),(2105992,[0x874c7c8280a3042954b7284d064a48b23d0da71f11c684652117c2a2e9744a6ac122800413e4501517218ba]),(2368136,[0x1310cfe93a51cd72388889214844088ce223a9021fbb085608a8084319217bfac015569904901494d6902])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g612p : ∀ e ∈ g612, valid e = true := G g612
abbrev g618 : List Entry := [(2630280,[0x8eff34e27ece90c8923054c69509557024fba2492062900869a044c2081850488a046008f9cc44b282958d12]),(3678856,[0x21537f256403998ecb78200365f544a133531c852dba2826629ca0ba152c21462ca0090c4b6955448364841b3db049063a4038e3d02084c8c4567600c919d9d286816,0x191d66c3a71119e9404eff5e9184088c868675e41124a0990428999689da22282142b62596a0129426731d1468a2f7af5ec410010bf9821a052ace28058428018d7eb52a4339d422]),(2138760,[0x22808037a3a6b28c90283dac4102d5be003b476289103f2a6109df906c808bf8428a200a65d4324c68632c60379691124082a]),(2400904,[0x22e1fb2520c20658bf69421126002af190b024a8508017d5e95231a60a0ad9a5109986013643b382242a50c37ba1044590b036]),(2663048,[0x28a84c902009f7e824e011a9d12a34c600a63d14499020a018210a4a947b026e60e8c1111611021004d4e8a900450f58e]),(3711624,[0x31212d504555b411502543c99c81bacfa2751414241b241003ebbe82106d5b287b512c1f30143b4dfc47a579283edccc6481dd3f2241d4af86156,0x11a04a85000553bda227518a9137e60042ed604418000a75ac014894f6c20405902d3c3442505250356fb10a402a8080ba02d86fa44421003129d412])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g618p : ∀ e ∈ g618, valid e = true := G g618
abbrev g624 : List Entry := [(2171528,[0x24200b2cb3d14409025f201442272125fb2c6019c438a002182f79198200aed94112976660d30837197b0490c1b05120044fd1c2254c785266956]),(2433672,[0xa44f7567645c33b11446414a500a228002cb3ed23d5a32d291086148549bbdb31410a3308e4935326397a503042586]),(2695816,[0x40828908b294614646232950c013d1fb0a98ab1424a2248fa648c02a322b37a6557392a3003edfa04492be7d7d1a]),(3744392,[0x1450c780ee44a0058669518a745d4b0570720df100204da8b14118caa001ad5d9eb00c5810a19f60191158d248c4c2ca0b111139e8e8689421140a,0x60207e5e9a22a1a4855040115bb316f7b04611241b1c19cc151884c20682e88449643e42c1a04c92178efbaa0c227179f402a61ec018cb2a5c3102b4c0d2a]),(2269832,[0x51040881b0f286b5141425234895c46fa411601935f4f161e83a574e540efaf21222448806e4c202e814e7d11920a0064fb077305f2203056d8e21106fea,0x140072ed48a15d8c483050193af6940883a76cd6103f332113e599f016bdfd70a43282b56c208628d244a1b1129430b062ff7000542f6d00342fb2f4f48bb0944aded32]),(2531976,[0x80bb0066d722880f03e184a1ecdbbd59293f4e483d100c25b50e46af5483725008b0e26f5c8c24102472216234012428397d40808a294246122301a1b18da,0xd95f00498ba09002727a7348800be67c261388a171693b0c448015db569020a8c2576d69061c024ae85240d9ae001787a0401894ec547ddf0073af2401f567b625201a038011b7580111122])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g624p : ∀ e ∈ g624, valid e = true := G g624
abbrev g630 : List Entry := [(2794120,[0x5041d2c0c5d20023d69e2864bc4000ad9dd3142207844432830442aa2012e17450f906d004984411171b2908efd43141301895510a00088ad0be,0xa186249bfa4912829861904b48808957c881e0e910002a57935102f3f90a895188411f28500a74dc19123104106121de5040becf6c846014b0ba0497d41a]),(3580552,[0x448520140713ea25fba3a25300520d88fa063149205cff004ed7c25125d10c6e6e848836d2d129009aa3282a61002c6722442c26f217d0d64842c63fbbd236,0x202f86a0984db274082283b5efdaa00abfba40da884f3fc312dfdd91112908838f1fb34100098cf2e309524423199036ab9922586412878920c3a7d1e]),(3842696,[]),(2114184,[0x108490043467250183b80255f918a9403211d23d6cb63bf3401a7fb4231004fc7282258234abc84cd81f6477a4a02576eef5209a2903d4710862b22223bb68c66,0x50146bc922c0a37c02123c310601400e66e104505678fa10b02820016d9dd08648bd14188ac99dc837e20200dd294a9c95520bb9a24c0dabfc102be8d46221a0af50058afca]),(2376328,[0x2af640400157fb0420c3a21821610b1fcd60c9006f9d3a208219431d0f7fb61024450e458142900227ecf53057e8b74200792d134c509c61403eedf6332904a2940b72c013d7ea,0x50c5493080e99041d0b2281a24262daea5483595253148952418630014a5ec9489ab3002f3ec8522525a20ce8840acfe00aa0e850814a4f2344049ad1402]),(2638472,[0x2411a5e88c48a132440384bd1da44eea15dfd80089fa212449420c0aca0186050c6c10a39d11548208aa81d81408027ff50ae5114228d6,0x2510a30a122659e9ad11d79514485e93d3d01c02091ef2254ca49111097215f90aa433909241a44ff82aad2])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g630p : ∀ e ∈ g630, valid e = true := G g630
abbrev g636 : List Entry := [(3162760,[0x241ea07218417e8ee896045dcf801107ea21184c88a0930465e896944285309495261022100d206ce503bbf438288bf46449a6447c1101ea7c2,0x2005fdd3a411406840ad283e49d8e9002c59dd039f690148464154810e4a18544a5b88483c0420d94f4844023ef7cc4b4a91ac22417881014400ee6f2125406c96458b6]),(3687048,[]),(2146952,[0x8a044800fb3a2484012cc706c5d288c2449d91c340888b1c4945a8f4a1f0c79298a12231210807b23a6f12506a84488801ca5d1c68fd32,0x2c048120821325044ade608c99915e4f6807a37678801231b291801adffaa508c9624a0629a28464ff286b28184b002bc7d1830dc21074030007d3d2280344ec4487d510d6a]),(2409096,[0x1204425c4a11225989428530b0002123d028802ae9fa285e8844c40f5b985d48a0042d3b9126512a8aa1d868a01f0db400a0794f004f83622,0x4e084a33c2489241320824656052222850c57de8c442200ca7f9815862b6745408008eebb11f5472a283aee3ec15802d71a4192208da7d884a602]),(2671240,[0x14205abe00234fc88014c30c0489f6605005f96107707c8c091fe100009f7aa6d004fb74468429f18c618a46293174450a36c02d5395b0850988a58142a49de2e2756,0x251ba6ae86314110b449403064ba3288388f44902a1b68848e449a21508acd420810f4a3a0989511acca050e0c4804d038bda6c22800626ec35182808ca]),(3195528,[0x1020b1cb140a61a8552a052b83e80828506ca085071005630d9292002683f612429d4bd62da00435f4c905f5ad21421013333a263100582f465b93063c1b408c220766d3f2196,0x5521960b81f4ab10e51c0107f5a8c15a6086714284648500a8cc7476a0d1c1b48d31004cdfa108024539526142895941804405a5fe24306c02e24540a907a226])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g636p : ∀ e ∈ g636, valid e = true := G g636
abbrev g642 : List Entry := [(3719816,[]),(2179720,[0x8a09312455f7df5c880fa45920021834c8451422184284aad11841125528568d9fa2143f080093c346a89004bf66212508cc463841fdf4662240e143dd20011d7ac6,0x27d20204ee222225fbdd4d7118667a162ca04e31484861cd9dd2840cdff2044105050720594922616dd28c40ea0a5a8902110a8485025361218249eaae822]),(2441864,[0x514d4089bdd28a18a40fcef090555e90f433dd7ea4b5402556c04c482240009e3a8f789b1b002ca66187f31c0161cd809517082476f229c44e4891e00327756,0x128052667d1c40af45218477c850c22002a47d6a40420d4868fe3052c1055936c2101cfb88906f9228be885a92030f501241b2120761f349386016b9c9061a20c1472]),(2704008,[0x12287ffa31254842824c24a6380943cc1584002ea87369052a1e4cc221743f61021f43e80c20202180445d1000ebaf220101fca460884a1a02c481001e9b46138f48c5a,0x828310821265a91488309baae6003a880925dd52512801d0fa8489284a055098a1000b89b3da4408844003def6098602048a042858a09d0f6]),(3228296,[0x4802fa74f4a93f40449244a84531642a4ce0af6ca1892f69b42a205af7c285944305001979d82890c224398b734c9a69182edb6885443cf208de18211b6980832,0x4418bf087042250d4850125142c46816444c16cfc5064400fd7e924d3122112305028831bbd471175363288498092cbe929126822b32822]),(3752584,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g642p : ∀ e ∈ g642, valid e = true := G g642
abbrev g648 : List Entry := [(2245256,[0x8522104309886857c9c441c95be902c2168f05750a845050410a119324102348e91957526121e8f932205570f434861444a132,0x444c1bfc82114139070b72044a829300011597e2821ac910813d47ae6444aa7c0ed5a6918853c874f115d5c56ce66242282c55d9a8c32088037afea]),(2507400,[0x23bd7e485b3e615399512130748c3158890f28aa0a640970dfa0368f5192442211501a21108a0801257080b513242b9b00821c8108a4218a12ee,0x84f8b20c3240b8fe4225904a10460c445828091206c442d461b28942a50a1d566c410e41c7d612d2cdc01b80e8930080c97210821c3f90411b6]),(2769544,[0x937e03b3f6800103000ad574540808929bd69611e81593d40ed2d0a218c3095592755132474dd021281a5eba82b694521263a,0xb89d099527890389e8a2da38844aa99b983540435c30cfa18a4c5014c043902f7f42c40e30762b2fe2d1394453321ee527845c18607e07bc2]),(3293832,[0xca7295860850600461d03203a3f822c62100388fd1900333342c45094b4a409bd721241b280275fac742142000fefd21874187c2,0x5450a006b7f91a9219488a000c95fc218ed129a4735ad460889c8c0c851895616a1096bc01decea442fdc348898100fed3b2411225fa954a2262984d4290632]),(3818120,[]),(2278024,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g648p : ∀ e ∈ g648, valid e = true := G g648
abbrev g654 : List Entry := [(2540168,[]),(2802312,[]),(3326600,[]),(3588744,[]),(3850888,[]),(2098312,[0xa1489028349413ca400c24ec5348451a01147cb584c7c04a6c2041023cfe9014d0201e3ec3845b64821430d90225041313e8e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g654p : ∀ e ∈ g654, valid e = true := G g654
abbrev g660 : List Entry := [(2360456,[0x80839d265180220fb648450c9251f948a112241041094846af44ca0d02aa20890892b39440cd7330e108814f86f9489505abcf44e]),(2622600,[0x14407823a2a8117ff582be2861308912708ec14151882040128a0c883e81c919ae9b54a51af75443211403940685eca10891adf9b2152]),(3671176,[0x10da09d5a62228584140400e50b71669d452b0a602c999a22848983a60b2800f27f4284968225c8c1400a6125005bdd2884c2,0x103ee3f4654f375ca62503ed6180d11812000c000d79ffd01104f4c80982bea4b088140816e34744112329e7411fd027f944010f2d86c82386a28a43108474a162]),(2131080,[0x2ad722d0878e48ac8c71527c37df230951499e858d11777c0c50011a8f892251665081ef7d288830ce]),(2393224,[0x80dd3a30c50907110ff294000947e844078d750d03d13e894968174c711881eacd407a7e808288a26134a88aa2a8981b212ded20a90a065a]),(2655368,[0x1130d1bb90622c12500125f304482d2728141324a40332fd250013df485989a00e22408a12076eff5091102025b1d69679d2db2d24539f80171cd4a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g660p : ∀ e ∈ g660, valid e = true := G g660
abbrev g666 : List Entry := [(3703944,[0x9050684a84d46b54596021f6c820a028409eb90a4a000af3774a1225832d1039b0a1c80fce3906324309a04618128ceea011006d5db099119c942850884845d62,0x27fee8a290824048428005383a24813e0d11808c1160448725215b3d290fe90f202c62d3044a950906ca19f892001af7d6900e57b15f18b1e9117a]),(2163848,[0x908863aa87374300097798d78a061ca49e5c90015a5cc4aa00e6b7ca2020a408a8a6a5257114c2864919033d8208a0a103d2cc20697a]),(2425992,[0x22852c201e87a124c54533e212278879608b4180789bad622187623695009956e4510905462312f20821c9601230ad7ba0e8cc236]),(2688136,[0x4a6d2045141e8507bf57613e618366005dbe8a073ce501622430e88501991a6c764a4a2ddf803f477620421403067a8548125a7404c0950e102424ddab5f1458df801ee4d3a]),(3736712,[0x850425128321214638c51202687c812a228e88a0b284adba048440860920400ac87bc99006e67f091e97002e66a99131588411411567f2447a2d2c02,0x449290df757481a40183b9880888a4228d1b6c61010d641885b808a171240ee07a1a20681cc6a8a050898cc416d9aa6a0a50058dd38910ca6]),(2262152,[0x221f59bb1d489949518a800143f54c230e61472483d156727e8306b2142a88a1112aec09d8248587bc887fdd2da88486b487355f90084004d9beca31c302dab6,0xa62b47fcd7da0288294d7a4a04002173b0dc941069369d085ca187640e60f944531e6221a05048212908041d1f212402bc68911128290015d1d12])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g666p : ∀ e ∈ g666, valid e = true := G g666
abbrev g672 : List Entry := [(2524296,[0x6120c02a08ca278f45860c34b040020169caa3b100f9fdb0c373b5ad13a00bf0d19230812809cbba6724a42f3aa6401e856a11277bfa18e8810764a12,0xa5c89202e974f2f88d0934120548c99a921d4889009021a61062501b167d85462988741ac989068392ce96008c074e8458a099026]),(2786440,[0x618ea2e82210a0194c58849d11320aa62a3e91094820859d3916e30a00e59d630401d87643ca84300263e461e1060d48071a6ec226e9e632da02017093cc4a481acfdd282206,0x22848304ac880460ea019861140820ba04e109288500468ba6461013ac3a98b151e4f525885034214410154ed94880c9dd00209f206]),(3572872,[0x16148401843e855164a70f5ce105821207602f98a94227a04237b7f48827cc30a0662901637ea18d018140fba49a0610c020248a041130fec11048fb67a,0x203aa7a20402626918a14506dae8d2302a202679b46c3f5d8002fa6c958c80a4becd30722fa283431cf017357e4881d41ae691800a66e9211401067a03c8c02a2ee]),(3835016,[]),(2102408,[0x15544821289ef3dd081341408c2a018c38a50310e20603540037ff279425000db37274a2a301147d088008e1a884cf55a618311866]),(2364552,[0x1b938a020f0d843d8925a6402057b1a8852c80350fd2224a20452d445208cf44222633092033133d258c2461ad3482a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g672p : ∀ e ∈ g672, valid e = true := G g672
abbrev g678 : List Entry := [(2626696,[0x2304c085fa42184532033eec6524c83a02124b2247a4a211264a11bc89d1948169a4e412a4a100a01288aa862810428d40a]),(3675272,[0x504041ac182096902aa9877439f688a0a20076dd0224b0c400a6ff10c028f7fa0441293c00491d2a2564410a018db9c80304df4810cf44a18c22415a3740c4402b83f5aa184001ceb60a,0x40098fa259650456f9862026c3a8a7442282892228800857fa7888051be89426918622c248348132a1dc89241508900114108848fd4c626191102]),(2135176,[0x12850fd7218e889882406c618001e2fd837a4016b0fa048441b2afbb8a044c0d20385b464bd4a01843d0898eae00027f650e4220785e2910139d391a]),(2397320,[0x6e4e003b2b4c8c89d948c70ebcf84460a421a008c20b0ab618c70025ecd02a080b5f8d24992844a548dba06001325e4a11406]),(2659464,[0x480470790824fb90d2511114286037f70021cf9ba46014009c3cc524921126222517262c649ad13205f2e9453ca00416360221590192b440e]),(3708040,[0x121800271ec339c7f59f141d6014c3a2a140361660444ac323042f6c018ba1a6518223185eebc2a916a40161db4c8c5122694c075ef402a80bed2a,0x109f0f82a22ad528e2548c9de022e1a8121df1c8e2420868899081acfbe132046199eabd0910324a17d3c120907360e8992796c569046911884113ebba])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g678p : ∀ e ∈ g678, valid e = true := G g678
abbrev g684 : List Entry := [(2167944,[0x989a50307ea8d8eb200e339914110892e8c2119dcd286880781b8bc92ab80139de11419400a193b39225484000617f0a8804fda7b692a]),(2430088,[0xa956924b963a948110fea040efb3c450a145120a00801643d0b10c2b25c0d8d0180545844492ea4f1a7c48844841087f96]),(2692232,[0x10059f3cc418944442241f3044420466ed1ad2da2e4850c8f459bfbd8a84001571f6c8a6d47bb3113eb490454142002d26d12864dfcc6a]),(3740808,[0x142240b2ac00429d0a5113bc161095143220bb27d3890901ee8de8d11bbb831c5610027bf402163218cc8524d38202082388c0378b92c24a121522f7cc124a0a,0x1212864869a2051ce1600635fa64a622f83d016240095b9840927d69c6e6e9092c100bcd410a43009febe925318081348114814496ea44c9e003c5ec3624050e2a1a]),(2266248,[0x2509164a3bc45000187dc09103d40da3d08458262202000b12e8a28073f1f84018518d851648d2802fa6b8b0a0b3042185861482065ccd0056469d11a7a46,0x241213e8d63280057de8c80b989ac094405526c22007dcf314ac143fa0eb28032400eee65017204388bd90a092071c78b4900bd8ac733d9408c32127a96e264f46f4a28003f6d02]),(2528392,[0x60246fb8820831750d2054db64930b59501c1014d1526228beb9d9298982222135ad135110c62913280531e43000dae69111004aac8902a2671efa32,0x4c664a41311ebb0822378d1dc3d1602336ba820624a0d10107dbe22148c0420a673a90c286c682a984ab02ba18c0ce829428ae])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g684p : ∀ e ∈ g684, valid e = true := G g684
abbrev g690 : List Entry := [(2790536,[0x20012b3dca92a4011a9fa045d4408885d8440378a691842d18ba40404888a4c12864011403dff4222872054888430007d93a4a404c6b8840018fda46,0x611038066f3a0ab020816576b103bb764012208a0c89bfd5ac1548806629905044a258a24232002033e4d05094c50681320ce3d82425568b500e4fec84c122023ec8c2]),(3576968,[0xa2993bb1588612a84090080a514026d61af542804248be0b64a210ca497d3128052a5b29804d9ad88c4a856152400385fae1004bd9a17e231485b13a1a,0x2208317202900942800c1be8c4a91007f5bb11a94028687d0c036bd0d12a608a00b03d587166d40aa00b1590854eceaeb2022652325182c0c5e6fa6]),(3839112,[]),(2106504,[0x2822e8412427baefcbc4329ce004bc389552514003c96cf6440f912082a8985288a24228ca66c0166204409c927e25460a0634065733ea]),(2368648,[0x217bb4585901928ea09214723294242a5001088f4ed443194a11a48110240dcda330452e02958340910a1d2566969504403e693c0850e2]),(2630792,[0x88983002556a149442a97dc5050ea2f45d8929088a102707dc832c06323906534849233d206e46b006681088ca11314fca04882a8deac86002a939a072])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g690p : ∀ e ∈ g690, valid e = true := G g690
abbrev g696 : List Entry := [(3679368,[0x102b770038ef90f0848989fd3d28928424ae8ca66247aa074cf00306f31a92101072211ae69fa5100ba0dd04c2391cc2c0be8c8e7e5689e8e88914419d66f504482f3721a049244a039af436,0x150b98dd4006280c96669521ecfb0b411c17fd41394608cff7a44b020c30808c0390a88404bdbd188430120e567e5281401298c85a902806209dd21a70c004acec6159016]),(2139272,[0x128a82008400f876cb1a0428854fda92527709797c8d55d11604409425185081988d2e3c635a44da30821e6109add72]),(2401416,[0x2a6069fee91759f447106009d57486480451c6c11f50c03bb9d11207449e8941ba822e91988dfbd2a225d613ca1123c420c6a]),(2663560,[0x2a5f5494368bd9dd0149611c43185efe855328506cd47236945c9045ee205bdd844093dbe4229085eb04ef3d2da]),(3712136,[0x30c01d75d0e5bd86890cbcf304ae5b16608018b3b0565921a20a82bf69942551403f0d43a59bdc84630bd1ad611235096895e421110321e63c00c53ca0ec82a6ff432,0x145098421f0d2348df6a9a1204a4d7208204b1ae8da5151d120a4ff402440e33cf4e958a30069a75eca4283050e2551ca8001c8d988110a8cb2642208612]),(2172040,[0x4302b092ed5987510bed75ea47a6eb2911002501e8f2009e57209f222c21492498a080a57540cc9ba06417972800086cf211581001dad7c3e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g696p : ∀ e ∈ g696, valid e = true := G g696
abbrev g702 : List Entry := [(2434184,[0xa0811407c55d600c401541f09116d7c3516985aa02048a1205189489d6609846133a0ea3d84500f8e7d412ac0c24202a7eec838c8e8037a6]),(2696328,[0xc066bf50cc982e013d790c9128600f36e844642280122b37bf518622965a10f748b4c042fd2946543991984482120c8fa8e8246]),(3744904,[0x84a96a508d403899d804c1648e536c92842810a40012e3a5855aeab1f9bd028aa6647c3c20c41fec22850812eeaf94aa79248d084a1418fbad28ea,0x450ba210a049024cbe40d419cdfc462a43094465140007fae98a285008240201ef77fcbc802653d1401faec272c12b574e4a65caca4a3fa0432d30c7183b344ab28316d02]),(2270344,[0x46dc2029a0493d9d112ab6526828c48331e3977608b6c43161c437dfe3c809d4cd3940b57c0160a3da8153f7f51165e4d05c4d2,0x5145d002573ae55405dfd9844891007097306e40262ff87902ebb5024bbd246929438aec610ddf5a82546dc3a8c2804a4bd12504c37c8906286de4aa0434d4122]),(2532488,[0x1600058de0615218217b063a982250439d3f209284c05141008007e928549da04290c3ee00aa4d401250892410ab3ff5e22481b8f6bd23f7b880327740490482c0819d5bf2e,0x402fd73026202b96c96246142281110a011e21db06a2544e849446d242b032d8ec32e7d484c25500424c048205a49302490a06210664763a]),(2794632,[0x8d064090e6fe006a83da60fc87b88c1624001b9350050010535ac91e601e0f4240bdcd867a52112800959d82861c24db0890424e81129702021152,0xe51c8a24183cd723ede200f5c3f5542800ae6e8e9512318f0157fa272204460994a0054af154000b47c8658bb35ed8e94089e494220822a8dbdc0d200270fa10a6021ee])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g702p : ∀ e ∈ g702, valid e = true := G g702
abbrev g708 : List Entry := [(3581064,[0x4113fc206589eba34040810263a10b37da49ea08208a016cb51c8951d492405592912b007fe3498ea2b4400d79e50fa40520ae9126489436,0xcfed409d8d68c6241244002467a648dd91b450024534a402453da54be0869141d057c940156ed42a4118ee482021c24e46f4422506c5090c0aa0f1804f3fa54900565dfc90030ab232e]),(3843208,[]),(2114696,[0x462c18420226dd1230002395c460a064a440e529d7918618060d9b6725104489284826b29f144019edae4675b081a4108473e6b0549128ab509766c344918071d55b14aa42,0xa1200403ae6b9204dd04804c4004fed0a2589b07dab4d02e8043cbc900ce3a86d19e36224101efe350af8c11c03b1c926028c2a5128364005a8ec92a]),(2376840,[0x2a02823688a04484ca0d62ac102fc7351aca14b4404cb3580221001807a3093f5e3754e4a080a70b9ed4019e3516c9282c32f7a1309c443277801973889ffe904e,0x5042fa1bd0a44165c825040204f39361605358c1b0d10a897001ddb452587843004250990c5bd010248302f3a3e80843305084091aa75d48b0941a2850a823432]),(2638984,[0x31401253d01042be4505a822a7a43102c7f954072d9a8207eb98a481f36e8450094dd160550802b69fa8d50024afa887cd05a52074894835604d593a1422a850b88800ac1d2a,0x5870203ffde9a45688105e3d2a48b5f4651b40e309a07ba050708dc8244500ee2fe4006b3f205c60922353d2870f710263cc200ca24a24a2a]),(3163272,[0x104848942427bf4d28a1c3a3293084783d3aa88859a2e4a90d0214618310278f00639d02108894a23ce7d74e44108b5a00157b44c555c94041a78699d2da,0x49ab3a848b207e82892fa800085fd01cbb4d18e258e3041056317a806a5104a2eaa1841136c2104d48d1a08a84163d800bc3e991e6cfd2a652420969d1b988207d8b91a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g708p : ∀ e ∈ g708, valid e = true := G g708
abbrev g714 : List Entry := [(3687560,[]),(2147464,[0x50da71b7002054089fff287d582111405112989058a09dc1522854942a54549617e80b08942aa54c6f53f887f9f51d301be78200282c6,0xa0d405b3822114406102541a346c052151001f7742a516392980073cba7082084e4132acdb141141800dabd0554284976f50811a1c440f537490a8402567ea]),(2409608,[0x93b7478c20c18612b6248522037c53b4f20786db2da0f791d1240a0aa7334a0b40bbbd2120962d120043edec8400438f0e10ac77f3a41508aca60101a,0x242991ea96c664992228203eb087a44fb968092a0240c47f2421fefb048208a8e4bec61502409e424b06840b81e4000893d18400620d3241e87c8424c0930abc2]),(2671752,[0x4c6dd3100208e85211fabb0e040600e7bea391802787e0830c9c002f0fa484548255d2a09448092848a2101024a097cdd100de29d0930612162db5e53026,0xaa8400ce3a654ad48a192aba8204ccb2142a5400a7bc94898a24f22424bf911a8400531f49502b927908033d868128525224422c408b0ac02]),(3196040,[0x801183d21d25069403b9ba022816080a1430033db4020139b3280b8c00e08740514a42dd1d1198562f94358200049e6840828bb697d7288442028168093ea7a0a402d5e880ea,0x207d9d10843c0316e8522d07b50ea516a006d4fc480b51ac2d122282c196248a9981318746858acc5928d24209f948d46a1b688a4b20601026]),(3720328,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g714p : ∀ e ∈ g714, valid e = true := G g714
abbrev g720 : List Entry := [(2180232,[0xa0c927082141472282482114034ae5024929423d7225410005abf20410319651428628c899d1b25e74044a0a25454498f7b050531ca13100456f2802,0xc2c182d824ebf874283510e3e2404aff42725c4b090337fc4900125748c4a24028dfa82349000c8acc2860c0613dee930a14580332ff40a8211514020f7642]),(2442376,[0x240a800651b612200428f45282806443a094943f4eee42284f81d0a27ec487409259c3e30c2740d8884ec2f31884efc8e8a9104400424694444c1dfaa228ea932,0x85fbbc904fad02208bb348a624348968204885914092440050cfca30bf804deb8886082c064fd2467e5d29e9bc9288691222000510d72912]),(2704520,[0x806fbe00193b89411b420050b7a2e6059c3001f49c9e4c52210d046d0a0964dfd7428c88022b66009495f41e4ba187eb90a0cd487a3e4810054f7436ac6b6da02100b57ca190e6,0x408d86e2807a9bb159406a6788c51ebd6105422b02c236d7a488c8139247bca0113fcc4910a0552094041009c8e846c95050f1405593fd8391a0a0206116186]),(3228808,[0x20bcaee888a4ada3496f7440310c909fce2442b587d88ca00557e9c984a10077a2d0a4b068880a1d072308bd72fd0020689018d7a01402d92dd072,0x4484b444234a6ec64ba58457de449885c0f0078f7946886c42a18ef94cf7230a588820404a2b2497d7b379e8c9712200851d1b289b5ee]),(3753096,[]),(2245768,[0x4101eb48904abb481533b888808d0986e6b150953040054bc20aa450a32884cd6000a37f61129000a97a2b202144d909c10a0a7bd4c77309041e1617e66a,0xc03eee448a2708e62098fe429900563fb1d2c8dca162248d9a5b614142949d250449a0001a11f158230231ac10c141a69283f4b50102720a4cc8e820451458c6])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g720p : ∀ e ∈ g720, valid e = true := G g720
abbrev g726 : List Entry := [(2507912,[0x12800a31d1590903780119ba5489222042fb6124b32e84d209028892fa840585f3062997a602cd054d04c71d8892513486132450503129000e42fb02fa50261262ae,0x1a028000fa3b299013b4b208500a4483915a10948a18994c488009efca1294244c94502e53f200d0528a71220032d7a16004090806c8f9060810c01d2b4da]),(2770056,[0x4a12424c34931449a04c578d85879a64c8116089007096028b127d1dd218475230e95ca9a902206098fe00a38d90c40f13f296632,0xa830040c5ba481e9022687334a26a01284948d2c43f824e8d504508771d98b78416a9e101cf5e412250d45652c2e583058fa25060ee94804941890a]),(3294344,[0x40f75f4182a84a33aae1818400800b9dddd50cc28452a43e88309321dd7d901509404c9e9c8ecad1a8943b0c880475e61430912e882f734000a31d89402,0xaa288a856d24081a038c1dc8428d494489230a4491061d28201347909471f47417292ae81387c8e75093144481225094fbe3f60175e]),(3818632,[]),(2278536,[]),(2540680,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g726p : ∀ e ∈ g726, valid e = true := G g726
abbrev g732 : List Entry := [(2802824,[]),(3327112,[]),(3589256,[]),(3851400,[]),(2098824,[0x25196a01c818007cad3a24b51910e8cf49a1e8c03d50faa8337ad841118bd27c328031d9ec1081282000129f4a4802bb7b63132868281becb7c4a1ea45d5d04622,0x881ce42cfa67b488884cea3001314cc3a9091dcc100d2069508491391cbc802014afa0211517f5d454405d2750ac9844a804a10862a45422a91a]),(2360968,[0x1006bcd8e8af3b25a37df9b217e8a19c63ec800a17ee94b45813964c02f1191c44500e8a800a3aca088922599408680398a8d1222c17a,0x1059fc210aa8c9222648400407d12a58018bf6492c39269f65ac1809ba07240040888d4966c14102516918eaa003577ac1062078a18c6dee849881133e42a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g732p : ∀ e ∈ g732, valid e = true := G g732
abbrev g738 : List Entry := [(2623112,[0x45b74d412300134eb48928e912a50022e81341a3fa5c84c2020a0d5a7d9a95428212402222bd258942224c445bea6a10e3449419cfaa481ed7e009473c2,0x417a1722c21103214104801028d0a240ec43b804001f47cbe51a124153426c32910b0c242c87b21e22251197d5a2def9242942a0906721020d2]),(2885256,[0xea0cc229200908b0650c4f1c861c6a1300abc688484ac38008a3f88867b5003a378a048422ff1b7ec7ba82b4dd0a87f9b6c0c4a01669877446c14431df4465454b1122,0xc08219a8842aa2908306836f312481481447fa8245def230604a82062a3e8f3244b287accc2c62410f658d840d30895848025b1a3542511480e13d180e]),(3671688,[]),(2131592,[0x44eefb00842a248d42841a0e717a264c60c082c008c1280d1147ab240a8a2642205f27843934091f3a8e2890b290610b40869909d9182064a4a,0x4918a0918ca1197c9d0c26a0217691e3c71e545031cf267881c624880029d6a0921001dafd0a560a7be85ac2a2890b250830022c7b0ec5042120812]),(2393736,[0x88ca9861251080ae34c90002497872218600651745598a0602105048c1048b504a3068024430c10448a3d923202ceb236894312652,0x25115cce083844440136ef2088c230a1032a342173250018c34aa0c77a837c21321c42fbea24be5736c830c2894c409f5d9492b36002556adc628b164918af089789d411400fc3ea]),(2655880,[0x200fefd4901bbfd4d64147b88f8ffaf27418042124a0994410d71de55e11092569275f4c7489280c1ef7edd4c4c54900278e42812314f492c44010b6fa2a,0x14625abc5185dd2b05e4a208830e4fa91088628c30bde08188910a6b0d5d6a0c4a1220017d3670911d4925024740ca20c22902f1180251fa22])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g738p : ∀ e ∈ g738, valid e = true := G g738
abbrev g744 : List Entry := [(2918024,[0x92f8f224c8c0cb6132005f86c454114630c3d7248452c822c228c25092ae72f8261243d0ce39880800aec9e9ec921000fc2e410318d6a5084410890d6,0x495958112c8f4ca860a0235574a6b842929fefa7a80c6510a08914339085208329a4d1404265217cf38013c3a25200d71c202882a3f430a90c2212432]),(3704456,[]),(2164360,[0x4a34c9ece30a1322492fbf48f07afe7802f52d2358394e7e1625c945004087ed0a2831a008e0115f91c341964012d5e42a30c624e240ebdd32,0x288214529808221852121151d981f1ba2105ddf40509e6f6049898491480ee0e7284117b91ef10221b8008e9d399280c7c474a5a42a7251ed3087ee462a]),(2426504,[0x29b03ba2013a92200c479f61ba5850594d3e5a8172c7815465a90a859909201282826044a019225096082264325312106c55d86140c69904e2,0x109266443413be92a2b91a0902210cc6a07211248e102a55b0c45244e2136b1d8844fd7c20a84008ac1b292100157b429a04a0888842ffe7dd2507320795011eba0a]),(2688648,[0x8a12940b2480a1e910a41877f2a0098d6c24c68d26ca0cdf80d1a4a694f610331a7caa8928894026c6d8ed85340924bca1432119a816,0x985049edae402ad10a8b0d61ca60314afc81a25319010c08e1a8319244cc804a5e89281fd6754512000c56c206964178c00ac1d9898ff4c0c58e6]),(2950792,[0x20a5bd32890a93a57528a914b213d84a208aa4006bcf63a2880d3d6e4c845052682864aa23a0227f712107bec05410c26582423e,0x713c8004a9f487a97a2225c8227012a1092521408583fbe2322b6332a43b2f364a3af7ba902b07e8d22461a09a403200d131839fc69022d2])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g744p : ∀ e ∈ g744, valid e = true := G g744
abbrev g750 : List Entry := [(3737224,[]),(2197128,[0x994104d4867ea60058b3673229d364334426508e8215428e52001fd3d8924694800d7fd410a567d00217791250202c9facbc83e9f28d483146e4228b50e9346fed22,0x20d5e5ce464086b00501b1bf88921c790a3211108527e0094f90cf462298caeb046de7e8d87a7d85a504fee391c908043672a142a2740421112]),(2459272,[0x4020fcd924c34e00a61d61188403b45d432244002a89a428c5aa2a4708808b1e94a6214bba50cd0a889082e23d142244311108a3910265b1870421737da,0x241c838f28a6280160500ea8c4179f54c081402474d91c422800e21d00a153f1e918a1173f25f4f49608c74404681b0590ed5cc5642224e1026]),(2721416,[0x921802a39c10fc6010ebec0892049cbd03280838f201a8502b401565e1a16011411261308605d0be8294178a05f118a34108db5bc6811402661be08e1d09e,0x506104b6ea14100ede5bda86a7c018bf6408c144b606b0a27f503b0e98a28122020c8913981f4d14024ac311114034441a55fb302222b4a00ff5d1b9888ea]),(2983560,[0x42258a85e82f409820a0649404b12a57b6ea422116b5192b243e1286129002bb743651434430487b2de982a255690228e208a3fd102,0x6288ae8c1000c51ba2b8ebee005116a11a967556b0241010950528002b9782078ae91501c47d1042001d7351c8aa9d26501f42766184876077e7a4a044ad4822]),(3769992,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g750p : ∀ e ∈ g750, valid e = true := G g750
abbrev g756 : List Entry := [(2262664,[]),(2524808,[]),(2786952,[]),(3049096,[]),(3573384,[]),(3835528,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g756p : ∀ e ∈ g756, valid e = true := G g756
abbrev g762 : List Entry := [(2102920,[0x613858681722248b604301055430122bd84400b5869524a381003e868110aa2ea2050da5224612ba11a427e3e890819ab7d09550939d700714f4c2,0x34f7682a2505ad47da44ab6148acd60891421a4b3af101241a1410244671eda444828b2013d15b19542448187f80250e95282828494301795ca0112d089163d0010b53ba]),(2365064,[0x26009f46424550b06130d625113174228628b0508cc50a055090c2a258def8e801f91d29c4984ca56510891981db321a836,0x157282007eef201a2b35c00785d59282113233182acf0012d764bd069ef2250392fd5a9701220a8bf001eff318956352207940379e00567e8484854988c4002fd3c2]),(2627208,[0x41263f9244923ab455050c36440c15d2118750450d23033996e68acf7446203b30fd2805207a389514a40c11b248500628610a,0x8c057b9faf21a3be4214d054b7ba04eb434d32aa4b884a928252a0c4a42091176102102e5fe9cc41ec8d0842282508bfa8282742202211f89540bb443a722240a]),(2889352,[0x8414f1fe4269201148da0811043d500164fd692210321890d42820a143a4e0bc04255cf00128748d0441f91220083e761211001973a5843112cffee4015cbea,0xa0114590a4c5319441099240d034e82c873ec01bcb6022022f744050114063b0a78442285b86c51045d203623a816d80ee95cf090861758514b552f800d3cbc3c474042feb081a]),(3675784,[]),(2135688,[0x8950c0a0c1d3241fc4ee824941045d2512044837120448c1848c10846c9444bb2128d3501061d918aac000c5cf2944446cfe2a22836,0x284c40045168d113ad01257fa8fefa41297543607d040de2d608c44804700c8d91bb04200c6dd0512d4efa9881ab9841511889163f94088055f79802])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g762p : ∀ e ∈ g762, valid e = true := G g762
abbrev g768 : List Entry := [(2397832,[0x2014fbea19183012b4676018c338c584a18c3124406c0ef489183183d8bd190c50d1182054200d103b08889d13ebd0a908896094a2a04e138d22,0x140b5ab94051410d4e3d6a2ce98051d6a0d6923000dc069c957c06aad29cff125d3834c228092a50d0c03ac722647292d8abca08945758993c1d9d4021409f64003b8b632]),(2659976,[0x91a0048652edea1508514a2242a8534f0021634840543bea505018075259d5b0d40336024ac6130921000ef9a318205aed21c885060a51ad007d75d303756928e6,0x2628585003d7bd5a90000fb79284b08931e200ae2f2c622042047d182184c246140e2190c02f076f498b32afbda5808584a6151128a52922]),(2922120,[0x83457a8b51409fff08962198632624020c6a68a05084016c375e509c546340501a771fb0d28490fb4e284a0d020898907280940512f468581d41152913017287a,0x6b4d82912a18422010e8409111a2017b7d2aaa2a1b5f94421830034cbf92a48cb097a400318f44ac2901be76628138bd410c122d0a9890a2a]),(3708552,[]),(2168456,[0x2683a31204c143592106a3a3a9441174430c018214a491cf0e10b205c6d8488a24a3974c530923d0ae946ab04ca02e2ddcc8c10647775106000656ece58a12,0x88002a9348a8924985dd251c47e4688d2121bf6408a8012eb7f092719734a3211521501945001615a7201871ac44011f5dc3070e321539aabd0898a0ae27642]),(2430600,[0x8209f0429c42835404124149fc547f41aa965e90822e815953241c846821c5fd206140709dec3444faccd84008078bfa8a09424a965b8e898828c869044202374f54440918dba2212465a,0x41593ca145434488a110c2b515100ae798c5609d64e923504941dc0a24385130818411a494031b6b1fa400a3ddb4d000151fdc802a30d0a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g768p : ∀ e ∈ g768, valid e = true := G g768
abbrev g774 : List Entry := [(2692744,[0x890108c22241733080c16b11863065ae23a8c81055ec7b41019e438402e1fba445062a88ea20119feb50151fb40121f6780278f4208940a,0x130451d104500cdcec6520192372256af494f63a2d04049060029d6993001602bf191173bcb5080168b76862a2c3ab00920c75d40a496d79fc90106177252489c02bdd2a]),(2954888,[0x58401c13a1222daa849a16d56180793ea1448682244a4035da78b28117be0033c720df0817f7a240082466d82952952074166992450a500f07d48d7c8180491122,0x28584581a2400085fccc5430861d124790986a985ac480444400439f67284850530c46e5d414230e938f6624023c3f292297022]),(3741320,[]),(2201224,[0x601493924624ca30a4b9471a82846913e3e42813698679100281fa54ba9774481450ad49345fcda121130a0a95383a1511a2a12,0x977810834450da082686294132683a48094408516d2246144a5100e547ba21543003246e84c21027243d84244ac5d136031057fb31a402ce3d299202b23003d368c50402fabe402]),(2463368,[0x44521c82a442200a26d31820b93f0f5e888c203a6f4142126901dd6760d07dbdd28310d357dd29186053a792276957fb0016bbc0af36a16409900dea69d31b3212a,0x2844c428f4b060ce7fe0a1428458887a74d510c172029861054de8f0015cb48d68a03119fd095010824118897214900535797102592d888883f41a14514902]),(2725512,[0x818284effda387750462466b114124236387d035a01cf26a2da1211aa891902494023c4c202a440a213ed1417129123017d3ac5041fc85832,0x909075bf8943f8187814252900f3579a058dd2e98a401427210a6c14505db5e101493cc89903fbea1a115079397902308d08829b022])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g774p : ∀ e ∈ g774, valid e = true := G g774
abbrev g780 : List Entry := [(2987656,[0x400c8134022888eedd008322e849125100ddc75e6111a1e8a14500a809212a48d1850454b8190800b4cf42209f7a3540465e65a8d855c42e6,0x2008e73a17a581624450a43494234dffca840359ba8545004d65b14401f2ba260c8407dee8001353a2b00677346d02522e02803b35e28251042485012114c0c5047e6006]),(3774088,[]),(2266760,[]),(2528904,[]),(2791048,[]),(3053192,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g780p : ∀ e ∈ g780, valid e = true := G g780
abbrev g786 : List Entry := [(3577480,[]),(3839624,[]),(2107016,[0x244a3a91a42597d2c60225ba80949006bb13d09602fbdb9a17c860e2241330237cea62e812926213692d741343ecc79584e80a,0x82027ce3e478c013d7e221106f494949d0d2dd620409e775a7a4f284ab282d9bea21111eabbd9f8c10c06a08e2ada84945a46002d97f4f87fa46128b9991b6]),(2369160,[0xa11202281ca3d01f12411448407133a0a49792444260a5b7f744844903f9b07810603cc32f545065a3ab084812118b4a216123062412,0x4009aced053404015272388b028255209142f1261308a01a027d76873a823bec211764d959132d2e4f2962062fd8a120632cd84a89a3c89551b6]),(2631304,[0x1605147ca1588a12868221142224866f3cb5825149209d001fff920625010680f60eca8084abe4ab0f0819b5ec31411857211941162e5ed22421403412,0x1751e58400675e41a114448a00537f506c30306092283198c0363bc1ac0fc86308099c344913e6004d6d86952624ab508614ee4481325d8c9403f602c8703f33f642]),(2893448,[0xc02603ca082841e84366a40036ae912282b5412a6b9628a0a2242feac8aa612e88a58ca9b444688931e674811f3b6a01252a30d0169242206b39c8d6,0x2102c70dc44900ab45f09610f90653461110218005c4ba30d10e8c6260900089004527ed06410945b9142890783ff62aa40626c009294904632])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g786p : ∀ e ∈ g786, valid e = true := G g786
abbrev g792 : List Entry := [(3679880,[]),(2139784,[0x2290a1011d6ee8a208642f4042ed5b408c108d843cc1810a5e22a84c2265a114511244704ea030a3221284a2254a7c614c94a,0x480260d389054f78c09e24812826180094dd46283280d128cc73cc425088800d28d8450629120a94c0089bd8029048a212498325e90fac2642]),(2401928,[0x120d05688fdd15a0811472201eff5ca1cbee844c4d416b1408069ee942c01143d40b188d562d0888992014483a3c8356e40c07d00ad08843161d06c6b642,0xa507aa41c930454218e910ca21e8fa13260f016df2190aa012c90f09212001974d18402947a045808450ac83339720110545cc2084491a43303644de9472]),(2664072,[0x1841bb09c4897450281b1c9800feffa44222d6208a4564c3421642fb0c90c4244250df8b57dd94463c3da44c10a6984e9d0b2dac305010d5e9d246a576,0x82129824c11216f7c0405a4fc5605059494f4a940a9a6224a0dd25d28153470009adcd5128e6ad184d22290c840cd050670fa2a]),(2926216,[0x12735e88a0400085da242012e87b985dfadad487e7dc8403e01e9f488913b36b88425d24ae602a072144504040893e41310c14088a41d588e8940ab5a5122,0x3083d233d20ed1260ca423a0c3be6e860c0107241369800b23d856304029fe50544988d5002d65a64106082c69af480ddbd4444e211255250a8925961112]),(3712648,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g792p : ∀ e ∈ g792, valid e = true := G g792
abbrev g798 : List Entry := [(2172552,[0x853901002402605ce8d514306ded22500857f21c444dbc845be5022490c80aac28824a1ccc78563eb0e12053db4093184b4f90a587d0c0c06fa12,0x8801f6fb524d064c802442c93003c72e6d187a89d5f9128c00343f94a160a3005b8f58582a80e525b9b91155d10d29600d22f528409b5748f7c813b3a2901bff2812]),(2434696,[0x5411402c00fd128040025d0e9950c01625a750131869a44304928504c2242264437d69122514757615e744a6e90a94d54f440a6c7b1610138a7a826,0x11090b3ae9047f768d10a0e921444139073fa84522f155c80aa328c1147d93a021f98d33f8c4b422ee6b502c362e995189662cca082048e9aec188c810c86]),(2696840,[0x12892c5b60ac2582a7210b90704f20ea038ab48c10480590a07151f087a901337e96021c74041064208ea305002000833ac6d02204e94403c36c264811a20f05d412,0x5275400497d42a44251043250902081179b80c07d0596494bde1820092281e07a8152275006ab7844228ec505e520cb6517500adad40a]),(2958984,[0x2406993c150035d57ea920066839920017db7abcc436d75ea01312824401a116a9400d69d110f00c0176f5ce7236a0d4c301cf5da32b6f1840ba9f2240b08359ea0584104d647430200195bd1a,0x50060f3ba9129ec4872953c04aba500c25a50a81278ba554004d6e43000c46761df492b24106d14128ac03128250a9ed2304a32255a827e]),(3745416,[]),(2205320,[0x142088e720a208c3287ed721120450b8222182a89ede8c01013df64a571a102129d9291840213a5002759fa08a800f95f1f201567b1988a0a,0x240b4eec24a0d900a0c735300a23fd0a37dcf041c310ff122eebc8c7de988e050444a1023ec2d8a2203db0b4e91129a18072368904080134fc61d220008bfe9f19efe82a92932])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g798p : ∀ e ∈ g798, valid e = true := G g798
abbrev g804 : List Entry := [(2467464,[0xefff62c209025e73a246284010da7487f5000a85a248844054042004c07a14920c04a8211095209220566188a190c144081025489221110a,0x404bdda1388fd97802099e425003cfefc2293fa255807aebba240b9093b208006521a448861d50a102aa92481337502e25550266fc426490828b6e80a022c765a]),(2729608,[0x8a1000d3ddc184bb0c19049442409a80671da0c1828e5a1474022a0d2a85ae3b0ce7c888f9c476291028e7b60b11307062f6495dc8c08d20d7feaa12,0x22051cc00461e031526431b688cf786d144290dd74684595b8007e1b0b1120019c78909173d90f2c093609201105a8554100629742d431c4082833e0ec78403be794807d9ec648808c1ed0a]),(2991752,[0x1182e26124090f691202282d42c889d0031860a000248ec06ba60accc74e93a06c46c9d48c383c108281064074a810281105ea7eea800523772446802,0x4c7d413932194102ade3c141122214a2141b223314a203ed3be2439d7108c449403ea6f982a61128640e275d153148080123b48911016ec47441ee7c02f57e5e]),(3778184,[]),(2270856,[]),(2533000,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g804p : ∀ e ∈ g804, valid e = true := G g804
abbrev g810 : List Entry := [(2795144,[]),(3057288,[]),(3581576,[]),(3843720,[]),(2111112,[0x2a1dac25b49a33b1de4816e2ae8a00f4234aa9410588f09101fbee95c400312efc7c624a45aac72675254300642ba628118420e34695170b0ce0c02a50a4235ff7bca,0x230942250918b03108663c9dae0101fa00441014b021eb1f62650d3b902485d69fa2dd022c0949961000d7c348f608ad791e9564090421214ee1006]),(2373256,[0x48e607f91f3218c8c0fe9dd0b680854fd0d15c5a22160480ce868d0850a5091883d8f63aa01d9beb0a1840ea321ac908f704a842110122c012d0c4de001a0366a,0x2630602e6ea0907eb984141833f5e76115094a7604b57ca54525d20469117101a57904910a124846908885f85ea8e0998257c48c7003eb6a5200209fd026])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g810p : ∀ e ∈ g810, valid e = true := G g810
abbrev g816 : List Entry := [(2635400,[0x201d09a8861e8742a844daf62510025672646e4c30694182084a8858c8300055c746c4401607b45104040045474688951cab69400143f600448cfae53ba4a41418213142c72,0x8848565a93846968635125f804affea21800cccf0851ed8a60c223ba0e5eca001cfb4838579858ca40049ad84ca112506cfbfa88325626f68989dcfea1d4ca]),(2897544,[0xd0828e14fe975da2365432840da0d96950766372049214468bd2f4914019408a0ac5ad12807217f11211a5cfc38141f59062de508918958a229fad282a831a3a0a004cdc8612,0x147bec5a442843103d3ea09c218000ac7f0e44408820886016140478af54843779e00338e1084a00159f508981aff982294a48a7c8306908500ca8614ee29071e4d42]),(3683976,[]),(2143880,[0x11200f233c4c25d8c1ac04a5f224c578862ac477e2813910a24576d8ed14161497a48002c0eca4800e5daf6509005c86f71108a02d0b4deb9401bfb5812,0x260348226bec3120c40092bea11222024a94505618a1abd05c88623005151c3a466402932f4884200bdefa048012d5e44440e2511231f30bac102dbcd0a]),(2406024,[0xa6a1c6ca0aa260f54adef424a43b420e79144481ef9d11096e01341d0a119ea6dee59036a2011a3bdc62c5bf1b11c8668280a888cfb40c951244ae,0x398b803f6630434074a221016e180118762049e58df1240221ba8539a6823486c3a4582000288644815420be72288527f4ad7130183a4861c77511721013eda40491102]),(2668168,[0x2208037e9010374e952308928a34fe8fab3c9221161423120fd000bf3eb0c445d9280d010fa544751c081fea2224464294c86,0x201ffbf888083fd39c493ac035ff20a08d20047d6a0928250c3040bf2b910901e0f46908614a0b34d02a21b06b540488c15e247b91801e63082a494655017212a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g816p : ∀ e ∈ g816, valid e = true := G g816
abbrev g822 : List Entry := [(2930312,[0x502585d46b482814407e961722023a70005dbe042f15ee84009f7a80179f80434e8488a9230363ab2054ec21202ce3e524cd82000605d8a90031c7c1597e,0xebdc8993081c49186214b59041b7cc63409e1fa91144ca284a94182112146483cdfa2621801655e934060039401152d905004b1a50a5c9434f80573d32]),(3716744,[]),(2176648,[0x612276eb5ca820a12682446088d91092512554311a480a1d68547b9f920a61312309286c9430204ffaee880afa788c49d9c03e1e,0x108b86989472480236ba8189408662a084a0082d52ec26100dc9dd42302b66ef5a98482113a623e3fe8b141f5b90e04022c26a150369f6a0c63691400d61f2811602812]),(2438792,[0x2c02a95e85532d2a013d9d144520452524200224f489480842807ca8a2e201403e84881030b44c3761222688428e7c3bbe8950b09ab27d2,0x410059fd11250006f2fa90c1524d7f03b405929928648bc22d34b04c39249d44996b0ca834f2ec389402feafa6548042140a]),(2700936,[0x1103621f42228bc769d40a2224804b1fa14aac1b4d1d898c928a152481473a224b8880080cfd480403f91b222f7940f758ec4841bf3662911098ea,0x2a694488a774d02908c8084402ed4e4029092823c57eca100cf7a149200010836022052d1d96f2aa024087a16001237a54863a304ebd7828a82895204220f698d1be]),(2963080,[0x28108e2203b45d432404d6d4194a850ca2034d3e84a5009414140104ffe883d200581e9084bde40d21b41c50ab30d902fa02c93312886cc5b503029c82152,0x2051ef4a1c8d90a0d1010a7a193e90f22d2a10c32d12a13056ee4329f24a4820499ca2c2280800d7ff42d206140a0d061246448bb35e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g822p : ∀ e ∈ g822, valid e = true := G g822
abbrev g828 : List Entry := [(3749512,[]),(2209416,[0x1006c2f2802823d0248b5d9812ea3f084232a1102222c18a0c42258406365d88a9439192020f787944508100408d844c81112,0x1a112224985021732301d813984722e08468406d0ac21e4a88d108902108ab5250488e2474692aa5201c880869180e]),(2471560,[0x122870c21a4bcd124852b2baba6114787eba4c10962040901430d8cc829338300a45204c896103c801114141231ecc01797585c520c2800822b50290201cc3b4872,0xa642908ae8845830c01105e8125181203985681f2200ba5eb098e8474052800605d402444a20260251dde530949310c32920e0977a011500374ff54e]),(2733704,[0x159ba321406d1d86c080b19e5043921e88cc4a018fcbe9da45824d28eb401c64ec53421f6eda6542282792204115848c91a1190c14c0545eb292c7b0c29c10102e6,0x104493d12913a8c9668820a4c25006779c9509fd7ae89181071f50a135364a48252813010f2eb1ec4accc30c484a0126813092f408205b7e2088b339ee621e]),(2995848,[0x300808af379085cc2af691300833d9902163680288a7a8af2cec1040b7ce5ae328b2246a90155c3e851d1d750e1080852eaca190203212f9821f6bd8c908aeab3665ad6,0x211450a089122100c71ff444ae9604750798a006396101618551205918742982cc044e72145b224539c82545461473205411a4050d4e3c8e42825c1773aa22]),(3782280,[])]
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
theorem exactCase : OMA.R_oeis_a376118_R1_H1_R1.H3 := by
  intro p hp hl h
  have impossible := cover p hp hl (by simpa [mode] using h)
  simpa [answers] using impossible
end CryptPrime.Packet

theorem OMA.solution : OMA.R_oeis_a376118_R1_H1_R1.H3 := CryptPrime.Packet.exactCase
