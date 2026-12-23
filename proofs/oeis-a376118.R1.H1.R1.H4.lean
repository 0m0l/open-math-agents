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
def mode : Nat → Bool := fun k : Nat => 5 ≤ k
def answers : List Nat := []
def valid := selectGroup trial answers mode 7 2 8
theorem G (xs : List Entry) (h : xs.all valid = true := by
  simp only [List.all_cons,List.all_nil,valid,selectGroup,checkGroup,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, valid e = true := List.all_eq_true.mp h
abbrev g0 : List Entry := [(2097152,[]),(3670016,[]),(2260992,[]),(3571712,[]),(3833856,[0x24836a6875a0d92217a]),(2113536,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g0p : ∀ e ∈ g0, valid e = true := G g0
abbrev g6 : List Entry := [(3162112,[]),(3686400,[0x50fd290440064d16cb6]),(2244608,[]),(3293184,[]),(3817472,[0x4a280b7ca9d09940c04ea7ad41a]),(2277376,[0x2498630491ff1c0dc5a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g6p : ∀ e ∈ g6, valid e = true := G g6
abbrev g12 : List Entry := [(3325952,[0x456402e53d4be]),(3588096,[0x88c00c216c65309de]),(3850240,[0x805da7d13a005d8f1401284028f7d83641c5a531a30424abbc6d2248c048028d0dd40a4940076b308289488488d22b46003fa6c07081c0cf624a001199e8295435a0886142a,0x23408200610b52a43059d1ef50ab4283b89bb683a]),(2098688,[]),(2885120,[]),(3671552,[0x40747d863002e2da806])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g12p : ∀ e ∈ g12, valid e = true := G g12
abbrev g18 : List Entry := [(2196992,[]),(2983424,[]),(3769856,[0xc48a11a861c02]),(2262528,[0x121558ed1324a632]),(3048960,[0x48a1090208f7a32]),(3573248,[0x1845004076e3a12])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g18p : ∀ e ∈ g18, valid e = true := G g18
abbrev g24 : List Entry := [(3835392,[0x2942344a50cbd0122f7c21e435a6b5a8490a62b405216f942d84060cf6a1c50c642ab082286546c851ea4796d7a0a10e05a608a1b1412f74068851409677f907484002e35741100844f476,0x2012906cb5a15ca914ad0672]),(2110976,[]),(2897408,[]),(3683840,[0x2155b1ca0c89446]),(2209280,[]),(2995712,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g24p : ∀ e ∈ g24, valid e = true := G g24
abbrev g30 : List Entry := [(3782144,[0x284a0802c606f7d9d4a]),(2274816,[0xc0179cea151401aa3f4080a]),(3061248,[0x254448100515dd4a]),(3585536,[0x4a2001347a694000eeda66]),(3847680,[0x582b193b0c990914100279efa731301065413be34a511000ecb7060e5494a51a920ad203b37d43252dbc000959a8010422b0691284490024c06a0023cf50efa1ce3900578f3a0a,0xc1044031c77d8a114482544d7b896a1528200244da876]),(2115072,[0x3267522027cfba2a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g30p : ∀ e ∈ g30, valid e = true := G g30
abbrev g36 : List Entry := [(2901504,[0x5438312918b80f6c16]),(3163648,[0x110c281828449001de8d12]),(3687936,[0x4e76a948480234360a1147407bfe94912583844490d1a441148463140f459852c902080839e26984b5d84871ab21962028f6cc6143f800bbe3a21000e51d22,0x10555c8a42922245a460a11c86105d5e442]),(2213376,[0x2421bb9750a902]),(2999808,[0xc0b3fd1000b1672193223d0da836]),(3261952,[0x291804613de082a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g36p : ∀ e ∈ g36, valid e = true := G g36
abbrev g42 : List Entry := [(3786240,[0xc10088aea01630d005c2ad6242386424402b16eb9a2eabb000915e41230a0a40269d691a0bf0e4234c80008e0ee3dd2049f2745410481834040810003f77900ca09003da5f4251828309a6020eb063a,0x4011b7620a80729ee940645053603c876e033b2699e]),(2246144,[0x8901e55ee96a0ad1b2862]),(3032576,[0x151200ac0a]),(3294720,[0x5186cb7de4510609543e61a]),(3819008,[0x22868418140d5141083000decd3a53894100a158d5a9284802e1a8117734898946924a43000b75d0a501607e9044042d2984ec9187ddc20218c600c1ffa96,0x84006ac72363fbe8c44800d55d345abd281a2637d44a]),(2278912,[0x2408b0da042120fb7001fa9e10c713d742140a8082169c6100610807c297a8b4810002369d0a5094250640fa8d2a50a0844a4b08850504941004a1820a001296ba224800138fa6a40007fed44a,0x14210526c329f4c8e508621011dfa802648e47691e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g42p : ∀ e ∈ g42, valid e = true := G g42
abbrev g48 : List Entry := [(3065344,[0x15454149f9100029fea11241085de6a0fa0c647efe6f40b13f6600e9e610724a0514020444392ac02849d2b1851ca140388913b0200e09d9a94120128a1c28ac9a38a2e832,0x1822000794e80e90003ae6d004a0e053a5133f69416]),(3327488,[0x870288085a30a9d6404d048014ead9ea1915a281620030e3a7180ff21d96c01c09d044114bfa33280380bb0105542384494082185c4858350af000a94e4224610015cb9105000718b51292422705c8624400852,0x1500c35a7200928744382800800537fa0a]),(3589632,[0x98a0aa03f541144448456b3a243261524d32f47481fc4f40440070bc0014c7510900e6ee882060857e4474062050632182041625a6209c86762082288911008dbca0c17bb2112210c5882800e51dc5a,0x4c84449528d7a1588a0010c9c858827236ea0a]),(3851776,[0xa95222a0b21bb722500c448018a569911412a1a2140a4876e89a817384202ae81c2014df90244a1413c40f13ea1205426f0e000428da14c9a2e48014450194cc67e66c863a,0x520f972d394a2d104310e628a08c00516034e8813a86c45014f7602884a2bca0a588c48c486538248271e6190f22829c8901424ea08c09b1d800bc47211300eb1a328514006c8fa806,0x2146800608e9012d7a9008800434d4008283240c3bd79484c5270012d1842926294295a500482c8224684b3728465432400938d2b12c0cbbdba8118125c508484140961821422,0x489428b7908300d222e431d121bc96d11881dcfd210890981f0011c1d8088064efd1a4885f319430888cb513940a49ac84a580011aba244b0ea28159949b3908efa4c819521c6e50e9341504502bb5cd22,0x2815a7d00881709a8454994e3800839e9c20c89fa8a8c2c193a180802c9a6a5200e9bb51828250b0e6501a3590ac2074de000540ca0ae]),(2097280,[]),(2621568,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g48p : ∀ e ∈ g48, valid e = true := G g48
abbrev g54 : List Entry := [(3670144,[0x9310c1fffd26]),(2162816,[]),(2687104,[]),(3735680,[0x2ad5b2d6cc5aa0019e388a1a]),(2261120,[0x1213c98fa9400465f612]),(2785408,[0xaa08178da16])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g54p : ∀ e ∈ g54, valid e = true := G g54
abbrev g60 : List Entry := [(3571840,[0x4000cf1ec84923e82]),(3833984,[0x2044897552005b2e0c500ab76c63414844188ce112a28407a6d4140128339293240ea9d7b983e5dec308424155844088f3e98c98450ea,0x118001473e0abda50003fef3498fff306211583463a]),(2105472,[]),(2629760,[]),(3678336,[0x2461444044cd3eae]),(2171008,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g60p : ∀ e ∈ g60, valid e = true := G g60
abbrev g66 : List Entry := [(2695296,[]),(3743872,[0x829a178042296]),(2269312,[0x214289c25066a]),(2793600,[0x3060c03c4df6750f2]),(3580032,[0x4800c9dec4c2]),(3842176,[0x162ae4a7b280a81c5306131d321b585fc3125002990399541c56d760aa4c67dd90908006990e6d2110998bee9224b717cbed1992e820c6a4569c1095a7f4149160828a934202043c8a2,0x510c6e5b3420c36d612004531b242100019ef92])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g66p : ∀ e ∈ g66, valid e = true := G g66
abbrev g72 : List Entry := [(2113664,[0x54374134e4976]),(2637952,[0x1144a0840165b88e2]),(3162240,[0x152cf0337122ad415a782]),(3686528,[0x226ede00ed0b4ec888051299f1cc4820349cbd82a18a5b8c2002dc77462220005e97bbc40475d80022b7b0eefd243367a681181091530280006b4e0252501855aa158e6a0001145cd3105cd876314101f267ede,0x841811001f0df18a431f3b20902aa78706]),(2179200,[0x30902302bfc111a]),(2703488,[0x4107999089a0849c8ca])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g72p : ∀ e ∈ g72, valid e = true := G g72
abbrev g78 : List Entry := [(3227776,[0x1901870800339faa]),(3752064,[0x8b08a17501e8f8002ad6b09400f58dd108218e24590482fa5a00cd2b4eb8423450319503fbf04a121533800937e958200c3eff3454789f5d4628642,0x1d89d804d466f0040899e254c711a08f6ad97fa]),(2244736,[0x20007f7b21a40093df16]),(2769024,[0x3100c24d4241120e]),(3293312,[0x41161bba0755ce622]),(3817600,[0x18021c7f5086000295fb46110801b6bc9644b4bc51222ea80044dd422105819fc096854464422624ddc101826a46208037d0b2849bba27f11003976000a97b091d88e8da080c12,0x894209c5e9f4601d54d891008abfe8e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g78p : ∀ e ∈ g78, valid e = true := G g78
abbrev g84 : List Entry := [(2277504,[0x124c98ba47254444001b47c1204207d1948f2f5ff05b678a264813236629211918409782eca92055677300114594003fbe828001ddb82210a0a1214246,0x1218c110318e3528401247b10c4d38008cd7a6]),(2801792,[0xc20031bf89100229fa24c42edfb3cdd4225daf0007eccc42a24088b4c03d32f2c8d91f84941046dc37e920da201aa47130efac2514aa2623d8210907339f76872de609490041eba14005e7ec71100492d3a,0xc2651863c3108fbe00e46f8a892210200dcda46]),(3326080,[0x2186d402580bc125289c3a1119edd0fb24b22004c54f1222144801083db40842a429048007ab6b150439f30fb180d276b594a142082292,0x2a92274914747ec3a]),(3588224,[0x1844924d0ea828c071401a84d04140531e628040a08020a300055ad9a9112f944548255c4b810bf98f25171265283055a722d8870005e7d5223a344ca008e1f8a,0x11128c526518820e292c2]),(3850368,[0x200031b35ea17780172dd7a88c9e6256518ed17da510885d419167120520670bf90c948482130f1260955881546e00230765a4300123838a285748a1dffba,0xc08c9e601d5d4a0b053ca80adbe7245013cde62e10089b3d250b99d2c2001fa3302c4a1da61a6c49ba1922362a8af9ff531c70b98c202520fa2505b5e74a249a,0x4a9126309032d695557abec88900a935f302a800b97fe23067b2ea884196c7e9a7298c552592f81000f707941054a0cf9b8a24cc413ab782,0x9602108824a4b941248000a93cc300d2034084401965f8404f4b76620369f001ed761843106b3baea88d0a921779830503a861a841c99ef318c80bc3b2c9186122,0x442d204ee403a3ec365171093a838b440856b000a6ad5941862b2011159822a36886248b20281600e]),(2098304,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g84p : ∀ e ∈ g84, valid e = true := G g84
abbrev g90 : List Entry := [(2622592,[]),(3671168,[0x4a255e16e08460e89ec00385b82]),(2163840,[]),(2688128,[]),(3736704,[0x220feca30a4d0f282a]),(2262144,[0x40670797a808d3b8a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g90p : ∀ e ∈ g90, valid e = true := G g90
abbrev g96 : List Entry := [(2786432,[0x100214b306884a861a]),(3572864,[0x4066738009daff6820c22]),(3835008,[0xa195b397ac58463922001421a68221115f6989ce0542814c43c45c88a62a208b100585be118df808e2d20a145308001ef7af280facc125042036208f1185810c86,0x3405045115354b03fc9c720e2]),(2106496,[]),(2630784,[]),(3679360,[0x29a502b8a06d5736])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g96p : ∀ e ∈ g96, valid e = true := G g96
abbrev g102 : List Entry := [(2172032,[]),(2696320,[]),(3744896,[0x48210cb0c2fe00b7bc8a2]),(2270336,[0x94c9241812]),(2794624,[0x221098819bfd0a]),(3581056,[0x48005a2fa308092c3800201766])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g102p : ∀ e ∈ g102, valid e = true := G g102
abbrev g108 : List Entry := [(3843200,[0x1000639723126d4969aacfe85f65a8410be3ae49013e2fc3396106d8424d2514013cd3f42543c0be9040a597f7496541414000276699284b0989a04c60b9a,0xa604f573ff642492a810221e2888a]),(2114688,[0x302a3a0ac0a]),(2638976,[0x12208b0a180439cb9a]),(3163264,[0x102f86c30b0375512fb75e422]),(3687552,[0x823622800fb6f4481d379142c6afeab11d7984740033a1b8764508a1ed7ea648e8280446fcc8b82c01474f248602a1de21020f97000696d8ec4442785e8605e4294a52f6e100070edc72,0x103ec7d24f4811e2ff94292820053ab4ae]),(2180224,[0x121753517b10996])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g108p : ∀ e ∈ g108, valid e = true := G g108
abbrev g114 : List Entry := [(2704512,[0x28490c0804fd86a19e]),(3228800,[0x61049673b0b0ae8d2]),(3753088,[0x2403c4f98c08d016c97d848a7d5c49f8503d1fe00351daf430b06b947a288631afd2304a33f2720e4be0028c6b11858340299d40935d624a0a111b73700496ae0302a08d22382800278ec90c1292,0x142a36dfaf4752a309602adcea0b2015e07382]),(2245760,[0x86e2c00e9fecaa3530057a1d5a]),(2770048,[0x1020a47525019738001ba7a2]),(3294336,[0x49067bcba647c7ce9a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g114p : ∀ e ∈ g114, valid e = true := G g114
abbrev g120 : List Entry := [(3818624,[0x25498c0c289a545d208011d3a2394903d724f054cc8015f9f384da5e05a74900863f5e92a1084f04311226da125d11d04046c95d02807f80026cfa0240d36b308a4014dfd0a,0x839a372018492ea3aa889123f0004a7e69257c8226e]),(2278528,[0x4b049304a960fa441354db10881da0dae47c1b803903a142400dd3f7d0801b8cecb14140c5a54489009275b190816c670824b120964208600d1689c9a40010d7d8e930059bf0611eba102,0x26467c00b71f6081b59a7d10fda0420aea]),(2802816,[0x4618e218349228cc78895c90882205f4b4054806e12f83239c9c9022869ae5301248e86df9500a1db91512353000562fa812f2,0x3044a787f7d77280090034630016cafa2]),(3327104,[0x961015e3000fefa3a489a091a445424589a000e6bd100f677a8920a4351662d784246158431c644ec4d51a028249b460063b730ca88851b8afb2,0x107a1e4c884817158b9a04112286834a7fba]),(3589248,[0x143828204d61fcdee20003827762a05c4516081341412061067acf4d44621070c780086cfc450205aa7485208b2581849983b80d0f80022b7148c5261410a09a,0x446f1ec4d4514044538013b3f8820384ea3a2]),(3851392,[0x400dacd925218049100e970fa00c40110a704aa7144677b67b2a22888a563b3f5480344b7069146211118b89be8a61a81122364aadbab21000029ef36,0x2601135f485615f460010a3cb40167ffb448003b8b6632448b63b092c36d17ef6008bb3a0b54305250920884fa20915c00fd1a0741760e8a39615ea3de48a02ee03cd6a56d69d410763d2,0x400a82dc52d103e186f2483c32f4308a28210081a6604a2005e97db1802f11706630c802f61f8a8221ddd3d0605941061090763802093f164257e448845194080c49103100df632,0x15402e759f991110ca739f6790b2fbc002163c086ddce28663cc28108615d5b2982689002da9d12180209fd0a51861594200a3b74290a49a85518508b25bdc6,0x28a2a10c3e9b14015f7c844a8eaa861653b8a3050046b77f4b8ea2b221010f2e8ca])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g120p : ∀ e ∈ g120, valid e = true := G g120
abbrev g126 : List Entry := [(2098816,[0x1128c205630efa]),(2623104,[0x816d998687bfe9a]),(2885248,[0x222448f13257aa]),(3671680,[0x40195bd1130023be1049d20557380c2405e5e0f8cd00287a7a872c957b2eb9860920d92624c90066b754a01b93a31a8ec0388b91c214133002cccf4a60c0ab124db4fe9086390fd734c2,0x4888c62a2a8596ea0400209b7e8496a]),(2164352,[0x8aae223373b60a]),(2688640,[0x4502eccaf125eddc0096f7c6])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g126p : ∀ e ∈ g126, valid e = true := G g126
abbrev g132 : List Entry := [(2950784,[0xaf267b7f6]),(3737216,[0x9a398001f49a8041825312ba344404da6000a39cc40509eeb114001ad679308c0654fa7964a2a84059ff088e2c8200024bf8a440007d0e6d1406d91e63d2665a6d88a243e3a6e8190731fe88c243047ea,0x30289ad2041347c00369f708e4b0200b79c7d2ee]),(2197120,[0x1843720df1184aa]),(2721408,[0x12246c53d00e1a1f95a]),(2983552,[0x1204146184b831e402]),(3769984,[0xa8aa940010d3ab1c0200346b4a28a92426120ff724cd51140d979cb0c061f69128403d4f50c30801e2fa8942112a45080167f9a1001bd9f9411a2da940b2730894112,0x11100271793a92bb482d5a808008486ece])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g132p : ∀ e ∈ g132, valid e = true := G g132
abbrev g138 : List Entry := [(2262656,[0x541ca4a7b0c90081c1973ca85c4e8238a128fa00b4efcc2240009efa1540115b404454e4951f008147548e1d0812ac8c40761d43b202ddbdbd100013dfe140ebde4a50670e6001067ea,0x5009b3f0495d30ca13258e8820c62fda]),(2786944,[0x148c451182a9086ba354d08c5a3ebd803f46102689604982673d286624065d90414910428493300db3cc001e879890150773aa8892b4a00eedf8da0821cf07fa298209c33a08da,0x20891602165fc308a8a2426800d68cd0a]),(3049088,[0x460023f9d1d031df549604a0010ed7304a9045491fc61638725d42ca48948d06b518fd1860803445b44541104404bd3f80c1005ae3bb240a58ee63508000c8acc4a,0x28fea5da060113865d11520031dba12a2]),(3573376,[0x28200035e756203200fa6a171bb0a0c568c286200e1de18401e01b04610461152580076ce9081a7fcc3250004217b23c1eaa22014fff110802498fd90910c208a8a,0x200468662ca42cc4040c7d010beec4a]),(3835520,[0x101849c924dfc0041ef98f42617414182608fb12ca21c1758009ace62d08064ee80ea9083280191ab6238166dcdeb80ffae00adacc7b430014f19d84e040008efecc100b7b7e8858145c295e41166,0x883c00bbd0a3a88d634f920b0497f0a6c44a021c00e1b5a652ab200ab5d5481001a65ec3621044d5f708ee3b61122505f36003067e44a01d04da54a4a924601221ed844dd00028ebca,0xd01599e03256c0002d97f5205e2eec44809470d90c48c784a3e892202c06d19850a0a80c32f25001b4af6444059694001fb5e8400364ba226020e720c0350215a,0xe27d10066a73ba6f5f32d1125a61fb91829fad9c901931e455edd5189420210400c0d4fc9a0a1181282b145e091125213945ee012224c44002883e2e2400bc3f84aa,0x10831349ba07531122c0658fba102b66c744672c11879410901841085d53e3b19432d780e5b6ba2a3b03ab622]),(2107008,[0x7a3e44300942024c33cc72])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g138p : ∀ e ∈ g138, valid e = true := G g138
abbrev g144 : List Entry := [(2631296,[0x1449c4a719e9888c12]),(2893440,[0xa141251e7fa4520f0ddd7a]),(3679872,[0x621215f861080087b9d5a2808002b44e8840965f6644d015fa2f62a42048b9c5079200635f862020706886002d77429b4858282616b542255089aa3fabf98027205686c8d41a,0x206c0ba12427b6e0c889040065ec7c5a9a]),(2172544,[0x3a0a6526396881c6]),(2696832,[0x30e008f9d09042142]),(2958976,[0x8b222abc3b000baed84e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g144p : ∀ e ∈ g144, valid e = true := G g144
abbrev g150 : List Entry := [(3745408,[0x22a4201db3b0c254116289bc1f689a600065de8cac9320292b6e22801247db1c01e953a3406e4e92544aa250c06d0cee2d566220f3d73f453110c36,0x2119088280862b126986006d1468c36]),(2205312,[0x1180255f611424ea]),(2729600,[0x18900d3e8d72ab2]),(2991744,[0xc0a0e9c0065d3611405c779126]),(3778176,[0x24b96060840de2f38a8136d800a97cdd21403aebd01160224f9534ac2d00a48bca1014c6fd01828e759ca9a100171be692000776e094d0688d261bec3d816035256a126,0x4003d97d42240894fc833ca02d0b74ea]),(2270848,[0x2544801e95d470bf5c8a13dfeca06e2500a956c3139a03fd24431160493868bc91410279bd252218262401593d5080227f46282845210c34908905a3d8a2,0x4b07c457e40158c3b22089c1aa8a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g150p : ∀ e ∈ g150, valid e = true := G g150
abbrev g156 : List Entry := [(2795136,[0x1200cb17d0414e5ba209182084210c6304181e3b4fd986289a450c8c400e73ded890263837475d0598e7e7004087550960004d5f64305116a24203653d508b0f907a5eed2,0x18509ab77355236a8001a0392882]),(3057280,[0x4186790009a4fcd884393a44c22f4004a3f47ca10857f95093dcd109411280cc2a41ccde8259404b8d09140004d6eedd048a0d658d3b120020567144304a4aa,0x892151807a3e62a8830834f54b806a4e90032453d2]),(3581568,[0x288c1285243f0d898a049f6c26d48861801181b04405581704a6a21d39e0040bdcd51d0a47a020491333089d542234978591e984940415d80214baa,0x10a897592400539fa3628454006adf92]),(3843712,[0xc004640eaea4b22a12ca97a75008c47c59204a087384d924860efbb1931d0201242b800aec1f36a220400f67d1509c4da51f40b6d6c57484c34a01be57932251129a,0xb7fba0006aad961cb39c0a80131f7c8945534ba565718a2b0b344189206c8f5430292f7ba410228fda40fe4203ecebe4a1f9ee004eefaa2868f20094dfd24a07a439f6f280928bea,0x555c0a3de0c8dc054be4a80233782a2b060224a2eb0c42142c002ddbc3212827eacec286479b681842746133e7f008690e0f91831c8c2248c19475a2800118df80890b2,0x28400989ec610c3b7af8006346c749a0e82450004f0ec14aba4ce4600243b50c6505f9ffb21d83260791b200250ee0514891180003e569410211c497527a4c4846cc7b4586b00792e8622100cede60a,0x2511d7c2bb09500363eff4500b157238944fcc38a200526ddd2004707a2261b922812509246c61a5285001d37a1a]),(2111104,[0x62b24482]),(2635392,[0x484195047d88304da])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g156p : ∀ e ∈ g156, valid e = true := G g156
abbrev g162 : List Entry := [(2897536,[0xb00141ff05202095d5ffd2]),(3683968,[0x2306145023fc598345098faa1b6ab60a10036c9e4300200769060400302e41843004f85d085b403e5750888f066d4a111205debb112408018367c2aa8bf9ebcc56e652,0x20c6ddc280785078a04094d2261a]),(2176640,[0x5b4e984a0bad0d7b2]),(2700928,[0x8481bd97c1c08ba]),(2963072,[0x41a2d800f31f52404912a]),(3749504,[0x44b68e4f600456e294005243e457df61348c260ba2000acfa59200ce580032e7e52494694633d248c2ce41338066576114649a3ba1025f8e4409498e8e9440a17a,0x62b0aa2b25400099be0a812ad3f06])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g162p : ∀ e ∈ g162, valid e = true := G g162
abbrev g168 : List Entry := [(2209408,[0x143c8630009c9fa5022ac2]),(2733696,[0x80f07c001229b1d90002fc3ba]),(2995840,[0x852942a2aa]),(3782272,[0x144483008286b93414c40a64bd41628481fa0890b333321e7984904b9bfa41be0fd4449240376d38a44c1464911592b73bb428e222d0b6a33a2,0x1545be35ec2106b949b3b8b4000915d02]),(2274944,[0x428f6630832173cd08920aa849f7c00a5974488020a77cc1410444aa900a293cb2c36d854b1fb61222ecc1200e4b6f89250abed0c33304641c68005e7f06,0x395e1050037757cca41c53cfa243bcbd011045638382]),(2799232,[0x220634ffcc401ae7fca4979c014ebe89040dea4fd134822df0014cff961b4550770d87c85092800524746f5405dffce80920070eca0c1422558c7243bcbd8e4620f8404505dc5a,0x202b7744358fdd1100200f3c1444816])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g168p : ∀ e ∈ g168, valid e = true := G g168
abbrev g174 : List Entry := [(3061376,[0x4885000126bf44117de0032cba1631410903483f74528716005705e15042053750d82a0712eb420ecceaac2005c57f28204a8f395088da22000208fb24bb109b2842002c0f66,0xa004716601924faa04820fa]),(3585664,[0x408a166158422003ae7691240e2c567a10a0c55f080b09e6a94322066c75075e720db9f48fd04601670fb2eba4905282055142840cc445a4184e2,0x10154bec32920d0ba9754636c88008c4be2]),(3847808,[0xc4600d4bbc439836220165f3da30ebc40d70f46c0824243f589fd225dff0480044f9d59140ffd7a089490045857e151942080028eddc4199f6976b0600a49d5152cb601f6f46,0x4a67a507f15009991714a0362390c8442e5ee8910055a11b3c90067b0e0f91007ccb8228874329a8630d6cd265352180a04cd432841848d28f2420099bfe9040611a849a,0x424065e6816825147d3e90ea680a6a43d1001b1b4cc903af2d182e44909a887dbb399821c5315f308a9062ed41244d604f674c3a07647002c67504a8940de59b7f1e82e6916,0x2180c414128a293340016d0f624cf92f0ca001a69e22223019a4c798b44800028d7e151227693a91060de4226985491280375732604ba2292d0f499a837e,0xd13d037f6c5931038e5e8fa3000110bc18c202d72ea28210899e889a14228945ff42bdda942]),(2115200,[0x306a301084996aa481dbde9a8492a1140805127741422e18031d7aa20215f208a112575631e28980dccde888c0199d5b0d9424188839c01c97506944432c2424435d122,0x20174268823cc60039f7434d0290cc018c1d465045503a4fcfa32]),(2639488,[0x450c2c7fe904844e1d48001ceb83846062a8bc1691241103b4be8c54498a0030c72060d200093d725210fbab7e6a2129869214c908a143a,0x900efc0e9092c90597ed94901d25e9a]),(2901632,[0x898aa4c260e56eb068a411dbce2928c0b3bb8904d2802024f3083086312a9a087fe11ac422200021639042069ae74d480456c78582e1fc89c41b43b4a1095e6,0x8850e8421440b192d440406a6760a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g174p : ∀ e ∈ g174, valid e = true := G g174
abbrev g180 : List Entry := [(3163776,[0x500261bb245c37f00068fee90182dd400c54f4600335361a32beed088a04000fadd121094798a5c8c08078ea0d4108891b25232e92125294c2481061354284d22c0d9002f5d3662,0x800b3fea30a0802e3757ca040316f890082da]),(3688064,[0x6413edee8c202106a991952e410bc88b8c03c1c3ae7246308a839ea83542ed03c9a18f44800ebcfc24c1406d86c8840809d1fb546d0b2ad0c00014afa0949a28592806193d0c924a7a,0x5029fdf4994404c764e8e9a8c53103b1baf384968d6c0ac8dbb6413ef8227bea1820012efc311231d1155548800189b9851101139ea86191071e4e88c72,0x130a88b1ab0031cf062005b7e4a636e51320a3ce7004082fa94a329b4e60d72ba26cad284bc4e0010b1a8070cc7a28a4950d8c48624005c8e911850aa9a,0xc43fe03d0941a462b5540689f8a24cc4422618842c82b8a4850090e696ecf207fdc8a00890b88916cafaa0bddd059360b026002a8392,0x2869a50902cf54ca40008f9a40e8dea3203ff7908b6f2b3189708a592bfa8d2]),(2180736,[0x2056ef50843169208c9290a43f23208026b25d9eb0043d0ec43c4a0d514eed0450a21831457ca40006aad4a78534aaa8054460022dfb23fbe849892a88f2,0x124d2960833033796000f6bac2aa2a]),(2705024,[0xc444521ec2c018e1d4a48221983d0003fffa249c23801719e254bd2d5754422214046811b560d8ca0c659a724ce71b5c894a02eb7ad0840099bc0011b760a98001dc0cc52a443405f576094a2407d30d3e2,0x8a07da4f491ee4c88384542cf326f0f30300009cfd3a]),(2967168,[0x8400bb53f4901391aa49005f633aa930148e3e4a84a0c01125cf4351438fa26041f759c5203c0fa9118888251101db3d992ba282638b601285d1111f2ca,0x4002bf3ed2100ef9e5227b27b26601ce738e4e]),(3229312,[0xc48964ba1221804a18fa1002c927643066a24845512bde54002441aa514427a48e912a34540bbc43b192a234ca92da8ee5b4d045194c10894482500ec727b2,0xa0a157927a118aac406edff84448a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g180p : ∀ e ∈ g180, valid e = true := G g180
abbrev g186 : List Entry := [(3753600,[0xa08fce5064a080008d3f4fc953478a4805e49a444a0c6a3df25850c651163fc75be52f2809b26004ecd9a110025c6984c403187402806b564813445203b28a6cf64311027b3b9aa46084220271f01619fba,0x402054e89417a7e000b99dd0843af1a3f142410a37e6d420424f7445441900028f6c4530a1165206775f658a226fa69828918301fe8cae6ca2419a317522180041fd2a14000f0dac6,0xc11452879142a98b888614108aaa20dc072710a510c000aadfa3c8014f21c9285127a857f2900c32e915089266c6f589307514f23262494dd72,0x90201db824a1552200dd87e5a92251f2810c473ec0489cef320a20a2280807d3c044097c015e6ea9911a14fa505257f4d885f60089fa41d12224889860080cf2116208dae916,0x141806789ba120017a5c5c228c4892997b9120724a1a7100d013b3882300ecc27d761a35090489b98712146]),(2213504,[0x408e0dd8480c958f24b003d2a7810a5a51420c1a0b41bd0e022ed800cebe11144d430108b0a825762918019e9d334800f8ddc2924228c9140ea3d91242a2921e443000c05fa12,0x24028c0742200815c9260002d9f618c064ec84a0a]),(2737792,[0x18a8f23625d254043a8a35651220d1e90ba11405b0b689d14605921364a83cd1e5699e3160041986b9482cc0a41517da42096ef40c6005af7a1000a37e082010bba18d21b696001503ea,0xa2621de5f00219cfaca04c73d51800c2b7d2]),(2999936,[0x504446c80d4ce418762c140811507322054eb0c549a5088e66ea090c128ca4080491d14424a1720bdbbf18c2000a3ae65454c02a455e54a3e03b0f21744c00b3cbf612080a97f66,0x4228520a0964444e9020f7e8a2]),(3262080,[0x282039daf25809b3e9aa11c175c104e9bcc54924688495ec13845451debc83048420a4c707e620802885d41a1100366da871802eb2ea886282c518bf882819c88a282b10c7ab21e86c01b08d62,0x52541480539e4221733f1e]),(3786368,[0x298ba40078f735521e24d770414081ace71550a10344e3d862e925cc855d5a420008dcb508c097bf00248f42a8860038f89d9257b6f548a0a133928c790042a3eca79427dd831121d4b38a,0xaa13022c8218814120017b5da548efcc5021431ffd0b41051862fbd154c0494e430450440a4100095fc453c8800786faa375a752122a01172df490d16e9681bd3691260b98612,0x2a0713aba314037f6966a18a64102ff6a54d27904446328c60e3570002e6685ca00926fa344280c6b501794e8934c802002365e761926b2977ee44844599009efc1181000217f16,0x2316194d8a0105d208422080cfae001d87ca4a102585d7d1400acde000b75e08434e4aa88c7a0810880043a9c98c2d894fa48134d47506d023a366922296beb79a,0x85f2698492228500aa17e716830148478403570f48e0004d67890c6b9800573e44974943ce])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g186p : ∀ e ∈ g186, valid e = true := G g186
abbrev g192 : List Entry := [(2246272,[0x2014afa26a948951cac190a1c42231048a35041055de07b4c2849b5ff30ac802f43b8084008e9d42430ab2527b744fe62500081a7c4c25919c0e609d6,0x558a48037ebea13a882089d53f0a01137a12]),(2770560,[0x104002d47010471f289aa83142b29280e41247800410f454d48141c3cc1b241524c2585c84500125e7e51004d76888e67b428316f50820001107ba,0x3d76e40009b5741850f20812a182440091af26]),(3032704,[0x9061005e945d1100098fed10a00999721524ceee002843d228257d20fba11113c17d16c56329fc8ca00438e294141282bf407984200027af0480feb7168093bf54902bf22281085cc149100010b1b34480a107e2,0x50f41e57401428008b8f3129014a07d08fa]),(3294848,[0x48fef8021ded088583108bfaa680045cb92a5a9f637a244224820003e84e26120000572d3a9645fc203cc76d298725446aa1ba68960144816d20e380bf4c20aa0058d382,0x228b8406bdbad49244ea]),(3819136,[0x1851454821615cba4c9228ce3815cbd8df7c04716a134268f2022c03b824440b6002a2fc283333002aa7749041fd18cd2255eac004023d040ca4e692585510a58c061a7c0013c7c33806553d36,0x11032c0c390c601aaa2e0908001ddfc03edd201306be6ca02d6b5030e90c24186912a44058cf1826554917936e29883f98a7ad54108605c864e422882583e9a9020c4ac230300e,0x4f0a022001be4fac5049001991360894108b64420856e5022099be746a075b2c72630504443bcb802e85a96521f66de11810853463d2223080062d7ddd85080020c3cde0414430c7a6,0x50a220c294218c444c2325d0a3ad33a226844c611cc22e680c38c92800b87e61c2185502a17d0c11510137201aa89d6907e3126449018e253984a1c882,0x218b6c007d9d925002887548b77f44490083539c15468f525065b000fdafc9508c312989220da69e031210034affea]),(2279040,[0x2114409a4f2098000a39e5242ce41438488040e8e819572823421883fd2dfd148558b001e95d95728a0e37bd2ba35a647d4974429d320000576e8e820ab22612a01167ba8143f60a,0xa8f141f1a6a04492a3ab197c23114a849c908eae84faa342631fc1a6990861108442e441229df08425b494abd12094218f71036e7002b6bc12400c1c7162514c05f04d22,0x43000785d8aea03637dc480e15e8687989a4211b40fc14996ea114d38e71022901ab3eec911c8111495498800ae798268985bc0065db823090001ff78b600997bd1391840c7f49b04208492,0x50411804a163e049289292c18c4a01b8cf06200e477b5140182d5f04492a496874b020042d7e8561342010af800510ee47ecb002f1b632a03a1ea1351bcc8c61ca8128e1d1e8063af66,0x31c1e01808fa128b939d02291106931f4c41022a941e521010284de30c8c30b092e7e76ee39109ae22122008a9c3b2])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g192p : ∀ e ∈ g192, valid e = true := G g192
abbrev g198 : List Entry := [(2803328,[0x114754a0c22e75752369fc0260f42928a4410d665e51b28600859c4b67c89250e12072941f658418e6448400217718040c84880b50e000fb5b2d5282a4d0a01ee27fa146da67ea,0x24079f3c0b12398116c04932130491a205d78e41823286169f2ecaa2830031d5c91f90e96127c801aab492b03be2d42641ce19000c047d1153f61502040efff24210008217a144de,0x13bbb1e284c490840055ae4c1bde660508a4505bb55f75207bfdc46005010f8f0e5dd03d3057485000e7dc12442582488e60056d5cd04100064ef6440a00813f67149010900c69d68881bfbd2,0x3103b9ae0d04032d2d43ca20a0c9ba008615892847508891804c7dd8840a3d9415505506004307d088324132db0892062400402d094006c2d323001acfc099e7007d0d72,0x144891538e890849407895e6314611c1b07808a02065250ae258f95760a41030c8c186925163a00cae3b2]),(3065472,[0x4c21011f39a48c1108014a1f1288988c001f91e85113251003ffc7b54930f03e4a22c292e617f724a0605d08aa5f740842310a55078b2800eb9736,0x61115dc32aa088b5008e1fbc3d03804ebf448164fa7227f6922128b1851c01aabc90208819367eb14e0d200581f90f83f30c9488430a49615e1100711fc89007e2b736,0x50401dd257983230c8678e229903d8004c2f090029efc200457673622311036d7d310410f92b51c080e0675056908d0f00912f73554511460c01d6fa842511850dba7b953fa2f4405f4eae,0x208a084008e13ec61429034902da53ac05051e4903180fa3e30a00be23dbccbebfb23a85abf3489a1123682ecb12002a62d88962037e7b9b5103091dd151467b0d7330cd79412df15b10901333756,0x8a0c935f6482149792218a3648021f1b0d29030e380005ececf4a52e7002c2ad41944222460c93f3022281067fdc52]),(3327616,[0x14480005c6f8e8aaa880cd09d143f9806ac7044a02beb9ad5afbf0520129330633109d0512082640873e8a2828091beae223825da152513132cf288600910e76265eed8ca,0xa0a92024c065482251409c3e4c98443bfa0dcc8acd280840aabee85f4220ac47603401667d422481a0638aa9ed7000f17e0924c12c56c18419023a711436a2142ce,0x267142b3a8108a639104283720844a89170cec480015617c4c83ca261b14601a4c360302090a050041f47e565abe844005e2bc88a08a206e9fb44010bed20e,0x22282f30016378a8533e00201bc0909ebf78624001733f9612494302115a8e97a0910434154401669d0a0bcaa00e5ebb33151c82467c8548866a82000238b8a22040604841497bd196,0x512feba000ed2e08c03cdbca8187da458c4816724f0248403f185d515cfa2c622d7abe90690d2a62249cddfee]),(3589760,[0xa14826004b3bd1aa7a312301e05ef37e1042f177f91007edc89d136ee8842ca73312540d100a0e239ab01489e88a39102a9dc891816211a461006fe7bb8a0057a6662d938e,0x112cee800c3679836a1d342d023c41e8c650214662181028234888b6e40c53261a4c1d9579a8a007195f846dd809230f1522205a07bcee80031afd88a426db224920017bae020338fd412,0x13106ca1e84a933100033538c621080a3019885448100642ffb11220210a18d96076a4205803fe4401b797ea2280184b66875bc0250e8151286223cdf98ab106b33008197c11200e873b2,0x116400d47669cc432c37310918d480581ec34a5852f74000947e689448319134a3307dc6100a0a4961023044dc4114802eb7c9409941dc710c116edd228280da,0x16150a51d78577910575e941011f390eb293851420062df62520fcdad022004abff16502963e892]),(3851904,[0x4060cfa2398bb49b316989141222a32a046907c14100f9cea84001633986684624ff30841ff91fd203617246528ad5d0b900eb8f4000f36fc21045969289a228100327787325049a,0x50804c1f050497d22c2000cb27110851bffba620c0cb446012ba600414d306001edaf6fc9044ac427640f676002e3fb29701a36e0950149ce93248e84184651854926,0x50846f218002e27e480020fec66429bf2b20115fdb62280484d8ebbe211d3460128241910ca49754003ce3ec8496d202231e84b2a0a17e831a46240414715df76,0x8a044d4c400b5c7c2f4fe42e080709e0085df880f04b444c838d7509fa8272ee8c262320888450121002a677a8a0920009fe5d0d88a0009e1e654913490a0ba,0x242800be1f091a22678024bf4025451a09a2186144267ec278a90088f83a2d5116082023e1e68fb3a500e2819b148811585f76de41918546540612d209a,0x508800613660148022b3bb98980dda2b22009ddfb44413421ea09f20287e9d20807ecb98e222215655d420a01a763abd11009c7b58938fcc2309628800e46e28fb750d08608e2,0x2a5f1869a005c8e9544bf344fb50a3e6b8c12]),(2097160,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g198p : ∀ e ∈ g198, valid e = true := G g198
abbrev g204 : List Entry := [(2359304,[]),(3670024,[0x4af1c0535dc88a]),(2129928,[]),(2392072,[]),(3702792,[0x808e0ec0410022b746]),(2261000,[0x8a130465a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g204p : ∀ e ∈ g204, valid e = true := G g204
abbrev g210 : List Entry := [(2523144,[0x4a6312001533f2]),(3571720,[0x8522138ff682]),(3833864,[0x450d5a97e2201463302931c946d2441a5c240d0409c3e21064465e609142844f4ea9dd308b908075c7d1824ddf110029f3e0203008da1077d7604a02bf3ae0e,0x4093ee804199176024d79c019c67d1039a1b01e]),(2101256,[]),(2363400,[]),(3674120,[0x8b93ba5429d765b15e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g210p : ∀ e ∈ g210, valid e = true := G g210
abbrev g216 : List Entry := [(2134024,[]),(2396168,[]),(3706888,[0x4418da9f6d341a600469726]),(2265096,[0x21c439a6ebbea]),(2527240,[0x4f5e9909036479082]),(3575816,[0x22a48ec9003437d8b6])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g216p : ∀ e ∈ g216, valid e = true := G g216
abbrev g222 : List Entry := [(3837960,[0x17eb4619140fd90a0a6ae0249047ebf00214b584b55fe8a8ac0bbde9d24d544417c9d93050edb08495eaecc0a701359d024124c214000fef888901b74e8a32,0x1408b1900217b7c9894cde198037bed6a]),(2113544,[0x5047450b2]),(2375688,[0xa28a06477fa889004f3dfa2]),(3162120,[0xa887a5f450a0691e756]),(3686408,[0x293a082450ac904d66e6192602ffb8d40220271fb49000eedc84507e449fcd226420c324890310e5d0253103be7d494213371ae3404e959886,0x8092d3304d22421920cb7812c2]),(2146312,[0x28682f3f4602])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g222p : ∀ e ∈ g222, valid e = true := G g222
abbrev g228 : List Entry := [(2408456,[0x1420026a721d92e2]),(3194888,[0x2a80228f99084a0a]),(3719176,[0x503615c00a85f2108c1630032d7f400438fdb262a4402c5998710c36d411343277a4c2d6a88b9309865d38411d8a95460b0249a,0x10087065054422c94d41d3cfa02]),(2244616,[0x120625b05f9f9a]),(2506760,[0xa98a84080017bb92]),(3293192,[0x1132c820262736])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g228p : ∀ e ∈ g228, valid e = true := G g228
abbrev g234 : List Entry := [(3817480,[0x40268b9149a430a22452401500d284052d2af497087b17b111007ffe808c0a485a4cf9120d01b1b7fdc8836f226a4e1e17800833a211420e,0x10602119054446204239f38a]),(2277384,[0x4ff5c863110028b8cc1aa20043bb62120c64619084debdc22a50035c7b224ac04e4116a48455108671265108d29804873b832006791b01a0830e5a4108e8d003c487450579e3065a,0x205aed883081230e776924c05f00782f0862]),(2539528,[0x1418a128a2f77b720448a25594fcfc6102011f350fde3da300a39c04d22449218658c406e76c152f25948c18c6,0x644fea0840268f4d2403d3736]),(3325960,[0x4819edb6309547264ae017551169c890850ef01fea0a0a9305f9532aa48c284491467a5046379e0c228661489b004159a56,0x540183a7faa2cbfe61d28ada24807d31364a]),(3588104,[0x24a01a53f015f4f9640f4673110066c9f2f2412855ff795b08116f3d20359f081a4a000fef9890110f7ab2aaa819f55d8284008fad7a184991b4282031400cfbb21e,0x4341cd9a419420555579bd12e9faf86]),(3850248,[0x402867800cf7d150089f5d51ee0e2d451761160cfe8478b5111f10c1790e72742f98bf312902eef89439d134a8442f445d264b94007b1e30c4844fa,0xc20939c82209512205cedd25c864f422890019d792932909949820214251983b27a5225e1cdd010531e0e40a22f98250a10ca2b030a50246fda,0x4aeca806c0036ae8d08900017d5c0804f7f459285b36df0300022bdc5a4000f5bd08c7a22417120853b214329290a8204414ea0d868572e8a84209a1fde8f3000310765821987afa2,0x1154302025d9dd08601c2501eb46e08500286791a11b5ec2b0918ca9af2282a240499b613b08256054b08a8120fb0aa7b58f1633fbb8e892,0x2b18cb89115a4549a12008c5a200783d96503c2f68198f94c29109546125af004bbfae6244a95bb8a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g234p : ∀ e ∈ g234, valid e = true := G g234
abbrev g240 : List Entry := [(2097672,[]),(2359816,[]),(3670536,[0x713c8810837bba]),(2130440,[]),(2392584,[]),(3703304,[0x8c74482])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g240p : ∀ e ∈ g240, valid e = true := G g240
abbrev g246 : List Entry := [(2261512,[0x5118696085082]),(2523656,[0x3056c0089ba8c3005c4bd2]),(3572232,[0x28c586]),(3834376,[0x2b336c007e97108462a082624a0395e9404a8829fe134c492152007f4f00b4bd28ca62820891452a265484922382b10c12411f5d90273bba,0x30800253fe101a075409aaa723f232172]),(2101768,[]),(2363912,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g246p : ∀ e ∈ g246, valid e = true := G g246
abbrev g252 : List Entry := [(3674632,[0x7d7fa3c4a306b5716]),(2134536,[]),(2396680,[]),(3707400,[0x202f9790806c6ec2]),(2265608,[0x31892c5f732804a6e9a]),(2527752,[0x67be00185f639865b37aa])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g252p : ∀ e ∈ g252, valid e = true := G g252
abbrev g258 : List Entry := [(3576328,[0x440bd05d96d4260178626ce6]),(3838472,[0x2fa64544495524325468073eef0902522c8eaa705a2854c9708996495480162f7d0400829d185000ee7f6200aabd9aa1121144776,0x220034ffd0c20d0377fa501c47b62a28fbd0a]),(2114056,[0x92444aa3ddad6]),(2376200,[0x301f6f59500391792]),(3162632,[0xa100be95f05126]),(3686920,[0x5700ece53d8975a1fde7c8a39910011c3e8924242cdeda662496266b741115450cbdc46020da80196b5044519444025838a4117beaee9016338ec410b805813a2,0x503026a12003d8ffa54c94060257fe6])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g258p : ∀ e ∈ g258, valid e = true := G g258
abbrev g264 : List Entry := [(2146824,[0x817d6f9b25a6]),(2408968,[0x115334a298e]),(3195400,[0x1836162bea]),(3719688,[0x811c1c00255660948588dbc01ab9b092800f6e363a202d9851d09c948210001ddfbbd2e36001406e2a8aa51446001e8760bd4c148420890ac900b07d248807dbdf492826,0x201a51e88a01ddbe0e2823d9d1381036ab8a]),(2245128,[0x8a226124425074e67a]),(2507272,[0x54240c280c09e8b2])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g264p : ∀ e ∈ g264, valid e = true := G g264
abbrev g270 : List Entry := [(3293704,[0x1502d98fe08a9a]),(3817992,[0xc65fb022cffe80c988a458e896ae464a029efd7312094d440122c38a22c224071af638a3d8ee001565e0a10bac3bd228186041457412862821deafcc22,0x94c11c7be00acdd3a2800680ff64d0ea]),(2277896,[0x8913551d288a245022f34803620346abca4041b468f89c321209016f0482cfdf6387c372450fe02b44ee5844a00e23da8233ecf162201b02d9842290a2,0x445b6f67233d5a02060444a6c36]),(2540040,[0x12650e0e635003b9aea908005eeec1b93aa9141803636025c660992a06b0a3d1008a5d950102304847d28a82ec314202486a77fc24803458fa491826,0x41b91d8841107928013dc5cc4801d3782]),(3326472,[0x2803d1e47888200234fa24d5bc00e8fc4900d67e424e101b57a7894458c301fe4c241e3a9c884449eca10a0b44a1809320c025c6c942241f287f24a11790630610a429bf06,0x22c730095ce4a007bf764884e7081a48c7a]),(3588616,[0x10608400b3ff7625a218d530184490053f5cd35e81b00083fc120054ce9a840cdff3112494043697d884b090910715d44982261020d2,0x928c6043112e8301527ea817acf82])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g270p : ∀ e ∈ g270, valid e = true := G g270
abbrev g276 : List Entry := [(3850760,[0x22ea5004716a19115460c95a45d1104c01ac7fcc95150018ef302841122440881b1d1150025e5e6d42c288aa08930d829851529140a0a1311e,0x3000edbc8912482a8a0f0751e154d2458138b72e0055edd588915080a830d98c836d1b121064ab2e820462840d958d4bd10591cf83d28b2407731d9e40241ba7a,0x1766c8b12891cfafa01d7308249262a2058f600474e4c421897ea04058b3673923055116928b3711201eb43e020a48b673494494004021f5e,0xa000e66f808902a60012cbeaf4001cebd22832492a72cb9192a2f48401537a8b68508d04c00573d1284204a00ce51e921053e4d92e5608780095f98224602,0x5110275d1a569348809dee24d112323a34d2db290c224598d9811d33c02383f928f058ac8461a]),(2098696,[0x12010a3ac63408fae6812a]),(2360840,[0xc001f02e82ec6db50662]),(2885128,[0x130449a]),(3671560,[0x210cc544375b508392171820d79bf4061121f4945b2010176ca3e8830d9e911844828c48cf009f28f4db090200606a6c622000a3ddd200baf1d05c804f1d4a,0x835098008e1e8364b46622803ac5e80804d9ec75e]),(2131464,[0x11400786b9941402])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g276p : ∀ e ∈ g276, valid e = true := G g276
abbrev g282 : List Entry := [(2393608,[0x205e97478a612]),(2917896,[0x100c77fc21b873622]),(3704328,[0x280015e792983692800bb2b82814641104a030876111800594bd191f92bb10a445824a201c81b242088e744d4114af6692154537f5611494ca50fa,0xa0ceb7c487dc3a2ea022b7d86248135a4d62]),(2197000,[0x8277f8004afea9100101f308e]),(2459144,[0x2014b7a48512092a]),(2983432,[0xc20204d9a7089a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g282p : ∀ e ∈ g282, valid e = true := G g282
abbrev g288 : List Entry := [(3769864,[0x6112d07d824461b18a57000869c1431e48540d7709482ffc5aa4a8aa868a810608d10d77faba412c2e61d205dfa699a499a44445652c11a801797a0e,0x741510f1d001887776230481f77ca]),(2262536,[0x822c4b528e8824c01a4db3494249039d1f234871e8015161acd01fe54708a308a38a1036037c11320bf0373ca450187a0e8ee421a98c7d44a223080ea71d861806c5ff2e,0x1400b71ec56800368f04628894296]),(2524680,[0x450a10064ee481001071e43ca11288844452dba4b841d424244bdb248c5a502128a4b8d242a116448aa2b0fd3a1201463fc46212800d8a082b2,0x28ba1ebb90001cb3821150492]),(3048968,[0x934a15c5700150bcdc9329007b77b78c538fb3fcc0084eee88f0d248220858361a3f44d2402a67e22128a000e4bd0b07cc5b112abd0093a792,0x24f14bde0aa8f2889288a]),(3573256,[0x144403c827c8a652502db1bca448224021188fc4b080e5afaa40d7575cdfc79610423156431c8612511488a1a4a220c72ca,0x2109ff3bd182092403ec5e209bb7a96]),(3835400,[0x80c0a7128c801b7affd1a062a061492c0a0a49400151761a220746ed07824cd5ef94a40c2678810c97449292828248551242406eebb98144495d29d1421e7c10134ff8e,0x842753fd4a2fa587524a000c0ba72514c12430caa8a12286002d6bd34196121448479c4804e19791849a4a00d6bd180a414265ef82,0x648d43433389d3d200101fa1296e055e9c25032627f8a9822495002368c468e10592d8f84404140cf47466144943a2caf0815d85a24591d608282,0xb45450645efc9a61a0a810445e85e66214102100042ce68935a126525310831c8c578456c8012f96b4a0033187c489032b89e6cc50c46,0x1a009406c7580353bd554159fef90b1eee904bf731445082214000646f754186921187022831013c2])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g288p : ∀ e ∈ g288, valid e = true := G g288
abbrev g294 : List Entry := [(2102792,[0x40810bf0a9a]),(2364936,[0xb0282880bf26212e2b82]),(2889224,[0x1438219cc191608803bbf46]),(3675656,[0x515254505044f2803da48112039263c880851eab2b3e60008cbbd1083d5d0aa98c83d9251e6242830ea40051cd011003152e89896eea30c062ee7ab2018d9ff6,0x2c1101f1839164e5af89583146055acc17a]),(2135560,[0x2905039b81e9856009a16d3a]),(2397704,[0x88a01a60a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g294p : ∀ e ∈ g294, valid e = true := G g294
abbrev g300 : List Entry := [(2921992,[0x30182d01f8a]),(3708424,[0x209173485149c8a0a200b6731094921981baad0476182832abe40859d5342101313becc51713aae0c49d6e373506a07c8430ba8451814fc47a24099ba596,0x320e106c8338101f306c418864d0a2]),(2201096,[0x2623333eeb2]),(2463240,[0x9c7fc0818d2]),(2987528,[0x1124df3928084633ca]),(3773960,[0x1415522fe2e69504202f7a5714801a03d049409b42e894df236c509250c90c095502ff5c0982308502d52234411fcea089059a1fff44d3f5822b2,0x2303ff1b4050800479f3610402583831666600af53ba])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g300p : ∀ e ∈ g300, valid e = true := G g300
abbrev g306 : List Entry := [(2266632,[0x4043f784832c6c8ba506101002ab3e0fa8c021c8931600641fa9115062c1a225718edd32b0c88441bf8918535a880102bb1412c0eab181319d451901ae1d0a,0x15826916b97d730c7240e1d47fa]),(2528776,[0x157499440125fa12182509911002a8b7a72830003556b2407f8a0932042412c23a41e86900cb8b922100364fd4621e34fb0c74861043841127a11a5448a60a001529a16,0x4c9283095683f9d6b01923aa]),(3053064,[0x4a92300d25c5818b094526900a967822100fe41dc9124847d5301910a4c37c5093250e6adb294161bc601431c3b166,0xb44da439c600acf982250a72]),(3577352,[0xa128a22a08c04490822b724505088be5003eebe244511c926820c388fd2e632418c38b285182224008aa3f9211a17e86133921de9bf08da,0x444809297490421282]),(3839496,[0xa30b17430ab8459a8430814c56540a01db25f9a49aa929820a93001b7ff948008eff36a1198338f45421613006efe003167fa,0x9666290e39a1a5555281d83b383204a13744449c506d069542cb7181128054feaca631448119c4886c66d36845d18ca,0x8100f84044ca2104316ea14a0933d51878cf6d80e50053b7f0a13ad41080c5fc3a426018ab74595156421007b7685c420dd76ca493204b4601a7bb2,0x50a11282888770011df60b0c14a3fb660944825de27ff00ed5e541c45c190c2a003437d5042427a91f5520c202e3bcc52462aaa120016078940c322bcff528000ed3d0a,0x150256c99e888224c9231aa2303d91d44ac90493d8a1400cd13d889400b832d39408401ad3a2a]),(2110984,[0x109a18220e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g306p : ∀ e ∈ g306, valid e = true := G g306
abbrev g312 : List Entry := [(2373128,[0x515a1000a10d12]),(2897416,[0x32d99d3c1631f41846]),(3683848,[0x218a094038359864e6ce021fbba4dee927080010bbfd122319000551dec9250612af88b6d0a08f50ab6baaa4f46b42983bc002fffe2,0x911d644b6cc409e3a1136]),(2143752,[0x3042292a4612a]),(2405896,[0x8a15162861402]),(2930184,[0x41343a885100fc51d02])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g312p : ∀ e ∈ g312, valid e = true := G g312
abbrev g318 : List Entry := [(3716616,[0x5200387718b182013afa4d0848160e174a144574d79cce50fefc865f34a1216edc000fef9320433407a865419d6ea092aca08d3f6208ba516dd9a7411424e,0x41b1cf108504464a165b88806817a6]),(2209288,[0x209f6fc2014e5bea]),(2471432,[0xc1206d6f660c7c369556]),(2995720,[0x240c211637f00345fa2]),(3782152,[0x24a524083fd124a0041dbeba4440b1eecc30a3880a6f1f128988606095094230496184b02a1a77fd694415823a0037a220e8afa86,0x14c79b8c91b82af288e603363fa]),(2274824,[0x9002c23702492da25950800a61f555784360a610412a44c520d190ec881512a8c80c029d8e86130447ceca611830822082a,0x901001be79b177393ca0800d2cb80c509000848d1a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g318p : ∀ e ∈ g318, valid e = true := G g318
abbrev g324 : List Entry := [(2536968,[0x2499780248f910a6000510f0f251a1112821113151103cd1e88a01db7801279dda803fbee52d8f7a26a1bba60024f39a600aaffce4118c01e9f722659c818a4462602d0180fbea,0x2884e2c1001473e222e08084c2]),(3061256,[0x2408a09dff451019ee50091f9d1225a1d0844b6c07f886121462aac4611922804e0bd8493ef212a84102374b22889b8db4092c0458a08fa,0x28309376044415a18a050543a2]),(3585544,[0x20e91d3231c4a22d884fad43284b5e42889564aa2829972ea44800544741511005168e41415d08a08e19fa5200a10e0880b3f9831103c36e2920e39f204dcac8a2,0x80c0b91461103a5b3643292aa3a]),(3847688,[0x17c1e012a37ed2044b1c0804253800428eee0fa7e5c484009054fa03106081e4424ce38c84001151e4535e690076ce002843f24c1827c96d545c2283210ba2,0x400f62f218250454460c514b1d17531450763dc00ffa716a30500bea9f9147f283493084e84230d550c44919cc940317be39281f126a11804a312991361a,0x1c0103fd0a1526155330fa6265a426e23a2a20029ff164c1166123219152e66c56114188011eeddd215f9e98826d081973a31141a9898ce928a,0x316aead5b9054655055ede0a0030efa328630a39a007067152404c067aa30b3844c1122a0ada7329f066d1e511a48303530023a8e2a8d2,0xa01b5746195429fe7e609124803d37f45402ee0d1be81050b62a944c06009c445c92184ebd9480ce3f2aa96f8a]),(2115080,[0x284a4a1804604f7e03231ad4ff420810fc60013ef9a87d4684184484d3e605a5148eca8d88140c792249e006fed82a0aa1e1e42036af28412a2c2,0x81ce37440c2e8401b286a08100560c20ea]),(2377224,[0x20006eff2088a62c261ad023a4c1fb0086f9d282c511446282af303500ca99ba6cf76acb8f213b1147499050c228671d5f44a2800474d8250a00816eff24200aebfc222817b7cf9a,0x823f12000ab2fcd410af8041a7f11261a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g324p : ∀ e ∈ g324, valid e = true := G g324
abbrev g330 : List Entry := [(2901512,[0x14104008ed3d38800eefd924da5a4482c8d57f4430502242803027b283c696c59300dc9989698302881fde45205003baffb341831ae632708940b70c00287f36,0xa300d503f820346dd05311d6f5e03011c382]),(3163656,[0x842d56c76ba5022243b34e0010e38a14131225a500007f7a8c501fe40276bd530da409c0fd2c40463db2d14182082088a2019f7f248899223092c33ecb0830ca,0x22003d97d35509f6f209244400a6ad314140c22]),(3687944,[0x2432a22401fa444c820081cea90b45f001613cd4da10f3ec664e2a284a5af6816855a00360bda500b65d08eb579481307d12262a,0x842208b799832b3caa27651287c4ac393554422ac72cfec82283c1cc32550460034c57c62013c7e2a8889024a3889293153b2850817de7b2,0x56088c187d30007e1d926000318731001fe9e690257ec760217747d50e1a30043cbb31840241bfda29c74c2488b8a22452600addd5924fa4480faa0e488642,0xb014de3a13982849e80ff4709921007c0b83061e482418a1245345e120a04a3cf8a220026af30ce50228288d91107b00438de121541fc5062a282114d40544998d6,0x1a064310bba2824101225d911f67297419995e65b532002c09d1e23ed1450105783e2]),(2147848,[0x2880e57f98023e76150ce3cb8403d9198c448c0fa73690a84314050e1427440da574c967d695922221594d42232467735615000643bd25134c00d56d402,0x12801e9f4a404955e0aa00d9679b639f1baa]),(2409992,[0x225922490e2ad000801d8eaa388c0026b398008aa21203e95dd050043adfc91b3ef662b891486f611348d8db102a0705ff58332231809c5d1a2828783df16,0xab3480432bfa9210a20baa212a]),(2934280,[0x84052fa48bfdd15805293c121112864d051101732734b0406f817c0101544cc0a511a62204d33f1292001517c8a9be22844444544fb88805996e8e9093e,0x111eee60ab400db54f48c534033f2f825049577ca])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g330p : ∀ e ∈ g330, valid e = true := G g330
abbrev g336 : List Entry := [(3196424,[0xd166de6ea92aa2a941052470ec68cc9cc830289d4f309231802ebc6d7a80ff251084b0918828e4a6f97500ccbecf78b1132a68d36498290042bea18292,0x9311803fd7f0d51124008b96984a0811170862]),(3720712,[0x8023914509cf2118b53172c44a877b9a5080830461246144484677be00270f83184480434362a8c300fc0ff82900d58e2e2502082388a0275ac0126af612a00470af0e,0x2c031e4beae8086222204a72f980284a001f1bd0910938e5ef669020d90eca02fa5cc20881e8f166259448c81018f7ba35229250ab920c82882572e82321fa392612,0x49196a0205c9225422c20f1d5d9428c6c498c04de1e490a04aa66b5210c9565124564dd4b0410f57c9c486ab7ae2855178a40d64c8b10aa08ba,0x154c0080c3fd230088509177770a12c210c51c60c9494140411806d99b085b400689f4281186557620072ce6894003745b054872a2c8632483ccead091be,0x141e467f8807eb3f48ddf722c21018f36f2c45887e67fd6401bdebe9c46223060458290aa]),(2213384,[0x516810d3a08d0075bc20b0a285442820019a3d888004d5f3650bffe308218a30d20072bff82860a725f8a234b22b086802f8c74602040c10409441c61402d79e60d2236,0x4c0b00420d8220071deac89f041025c75846]),(2475528,[0xa2643fd8ca9a10012c6fc040922d10c04881ac1282807307000b57d1ac0518d284b0c31b56f03ec380434d8ee140884028f7844daba0b21d721f92,0x29a922e682bea21186]),(2999816,[0x420075bbb0ca288a073cbfa20d069fd20e84c2e8e4c54454480296fa0931080af1d1514289254d444a0500d3fcc262e01e8a4a02,0x4031de6014433997a44c017b3be44810ba5fe2]),(3261960,[0x82891f21a5b9006f29fb2240021fbb086122649042ca31c07f94062fdd80922950ce289a1979cbc818e12568464a0894b343bd0c35cd2ca,0x232221865113108642])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g336p : ∀ e ∈ g336, valid e = true := G g336
abbrev g342 : List Entry := [(3786248,[0x8062e747129021130c7860c2a8c33006f5e62d18f942b3203e93000b7bf510c2b51ed2a115b208b081337ac523d4f012507ca9909041155156,0x102af7518280fefeb2203d33b20c6dc810601e50a08224619e900689d9ed011567aaa028bce01a3f822804287ecc783044818f4901b653c8618a135a0304720ca21826,0x8610c2816e77d1b084408240003276bd8d1ff225311680f7ec84ec2274749aa24288308c1b142cd151163aa035d0c41701f9210614224c014f4cd8ce,0x98a89126beb25f2e2450486d0a0a682895261458c01053992100b27ec624a9211198972744408120ba29860ae3c7221c43228a46291057bd2,0x282284aeece850ada48200601e448b690db9c0188fc511458220139d84012b0aa450a89400217745450d2]),(2246152,[0x291478b7db38c5df4a1fd322122e62d12bb22281806283187ad90506943d51e55f3107d97e8a908f24b450ef5444aa108c24101086088861a,0x4111b541104448017def110c02]),(2508296,[0x119c7f048a8548a10031066052490d7711d6ab000812faaa68800510d218aa82224fa82c2a2905855b11500e9590451222628003413c568f9560020a340a310cac2b92,0x88658401faec14403e16660c80891fea]),(3032584,[0x12dfb5cbca4bbfedb44361d8e8402dbea0c62a0792f8a480623308314b1b0940612e0211100207bcb082481cd7c1dc411a580271fa49006f47a7aa0c464482b383f92,0x40ad9a12200411e2c95420d34e8c32]),(3294728,[0x4411af3b28c2a98011b4a42c13d0c04700159f5ae03fc621dab3f1187d102e4f9aa8ca5d5352c365810949201d699801401d8dfc2,0x90135b49a30463a88407aceb08140c226]),(3819016,[0x458222180048df765101a6343521104ba8f91e2226bd2ab21145d31d0446192c1d62f4490a06d78741103daff4a03a5bd9018b3e51ed75090904906,0x8946120182cd03a282421a04921d3780401e4b28324da431cc00e96f486210e00450804227e8290ae6fe104330084301d81ffa06a68db7e0a011ebda,0x100b4000af1d5a063b763b222712288c6d8244aa4400031dec12408000e8fe91225062c9f125edde6958d202cf6fec308084276258503116,0x1100054abd350a0c840812426f2210c6420c404d727e1c0606b800ab2d3a68200d067e94b02c803b96d981b179000146fe58a08418144619601c19fe203cc7a27900ea1e610a00db839a,0x125178f68eee8124e0ec734060aba6bc893c8948608a8941230c912a10062fe4d29b4f2])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g342p : ∀ e ∈ g342, valid e = true := G g342
abbrev g348 : List Entry := [(2278920,[0xa36a1ad52850a227e04fdba42a25694d0251f275f90a224ca672ce234cbc942408c654285d425dea130120033978624cce269768306cc938a,0x180914c88a89911492c42086188ae88984418520125a4d8609102041b113ec2fa6c24831c8852ea3b00066f3b2,0x1104d65f744424021a4be9380169fd1151281442185230ca4807e9e2504622a830465098490019cb4fa22d3e99406ef91fc9020c211430c3401bab92,0x1c007ecee250d1b43600717e2d4200ffa704b03246800f31c1ca82c8f88914208a82830983963ded300a71d4268459e6091fe53f290735e8a91a0aa,0x482d4eb310564804b817472011c5b2d1a9d72200898e62128211710025af45560a20d769dc08510f4e]),(2541064,[0xc2314890db0024fbc9c9493c11f25446058905bc0521630826a27ff3126802057471186086388854783b4a400abd3d4407c88271dd84a889452a2900bf47a6,0x1041240a67a048b90922c76cd6442a220023d68112052bbd1c96dc87fa7db0feff587501de1a03414544685e0298775104450209ba2f602a0392e4411840740078a,0x680ddf23cc861124140120478240a3bceaa8ac30a03e34c83008c203887350622b0503bf3309a51411a2fcc31b07d526d583ca8c1188626f2fc6,0xb57c003d778a4a823181850052cb50e24986538bb94859108c9300a979e4f88424a0b9ee648431124ac8208881bc5e4408840f21128ffe62aa0384fda,0x56289ecd8cca0d3fda80648a56460456c8ca1106649f3107d45a30d91288a92]),(3065352,[0x31004245f4488194b0eb95452986124b0495b0ea9cc42181120a8ee250ad2501c3dfdb18edb06b9beee1302dcfaf4d230a9f505280d4c9cc62,0xa1200ea1e771100c7df47f24aae4d0c280bc502e69e551240f98f1220d2a2390c942518f10824319b824250135e3d0311a4aa4564be1230192208400dc9915288c6a,0x20857c004c7e210b38a3df3c868b22205971e81d08c448b50ec95907925494509746220479799118aa50a2612bd450954c216,0xa1584442000434e892224a041b113fcd1995e800be5e260d56e5d5f1022e5cc9a9a5310fdb400e64f28070b737d2118b51257f218ca8181dd0a30930d4600050cfe2,0x242b040092d7e494852ffc524e10c2a230840768ba8531212679c5daa4906]),(3327496,[0x12902aa0a01300ff220038271545085822ff904d741011f7de4a43098a8512137e88a1840181ddc600299f464a143312a1918006546b0c07f95013fbea02,0x861d6458cfb800bcbb3989e7100c157c6942958cd009492f45a603fca022669208006672d8210a148164c82400e59cd08508a58b5433df2200d56e4e,0x18189b80129b404810c74208f941428972886f5489a73063c8410072bc002107a44315254750041e7233c07faa00a31d9234e62a140c286007d1e822114240c4a,0x982243c69c8a451003fc2340607236212842d402e03ed011005366fa91112d61c01f08fbb203698cc0b07fde0c4241093d91016a9c86d8c24801840003f0d6780ff741f4dff8104744ce,0x180d7bf6049141d9514d2aa220a1ae84a7ee00681fea552cf66023985421290500d98d26ca00aa9f9128b2]),(3589640,[0x4b46ed90a8632218a662b2a0a0bb2522d91974bb2287331f66315080d77bc122032237f49584484ecbae8b4041092c09201d9f9116a2,0x28372674692501cc0a316ac023f3d5a642409a2c2082ad2230814889222fa10309230a94550b558a063b707354003def62310397770824fbf16,0x49890c35aee411181784d9f65880c4e5f79300f12cc30911666808a62564b65275e041c1406168c26cb9bf0acc942c502121407662,0x246488006e3fe888507c8ca226960d434e9f288196a0004bb382400542e9ec802a675116a4262bb602a2224094d89b0d24944291b009a39415482585e618b20601257da,0x17c3a88222c2a470b4a5807b8479480bfb7d04da80075d9a0618003fbe30225ee468c64809fcc00295f22642]),(3851784,[0x8c1a36afab042a41fd19c41a4bd8224544014b4e2a42b33ca118110037afc24a0932522f89044f90cb43ea2241508d09442aba602485000b57e95645c02063d416,0x571203eba7a248114b9884ba8807f286dec0208734aa7592405a9bfd884ba4a4e8ca3cd9843a6eec23423c314cfa16b44ca0c00344f05483be46f9a,0x25f9a8334613002ae7704594e00871e0d06091b0dc184241a4b4ca463501d23a244a8c482474bb107ebf30d554721121564bea43060a,0x50c45a480540c00295fb684906c752187b7c1f308875183463d482648c0a5e82e8c448242dc00201681108005bbf5e84245a400297be21083a5166c050115ec003daf64918e988397ecff2,0x110c061c71d8ca409c35cc716d212fbc008a5d3c2389002497b31851af3ecb44ba778dee84114d13dfa152007b6bb8a1106af5b1d844027bf1511a,0x28b908fbe994aaba6368c0c0eaf083d79b29376f563c5f006869d9260005989e9225a8827f1f721115421852a88a00d39bf6e52e,0x300cb4741488298ed1250a029203e4482507d26])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g348p : ∀ e ∈ g348, valid e = true := G g348
abbrev g354 : List Entry := [(2097224,[]),(2359368,[]),(3670088,[0x1001c8da52283a]),(2129992,[]),(2392136,[]),(3702856,[0x101061411d5463a12])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g354p : ∀ e ∈ g354, valid e = true := G g354
abbrev g360 : List Entry := [(2261064,[0x22020aa50068af66a]),(2523208,[0x4140e6c202a83d02]),(3571784,[0x12c304a112]),(3833928,[0x15234dd381727686b210a2d908b310fb21886f5e88101742920ca24448884926494128002496b044a06000cfbc8d50104828244100e52d1908622,0x9c7ca0a29e940724ba026141422]),(2101320,[]),(2363464,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g360p : ∀ e ∈ g360, valid e = true := G g360
abbrev g366 : List Entry := [(3674184,[0x85900d861ac41805e]),(2134088,[]),(2396232,[]),(3706952,[0x28027cbe9da340fc34ba0a]),(2265160,[0x10010535c8e91c02acfa4a]),(2527304,[0x24440d1ad12])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g366p : ∀ e ∈ g366, valid e = true := G g366
abbrev g372 : List Entry := [(3575880,[0x20811aa0802]),(3838024,[0x4132ce8465903210854cc244411634c255094ba7fa82752204810a3e87254c889eed1880c6dd1d1154f22410d5027f720aca05aee972,0x2053078b0084fe7257c2015e35a152667a56]),(2113608,[0x900b0108004a6d402]),(2375752,[0x20fe945210fad62]),(3162184,[0x5d032912]),(3686472,[0x20e04e41088b0848d53a53409a984111ad7c8421055314d23080c1a04006ded6a20cb9d0510428206a085e84d870023868947c5342201caf61b10215f22400808af8d5a,0x11338498695044580c5c736802])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g372p : ∀ e ∈ g372, valid e = true := G g372
abbrev g378 : List Entry := [(2146376,[0x7d1c019c751cc9c9f682a]),(2408520,[0x20865ad13f1d7022]),(3194952,[0x1018ef6110602391e9043e]),(3719240,[0x143cbdd840088908a190152fa18292a1109400554d948bbbc03eefd001830ad304c4ba212817c1e80f108a084151b6d004a0c24888508c4c3044876,0x4116042210aaed039004a1d458410b0a6]),(2244680,[0x4282d64243c8030fba5a]),(2506824,[0x224033a2e98201ca0e410a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g378p : ∀ e ∈ g378, valid e = true := G g378
abbrev g384 : List Entry := [(3293256,[0x11089f5e2216]),(3817544,[0x22a02e85c8bd20671e51a88a12a50509fb434b0483f1f7ae788a0a1de80429280ed5a2f184d064941849345c9d08708ac29148440098cd8083042,0xa1411425a8c2602942]),(2277448,[0x6142a0c2680b112049d3a251142d81400100bdb3429428c1bfbe82048e2aadc8080a305091bbf005136909682611234014af4694242a800821a46,0x1223a5d38b19c04fb68801e2867ac08a41a]),(2539592,[0x20204220085dd62444210a4759790a50406ff18d13311ad01e907140050c3a4a929450049af50ce450b04b2eea1d2807290d2168c5b6a2144404a33d02985342ad412,0x8a8a528465212401cc5d0a]),(3326024,[0x42827253f2d44442084ff5344a871227d0c48949bfd026800949a2821122515844808eebd01922000859b20490b119022098b069195398c2480a,0x4992514192811dfc210a932]),(3588168,[0x4450c1294022fab602817a2fa12c300db43db04640077ef942908229148c00f53c9d1842120453114284a4450d0b4a18018d1a230902eb41a249880407f31a06,0x88c11080809e304f7361865505006])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g384p : ∀ e ∈ g384, valid e = true := G g384
abbrev g390 : List Entry := [(3850312,[0x5511430a16349424928e5582e583c75b529218807f689c8825e56164ef9d114a80987d9e64a5090202c50450094a22a94554d2a,0x4e01ab05a888120280daf7410d5609f12214842482444504451d90f9e0156bd29ee84a2118ca25012522b7e,0x2585172681004607a198929af10153f9d0292148a351a0cc2050a4a601756bb0ee2244690a06ca2400acfa756048885cba48430a310200495a,0x482c1860861a20879e86f56358d85d002ecdd0c845824487a984a900208e8c21240a0815a9073f7500c41107f86e6102f78860b35e95a,0x834d351212ce8d74508c204adbb015142a422611041b8010a360a4aa904a04a3124ae8c4a414a]),(2097736,[]),(2359880,[]),(3670600,[0x93014393be44a]),(2130504,[]),(2392648,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g390p : ∀ e ∈ g390, valid e = true := G g390
abbrev g396 : List Entry := [(3703368,[0x1913a088a32]),(2261576,[0x12620c1242a]),(2523720,[0xa0c51a1d983064a]),(3572296,[0xe8dea00428ebca142]),(3834440,[0xac2cfe89a3138405a3f4c2737d3d2941592068f86d1a2250293048c549009bbea8420b64b5009427517740440422fd2108810226102,0x2670452847ca080a212e84a]),(2101832,[])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g396p : ∀ e ∈ g396, valid e = true := G g396
abbrev g402 : List Entry := [(2363976,[]),(3674696,[0x152b242245a]),(2134600,[]),(2396744,[]),(3707464,[0xc72428a3a]),(2265672,[0x22a8228114d6])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g402p : ∀ e ∈ g402, valid e = true := G g402
abbrev g408 : List Entry := [(2527816,[0xc775b2848603d402]),(3576392,[0x682886162]),(3838536,[0x250080291a0800e57a049064218250dc942b21623b04a49966955340103423d6180d304b90a49ac3c60a43dc1b0d2301e,0x145104895314a6d32]),(2114120,[0x22222c4a]),(2376264,[0x3090c4ac22]),(3162696,[0x83b8dd198683a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g408p : ∀ e ∈ g408, valid e = true := G g408
abbrev g414 : List Entry := [(3686984,[0x943207bfd41a11484130dd352a3311448988a0c21468148286384a91158ffbc9988941b519c96886a4a,0x488a8a0ab4151019c103a]),(2146888,[0x40c3fd214a06827285a]),(2409032,[0x1140c21132]),(3195464,[0x80b76d409007d6d02]),(3719752,[0x47074a50880608d1a41050328088945b5852095a218210aa1902480ffba75404c1f52c4404040e7209295221392f820088a12080f27e90ce,0x54046b4e6c1af2902296]),(2245192,[0x1130905888d42])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g414p : ∀ e ∈ g414, valid e = true := G g414
abbrev g420 : List Entry := [(2507336,[0x494c48125dd1a]),(3293768,[0x1030c74010f8d1422]),(3818056,[0x24884082a42242b2588bd3928610c9440baeeb146242b30357074124a432c28889901a09e88224092182872,0x2986889a04a04181f6f24876]),(2277960,[0x84736f324219c8e13631b28210618fa124251bed82d2f81a842c7346752d69021c90a06ae30b5ea826db9146251a9d05145144290ee,0x5319095e9d1d8ff9b5069112]),(2540104,[0x1221604248754c4222254852e8a2900f59a347575e41294a4c21140ba21312213a6241692f422586010d0d2a,0x1410a010f24944a41cff75440872]),(3326536,[0x11409abc69145043428905028c2b52904984518a8585a4960c234a1b919163c287a113750ca912a41432632,0x8ad308188852216])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g420p : ∀ e ∈ g420, valid e = true := G g420
abbrev g426 : List Entry := [(3588680,[0x4131d4430d2823bfc804e7f60dc8a160093a528631120a7081d0f90a488b12912964c89ced20894a140a1d5816,0xa80b11b50828562188450590d03a]),(3850824,[0x14340020fec3492825e7e60a150a04ea6b102f5af477254650679834a96221091881076d33941023afa42918e850d6865a,0x4cb0a01e4af5212262536094b0152f32091929207d3d5a898900c88a0894a4822bbe4208a9880c065a34483d40a2a65a8024a12a,0x5a8e902148d0c162231090ca4ad63e14105fbb08639201004809bdd526418206237e80c44a214a0efda9521579f66a,0x448498a8909048856f445140892508dd8010c2814a0200a2568bb69d39228572a1a10a04707a6b285417ffab441089a445896,0xa1625f62513e1e101523214c3d1a172449aab514c609d02548a8462a]),(2098760,[0xe039d64538932]),(2360904,[0x42a87b0a91172]),(2885192,[0x48802c8b08208a32]),(3671624,[0x10910a1c844912482b4a46da02f4042929148027b34aa0eb7e4048d033a04a0a805904010e7b807185028192b26129031fb5ce,0x4308851ce8a021019e0e94e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g426p : ∀ e ∈ g426, valid e = true := G g426
abbrev g432 : List Entry := [(2131528,[0xb53730322172]),(2393672,[0x5005b23d984a1d2a]),(2917960,[0x1400152744501befa856]),(3704392,[0x184030489043eb0d41031120fe943100466b086b889a0e5ad6046973352293f918502844844f65e988c24048153f5ea049c72144c7e84a91205152,0x2088018174e54b0d44805663621102]),(2197064,[0x120c145a]),(2459208,[0x911347aed312b6])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g432p : ∀ e ∈ g432, valid e = true := G g432
abbrev g438 : List Entry := [(2983496,[0x2219052a6]),(3769928,[0x83661ac144500e939028803ca6ca44998582456a0209ea1515290884977a4308a1416063045000827b0d9001f67469140236ff568101442,0x54418a3a95b401e01ab6]),(2262600,[0x2401f20d410c1e01a88487fcee94280159f6321c942a084ef9180292390a5942b182a4130775689214c3854a1080852304ea00f6ba32397e402,0x40989d3070910896004e802]),(2524744,[0x20046874b450245034c4b9208008e2d23108b8c224a0d2413a0e2419f43a65460c204eab449421524b521364d0222c4248567ddc82872,0x102264f20a4a09c82f3f46112]),(3049032,[0x5404149828231084cac4d9b0ba1b410675260200402f48520a29eaa2dbf1610828037f6b9c4580123be0bd0b1240830892804805bdf901504190d12,0x9022a1a412a5c254642]),(3573320,[0x2341c682a1b2466c67a28504250af1a8728a112942088c600cc7a16942aa0a6240055ed449101007228388680b341435059bf206,0x4542641102021024246])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g438p : ∀ e ∈ g438, valid e = true := G g438
abbrev g444 : List Entry := [(3835464,[0x820cf4867aa51875d12240c91af6a0b1180a00a7ba8848039e7422228e610a04a13a308ac83bf219c682026b3d0cf209f8ec154074cf0808821867a32,0x4201709ae6a0c720548104308ff667ac708602a2942240a93e844035a6a1d101073a8264ad2958d8904680298f474c07663d08de45090f567a2494c08c48c6,0x18a8248d599d5b480cbce91aa1124c2b6a2a024850173acd094246214f806cbec528349401505a608408ba16d04530a0851c0c19ad280270cd5a,0x90a6a20097e74a422c2518908b0d55855569b2c0491a4dca054406034865adac1c8c24a12088c96223aa4490a3f0d1039240680c1141a,0x20739fa929022a7b449282d7ddd521403186f208c44a1d240325db094184844628a0a005dcec3a]),(2102856,[0x2a020c152730084a]),(2365000,[0x2b102226]),(2889288,[0x5183ba129122]),(3675720,[0x281b5794128206895253148748a02224404190c0bbde94a4294e9062122ff34f448c910a88580a30053ad61688308df54ac11a,0x42bdad12e029ff04351c8dcb4284a]),(2135624,[0x11005d55a70c01e25f4f6])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g444p : ∀ e ∈ g444, valid e = true := G g444
abbrev g450 : List Entry := [(2397768,[0x114042851140a]),(2922056,[0x8c23111a]),(3708488,[0x44a197b28495e0ba40bd084450aa626010214a48863aa2a42b08f9d824480ddfd3a238d0890a2080bf3f04182146a,0x545877c82383c8c42161043e2e462]),(2201160,[0x20feff60c30450ba1a]),(2463304,[0x50681963120c8082a]),(2987592,[0x800c41a832206])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g450p : ∀ e ∈ g450, valid e = true := G g450
abbrev g456 : List Entry := [(3774024,[0x2482654a153081bb57930c28450838e9c920024f34884492934010a32280907925841c4a408a2a2545453880221bb15101a48f420822d3a2a40859a8108622,0x14188f909511011f5a824214a4822]),(2266696,[0x1139d34240b93a264a07b57002a4e88510ac0bb51284bbe822400f0ba532c07f94011a50b0b11224cb18a10a28a14242261282a93a,0x89fa664a3aa42b37642500f2cfa4a]),(2528840,[0x8a4c92b881bcf429285008898698401999c8d78e15146409f53d3d1085040250d1129282060243dbb40a3a284a21a20832,0x14321013823a322c125680d3ed32]),(3053128,[0x30b0308165be858425043875254e4b1988a067734ca80c59d2aa28043d3a31235417b980291b4c40063bd030d79d16ac8049ae42ac4486ed59219e,0x633fa130d1df40d2500414d140a]),(3577416,[0x54669483956f51ca916d0475e605034213a004504602a44a512d1061414e52e46aa283247ad2e0aa80241f4224a6b1241a7e9d12,0xbbbc209312070fa3d8152452]),(3839560,[0x2a12b0080ceb0144a04a1ef51640a91f42a0808a94d84a80b96eac6cd700675d4426185046f88a4024147ba2114146a708061dfb85244a0251e033d4122e70fa0a,0x80465e9ca8e5e8a894045000cb3a5751224bd0dc851081de5d712140435f084220671f5102b96b5100420e844923d9328901ba7582325851c9736011c3a42,0x12108ca965023101f67d012980682416a5484940a21a1e942aa004a97b00b43713f93a12031011a7a14512341db405234b52a8139da201312826,0x8912c9afa2c458020884d16a01282383a815089a09dd29086211969252c01541a44500654698c0dd5cc26200572e8461cf3c8049390053fec12,0x228a9451501a90040ed5a3112397e42c8c5493a3f9428e01cd76630894788063f6c26])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g456p : ∀ e ∈ g456, valid e = true := G g456
abbrev g462 : List Entry := [(2111048,[0x3a064c76]),(2373192,[0x8065ce63101298d32]),(2897480,[0x1800bfba22800d08e44a]),(3683912,[0x44a5b4469200229763540871a245021110c257241884919b488844402305034417139a1a914a0c5752080928e924828a0c1274999a8b6,0x18a1318a02108c17401607a3a]),(2143816,[0x80950f235998e]),(2405960,[0x83d21cc25067be63a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g462p : ∀ e ∈ g462, valid e = true := G g462
abbrev g468 : List Entry := [(2930248,[0xc241190004d9fd0f6]),(3716680,[0x10a20225049620a46a9410a4a48d4044e72113bbf2212213349243253dcec31007ecc21e8843bd841d4206783685941183f0e00f63d402,0x900d08d14091190206a010d340a172]),(2209352,[0x220648316dd02]),(2471496,[0x904c501704f612]),(2995784,[0x3a13ca0d2e17d7a]),(3782216,[0x1262842081919a84a8212f4e43224a5a6f4551084448b04231a14a8602225294142463b215f22600c80325dd012c0d105e97505292c1d741a61800e4bc85e,0x111a0fe20ad28ca0288027a4d02453fa10a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g468p : ∀ e ∈ g468, valid e = true := G g468
abbrev g474 : List Entry := [(2274888,[0x128348408c09899085012c118a1b1800ddba62018835028894625291420d3c7986d501207993a620567d02547280419d200958f4c5446,0x941250e84418875d20942]),(2537032,[0x930da0a18904ddf42c329fa644a910c0854060aa2d4364a984288213494aa0160746cc4013e0d00428f4c28207a6653d3a202376a44049f7281a,0xa90a04a1fe9084286a42a]),(3061320,[0x4150b20a0c30c17250081520590352a502521950c1d06bac3094060dafa34a4562614049e472490a8010a5b1108225165619d4001cfb44829cf63a,0x5d0c08cc088102820486a86d0a]),(3585608,[0x2c29049020923c659d844460a04e503001c1e6842815a86cd7914faac25d392848112341c89404421dbca34a8c856a048043a9b0124196e8a32,0x5190474a099221015476]),(3847752,[0x12060c24c25ca8616150434bd7b15289198230b51602a21ea10ea92142d2180852a062dd6045233d10600882684469e8d8a08c18246,0xa05f0e450918017ba3448820ab801107608c54247e96a12019343b548001d8dd3092fd6050820258eeac903de6fd03340140638f5ed21604a92220d0d7914c1302dc1a,0x1126ee45880c719c89722812a2822a096f720d2b24ee0a0a52902b0a160881020032674621e99d2239e720a084803d1e952522021692f1400433ad2a,0x900c68e5890846419e5a1608a41124ea444506056ee50e488963d823204e4cb6a08017f3ea558914979cf20dc208659bf3040ae7a8722262912,0x5210a087a243b2c068c1424c00738d422300a8138fc82a58210ada8218a4a]),(2115144,[0x29091208422a28c5848d4b40b84209722450254348104280bf8b91a910a0c257f4271539d479957697d0250801d092802169d5a,0x1f6f228415c6d292e50a49049822])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g474p : ∀ e ∈ g474, valid e = true := G g474
abbrev g480 : List Entry := [(2377288,[0x40020cebcc2cd3ba249bdd4bd0410ba449585dbca1690162be90140098dda04c74142387639182dd13081d31c84892086ab2da2814740c882812,0x489c510e10075fb9108a091a]),(2901576,[0x503ebbd422217a2488144011974a92328084b181fdeb508442c0928ba56f414c1162d0c5fd334a403221a82c610c2489741c470d2a,0xc12a428950d552a53006]),(3163720,[0x2807fec204206d0610841049c4c82a3853a5481d747467a0776c008c3a249542871118a108b081f6b280309430aa1361221cf68224410a042815a,0xc4676af205454c1528159190423650200915d02]),(3688008,[0x8620c521501004a1d0404f5eca1a440810c208c0c204889143121451a9021e8f4a9420cc41a84708a908c145a,0x41387fac2610292c1431415a24102822b42010025288b05af514742110110a00042cd0221037e5cd21103349b51a8c22b508a43a,0x10820cb7841420a1a950d50274da53d163762250549505f9334a8860add1524801775d20c1415c612001c3384153ed7805fd746622481e21942144aa00a75d18815b34642,0x19a26428012169acd43d422221821442e186361a90922612d4b8bda252406772685c8434e4088409290a10a51118addc8622,0x14a0b9b091a8407f63d0551f90d840129c4c4911250cf301c20d4424a20a7fd6a2040407b685e]),(2147912,[0x841ab50b755a250a529cc9128241e8dd3f20a012749001fdfd0b32189a0b643614146150524eb79e41a4cdca0a294f849d8a842222972,0x2461930a19ca449102]),(2410056,[0x410b2048fb50895822282b42193a50a093143662081422889452a2c241b18305201f43a15a3f0b0070bd9887ddc20a4089978d0a4b0ee912,0xc0411152f0131fa0347b17a1282296])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g480p : ∀ e ∈ g480, valid e = true := G g480
abbrev g486 : List Entry := [(2934344,[0x3008f7c20404148e4080a085409089420983ea3020f39f91a860c2914140480088615309209248fb0c9028143310846108680192862117a,0xa2869840a605009808507a0a]),(3196488,[0x8c515cb5da50812a9d8db6a12114242b25501223bdcd6308ec0c18010fad41240107f648842c61ffb4e640414351ea2f90c2010c2d22101575d8e278cd12,0x2850e30d1aa638c9ac39962]),(3720776,[0x30241eb1c05ba3a3481087a610a88ade84793e480d88203c9684c0efa2648d2e49208b18c4a20687ea1a20347fb1a215a,0x954a80090a22919817285994e402194099824826468224ffe94c0d18404c48348f17428114eaeeb086a21120911814118451211241b05a,0x58d7502f0e852884c24bf4a19525790ba9280301f61988f5c946520b087221c13ec65891a4305042404f5d6a984aa4632480113751e54d056,0x24295929129505434208b00a81557994d3122549588122804081416022fa6a2d2497108940b026a124a46c0d3a,0x146a0748286481cc9a8348470761a823e7ea9325958b0ab5a1450041ee9480d3fa816]),(2213448,[0x1020251103a2cb3c9594432422528452be8ea0534160b5d54140d028e0c201ddb21621804e35843484289420310691215606021f217340bf57ec32,0x550c41e6481921fb80c09e8c332f642]),(2475592,[0x10922c6fbf454a44115a2314512b18d46e9fa1461df404a36dbb508489590808198e822414eb631251510690d28088a15a,0xaa241588211308c1d2884aa403a06]),(2999880,[0x508c807d4184a8c396ada628a2ac80804f9b6a8c2751851c504527e82a4a10451989314b552a85e8ea901084a9282b1102,0x28a20e93ce9448cf48204234476112])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g486p : ∀ e ∈ g486, valid e = true := G g486
abbrev g492 : List Entry := [(3262024,[0xc80a14da112ec9d41342e4e42c107f22a0a980834d4081025443144a2869614521b3908120293fb0147405290841024498bd3b4aa4842,0x290b21089920f8dc2004916e]),(3786312,[0x1215282086624500604e8d0509fa67850508d6806dbe86960761a8949d10a088cb8401949402c87a817c4b00f4228430c690335671eb2d62,0x4e447cce4895117b4801093d29215bb4242246bc9186445258102672e1004c2ac7a4c04980f5e90c1f0421240921609a2841411422,0x839d2790078846a12ee7a61a1f02a065004608461210146fd40a10181c469500351da248999425120148c81941d4854902a12,0x441094468a1810b34cd4a0973e741241782036203c1ea08212008869af2429083a3a005905489b59b204296012579225000812d601007d6d7310a4d7820011d3612,0x49042a2f63a081a301ec05450990c013c5b4252511182440dd24cc9eac04d4ec432122]),(2246216,[0x12a9090432aeed050d9e9976431842dc4508c5004941073e21868818ccec3950c8422990416cbb200e64003f37ab4854f0e6ba8c7d1284e,0x379eb0130203c1e3916ab1e90a]),(2508360,[0x23bed88a111a2402567411242c2a4c68629531caf504238c5d609224681c92d232103b3b834490903281b447404802017404413bbd095416,0x8448834001a43a33210bc882172]),(3032648,[0x1365c2185010fde42a420cc3a010038ee85cd058222b449430a16293130d2848e4202c274819442e951007ce5b1151402f45a0482986810a4648e402,0x8960c006c0f5ed53d942422]),(3294792,[0x4c60805e2dcca650191e1a65401cc1c20098210944a1b790295190b35d59850929498828ebe852078cb900f40e17a0590211201891ce1b0bb00226132,0x94831248050327cd1398a2052adf58e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g492p : ∀ e ∈ g492, valid e = true := G g492
abbrev g498 : List Entry := [(3819080,[0x5400fa3c842653f28551d1085221804238ba288ca17cbad8aa244a73564003084d824d056806d06a1dc80285f4c910a227ea0c544a59401d6fa0a,0x22f51a4444b110943244e88aa112824317f25240b18a2080b23a4495fc8a012802f05d1d11a0e82aa11b11511462,0x9093ff3a1140430a3b30a001529ad740579e92234450888870a8a0b8a948428e41809182518622842a11398a03012,0x27ff24164a920957d4008990c196ca160525042ddd28812014810ace411520124c5128b78a31a5412890a32447c744d05026,0x21131f46c94410b114293e92e80843090601fc4ea1942affe8032109da0aa1e46b11292ef8b052]),(2278984,[0x1039f364b2309911048c27d1246908011875c42ef8f21e880085dd30461ea2a68248a503c1d3428a151d4902ca94614f4ac0a549fa1a,0x41598ec282e101fe5421200ce3e8ac5040c42041140402ec0bd12054cd411b88894a864280896e84d039949c8444c11226228ecb45009410a,0x202580411240f09c01357a5298946a22504481956ba76498705022d1a940c75e542548d2ee8a114802e6ea054808800cebc864ac118b2fc5ab6,0x20581e9e92068846002e0dac5405b668dfd026cb758c8184541281149530892091151120a1b20100aaf1f40b08071a6e84928280a2c0c65010a7d42,0x209b4d104404f7d40b51040d248111bfd620826103e481da5f904e50424ce4411300878d0912a3a]),(2541128,[0x4680b3c9646a094a4228a498eed071101df5b5e9484281042814aa658c1c6a012b6ad8e20d27726650b051ce8117a49050ec56ef256,0x1a0a72a31ee5d0912850ce61424080b110a09128200c5fba268749526264bccedf40248b9e6140a0cf91458a4802b96a0c654b6,0x600388721092d4908a20b0a7c50037cea5100f53d198422208286a1598d8a280d8d741459a688d4283ab4a161a2d1041c2ee99282213f3e44826,0x10842824948d43d6f801b0352a0bc6d32d0a608a111084b0e5b1398ca3bc0c1019588f225207dd688930925a392c52414a97d298887f58535e4f282a,0x2008c3d90311222800e7de40450515506c0fc8013044c77b31a2084ce605e37d45a1131d45862]),(3065416,[0x828432848830a2a25060ad456e5019806c02035746c76f7a2aa4e9083ba02ca0a292157b81078849069071aba58376e4521282848a1800eb7d8c6,0x649410207342c90a819e0f2852a98116110a9888a1ac62228417bce8290129397342b11d9a2580410040a1489d204606a11911ca5cf446,0x4040a253d1200c63ec02e82a22801073a831192860a8c10012bfc8648c3174a1b201a69d212c919e0da89245023545a24922b1c7402c22280a9bd15b2226,0x146f38ea05ea8b08cc530717bb409210310c8e8aa942284c528805ffea3d070ee8a5941a0fbd0988304c5048d30010475aa408c4274c24243721cd0f6,0x26840911003b6e8121774655210ac1432144da2125cd44816768e08122]),(3327560,[0x824c3060681f6b14411009fdd01ac261231c7fc03551a364942350fa4cd22894030809203b8a6212600c45450891112345062a98a0f45682168d8d02,0x2e1020497a0801a1372051bcba10a855ed968c5b900d73ffa9000b99b30c07f88c51040bf4d6a4a01a04734dfa6391a006229808a26d7225aec76,0x144801faf4e540125b68542cab0042ee989961356e4077c5a45274132e85c45c54f4a292ca046024428472d75a41b6fa62683194ae6414094344761290c671d42a,0x28010b601c305a22513a04c4a50b16a02f2ea5248976f4d0a88a051840543495f4756ac0a98ed296140a119132,0x1013df444d12391213198e98888810856091180a9cc24941aa084aa00efce9ed08a442]),(3589704,[0x1113419a88856a80acbe8ed433128308c8124268139082828b450a3984495092804091c14095c6d212c49439053884632,0x152084d9bd092b1fea10389f45708a33205148e92c7f4e44a5a0117b9040c58194080482d5a402b9ec15a04414f115a848880c9d9d219422,0x43827902492d6484a908a000c07a02942b9509a00559f60de23a045886200b41ea04626ec2564430600821a8118a1a20545eb840812,0x2510c09a6e992610252df00531ec4b924314027b360221a0a90bd510567c84a3383ab73008759b2894b621d09803daf42754f518077281439d2b91ce,0x88b02212b23eed50c141241b2850158343d150bf0d42a1fe1d0950a1a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g498p : ∀ e ∈ g498, valid e = true := G g498
abbrev g504 : List Entry := [(3851848,[0x85a85a2680402f20ed210914490495221a01677e80d2742528294c0370022b698c204961434c1483480217748688f07fe50c460164742401d3cd42,0xa07c479482050692932224e84524aa224856a260a509d04adeaa5312486a850087a1850ca0a08a218a44cdd412,0x1820701125c8a42182ee7728110ca9f4b44868a0a1a508da369510948511893123c686240fa3b31a4a40aa6160c9040a7eb51a94620411d42,0x298124854505503cbf84342c148a14b1143b2a2728d9400281828834a5aa68096fd122670d1335854762043881800ec0336026140868152,0x49c62a52114292a1234898a0a10234de9cb010050cf284a1164142012a84842428022bf40941c5a7a68452091813a02b1ee,0x42556992044232494107a95ec24402c39d50992e85a4502a13211bb5aa96f12208a2aa64a30ac4aaa3266003059ff60a,0xc8a8d2b61160a21142f80573d0953f912a]),(2097288,[0x4b010f44d5a30ac42]),(2359432,[0x1801283d616a8083a]),(2621576,[0x4a090a1247a4a]),(3670152,[0x44e96ced28292891cb0a1924c02c95b4c504012cc7211108cc5418428c3ad6e9130448a6218491b924130a679099aa6960844886,0x5144e0711450061081a7d1a1187f80d8bc896]),(2130056,[0x24400862])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g504p : ∀ e ∈ g504, valid e = true := G g504
abbrev g510 : List Entry := [(2392200,[0x8c662152]),(2654344,[0x1206d738020dbf0e680a]),(3702920,[0x9028ebc54885c2114c5117be451491110881951a54981a57cec5842b44c86240f906a50803bafd94f552550184a9a22462,0xc492448c8630c82982a]),(2162824,[0x54a12933a2a]),(2424968,[0x201077e45250912]),(2687112,[0x20e18f5847b2f4a3a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g510p : ∀ e ∈ g510, valid e = true := G g510
abbrev g516 : List Entry := [(3735688,[0xa0417392a488509885b543a91140848a4082889d86a791230d0111298955250958b67a8121fd38922a10301080594d8aa8600491e89093a,0x4008e9a8d683005368e958842b1c85450509d04a]),(2261128,[0x448611a1050e391e205c67a0f30606d272e274012d7a62bc9195a10e10d4943479ba8920a88d0b0e96ea0480cf4806221161434a00ffda411422,0x120404487b66f50088a004b00e]),(2523272,[0x1459a830439668609025a00a38e968840890208087003605d5e25c3c510e8688654f5000232ebc4568804ed70c1820d64d92a403d38f67061601d4830540cdad6a,0x1009e1d1a5048c1250a1a00a82ca87d62]),(2785416,[0x71935086245c9106a1f3402a0d4a041c3eb07505035469d5fd45154d76da8140813ce80822312010e1041176ad2401144542826293a,0x9061588107634120232b7610a808f3c0044df8e]),(3571848,[0x160a2a4488c36884313e9585008e577522670c16894898a43700537e801828b52448b7ed98222f44aa40214751e8850421442,0x1393d22c8a003c7ba244b92441031d45a]),(3833992,[0x1132d740a1d23143441131d90022b741106f2d88940404648830af08282180313744115292468206631246935da82d7410552672,0x1081e1756a9454228350099bd86865ad47a4f1c8a8280250a86d31d3ca742896227fa224850991131569e75db5f2824910c211639000dc1d0a680317fa752236,0x1034f798623090849e44f46641d3a4c0e7aed216301024462c288812c046e2d6a80843c85ec680cc79655a85de44614b5509dca50030458a6,0x10339bd8e5c6ea40319c44aa405855a42902310785d021a49194122862449fa420ac89e94d208017f748200bdcd2ba90a08a97361ec42,0x62407caa7415457a7ead2850c56812b42a82aa370ea15ea0598fea5aa017495d022102983b46a8482a22025661072862dd10a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g516p : ∀ e ∈ g516, valid e = true := G g516
abbrev g522 : List Entry := [(2101384,[0x113920862]),(2363528,[0x96a86010a43d1a]),(2625672,[0x4605526de]),(3674248,[0x360055a8622084888810217e41c801c77632250060067974cc481089245b30ffd9271e95a080328480ccd1d2111258e460522350a9640090104f4216a,0x260a20401bec65151af4286a8a2a]),(2134152,[0x2f340150ecd02a]),(2396296,[0x285bc01529b3d2001b81d6be])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g522p : ∀ e ∈ g522, valid e = true := G g522
abbrev g528 : List Entry := [(2658440,[0xc4816908632]),(3707016,[0x86251248df23d2435022838e10268ffc7a1262a0e95d82551dbab420822a8941a32a5c1e32ce422040c67629a75ea41553a9a910089812,0x210d9384199001bffb82a48f3456314836086]),(2166920,[0x31224314e]),(2429064,[0x10283dc8a2a10a]),(2691208,[0xd29dd2082490900750c3602]),(3739784,[0x4a0894a7d80921620101eb912a850640ad3e8184485282480ce01d735858115052709ac0049ad0088025ecd200cc03581a30884c89469192440402841d12,0x2c0e423544804c22352b1321132])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g528p : ∀ e ∈ g528, valid e = true := G g528
abbrev g534 : List Entry := [(2265224,[0x8ccf494b02246490983ce3820cd10a48a5ff489571418eea005e23a39406d3dd42532c92763da846425734504a42cc054ca1dd241a,0xd004eb3d1449412501f61f6d241a]),(2527368,[0x508c7485ca7840d24004a63e184027179bc450a1146acba52280976fb0908522288d96cc212426a8d2a62504a2147421809ceb7525635a0533e506906408d1a,0x20813937f5020c91c00cf4e895014e78408a3a]),(2789512,[0x2803ea5f46067bc846a3373b2494034841337a12238b94331007f86d391ce3f42aa20070ec907304ebf50c88044107221e7bce504828210a528d1121446,0x5800542d184008bd9050354863d942c62]),(3575944,[0x44b07cc140805613d94a063874660644b610949090629340d2442c9234209ea0d482e6324c003056d61250452d20ae368c0205ffbc866a4a281412,0x2968885ca96508c76]),(3838088,[0x3047ca0a3594003067d149830e16d90a807f7e8821242f24448800857d624aaca0c203426d80c9075776501087930a1379224d16040e6b062006f1b612,0x10509440332ba9498c34a5e9bd9f409222b494155cc1086169527d629006c3d461288950808ad37a34e308c22018a796034a82ed56a0892412,0x21f5d430942281450947a21a14b1d3d16d3c81400940297b448840b10c732589057da7a3ba4009316a3c42007156a0d1246f90124bac325492a00be8d8409944242b2d67942,0x548c62842123ce136102083000636d523fee024aeb1409bbf4d521a9c6750ea85f2c876158970756002e086b1084a28a112012767d52104187228449512b12aa8a02,0xb413305ae3642520c84008bfa8e68bdce8a20a69911c1c027d750c4480254868d1100a4c3a7261142a]),(2105480,[0x92502408fdc00518d02])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g534p : ∀ e ∈ g534, valid e = true := G g534
abbrev g540 : List Entry := [(2367624,[0x5140c342062a]),(2629768,[0x292451059dbd8a6]),(3678344,[0xa00eb8e4533044c895fe9a8f24128e90bebba13041254304a070440684941a1295120d21309918c25816208777494242bf90155850080f47a16,0x30a98140894444061e3d0091bf29a66]),(2138248,[0x48060508051af3086]),(2400392,[0x20011fba42800d6bd0a]),(2662536,[0xe0424082a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g540p : ∀ e ∈ g540, valid e = true := G g540
abbrev g546 : List Entry := [(3711112,[0x22c1285684f90c04a21398b0e84a83d4f50130006f9d435000c079150ebecc34e312690b08215085a83b5ef228e8800aab748c8c4ba62214a,0x244485340e8142296]),(2171016,[0x28a8a3344246]),(2433160,[0x70653422806]),(2695304,[0x61410b4908912]),(3743880,[0x205f85d461214c501218234ae1141bf30f3d216fa752560d304183344141ed46a208b02709880395f4b44417b18c01d3faa46149509449993a86,0x2146b48505b28020e5e845426]),(2269320,[0x1249020117f2c1284140a2560b0a6a8520127a1240e958015535fa03fca90698468890080c9d6920dd05e7d02a5068a3cb0c941628bae,0x51410c73a501c2fff5e44922])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g546p : ∀ e ∈ g546, valid e = true := G g546
abbrev g552 : List Entry := [(2531464,[0x300051ce8c10958e1472a1a44310a406a6f4663ae1b251203e7d752a42a928844c832248c44d5bd11a30418b071b0822462a08542232d2a,0x101f5a30912a5d00008f5a1263a]),(2793608,[0x84cfde50c5a021828c200fef5c0aef185d8bea39d8165b6224810554070ed3b09f7a870a1491048ff3b0262a6a181041a28cd51111a919aa50510e,0x6043ab1e6815120680c7ae5a485a77a16]),(3580040,[0x4a9084828042512672e83a683a48e3ae72108990fdac211122283a1241e4a4d22204a7c2009841daea691882af33283a4047076b0249261aa018bfa828a0a0a4500862,0x241003d282250900884448bb2b2172]),(3842184,[0x14442c0c910812400403ba34d0552f107ed960274a1223222844cd0c75bd96c4340b90a024140afa9a8bdda2848049511146a302e01337602,0x4376f001087a418a7916154b07118c8a006e9d428041aaa21583442887245dc9da274c10ce2ecd31453102040bc1600165bd241bf8d4b14260a422402,0x886690d0e86a844ea207289751288cde40388b40c7b9628e1064157906f6a0680d2404146fd6118a043182280156b45e8854a72b5101241d39a0008e9b2c628a1a,0x80710d28a1201b987d88a822861473551531d0108a40f209f7d1162e8628028e6c648240d52148b1e9bc0328b51088888428364a43114256,0x10a122c90534fa2221290a3b60efaf74865001bbac102a4eca10e4e108a2d1347d600442cef9a2206]),(2113672,[0xa1221294330b9bb252418366954a244a2292816b7dd1290a3003cc9c102aa808431d62a122e2524bc804922242fcf306a,0x90add7bd94d4232d484694149b7c5e]),(2375816,[0x12200135b080920a190d1ad41842203a3431375006810a3045a3050913b12021774a190317e8d112889c81f23d1108490a48020efa16b0483c26a11a6802,0xc41d1085911a80195bd6a4e80a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g552p : ∀ e ∈ g552, valid e = true := G g552
abbrev g558 : List Entry := [(2637960,[0x20200408785a2644662940e88f685188f809a4e40141831d2a30b10d250514201f5574e444982159c0039d688838aba1a9061329124051ee463147a8c1a256,0x34b6c00beaec921aeae889427103094e50c6]),(3162248,[0x1041cb674564290e968001463444023a17bc82acbd0e30a15201b4a3632e8e00b0df4495584545139049114ce7e94220c08d0ab2d29850445749852442c0484fa3672,0x1008f76d202f400b96f4f6d04a3940234fa1a]),(3686536,[0x109241054408798085a22d240a1288e81909c5d16b3d0dd294b51400406bd50455d6074e94c46c20de98d02906196a306bd7b482a,0x1214899240124ba4151c8538435281863d2a428863090910902225189011ac1f235c22031390a1285025d0419b742623bf80208ec464844a0a,0x121200820a0484267e906a212478ba17a1241817b0a52e42049ef88a504308cba5d2592143da4120689059418a1b2623120a6,0x898a480465fa2a250a082240a4400497d0a88226042c498cbbb7083a24428500817fb419120a9b749489121e9c855901c99a36311276ae861e0ba296,0xa18aa827c8d452a854509e490a2a86032221301003dc5d60ea8930d29ae23a6a]),(2146440,[0xa1a1ca3ea83b0a62a2678b9c8f0b1b9081a848a0641fbaec14800c07ab282f2aea0d508261b000812901490e611580d03515910afd025091ae7d890c942462,0x15834801086d80c23bf4864a682402]),(2408584,[0x12869d483440be17e8048500f95ec4491198d227483ce35c389ec5225295dc2814696342b3df44242614624cb3be4a5b240941005f4d3a,0x5450b1850288a060f93d1913ae902]),(2670728,[0x283242010fad14a52275c1721444b51081a2de812115ed3218015503a6a8c08528181418c4c10b485245214cc4c5462c2083aa58ac79b902062a,0x490cc40013df4aaa01968c0293f500e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g558p : ∀ e ∈ g558, valid e = true := G g558
abbrev g564 : List Entry := [(3195016,[0x84488801addb44c4e92865e41517840999008faca0088a15425351c8be008ace9c74147422804aad422a5c8448b4a0b52b0e100f0bec52,0x4004e3ec4108466da16a2161824820114d12]),(3719304,[0xc802fc9f50e4480114233520f21110025fb443be72940802dacf4e210607cb0349578b485120248f4086248408923aa658feb5088ac22c122008e2ec5266a,0x12afa5245e92148786a3c44848b48441421206ea0194b74ca8494a30470483a485223482d27209028b87c204e211f39a852801854d4a,0x84ebf48c48ed0a0eca7fa046a268d21090948437aedd8b522ec2dd312285420daaf0a83050c62036ff4441c3b602237a1266ca00c226e42010c86,0x2828296c28a0a460208b1c2168aa9a3240daba34844de8e108cd42198a5120a4a2806d86688815ce3084a08125185081940a646e981006aad42,0x14228b18881d4e8122283a028a04027ddf4451453d407879a32260c7ef7417842334906e77a826]),(2179208,[0xa444e9a05169846622fd4a22dc350abe641b9c1e9a1141b28a585020444a90c18231d0d3fec312402405267426160b444906a4a,0x8a3084a1b230005e56a14b402]),(2441352,[0x290410cd47ed749c91ddabd8a8869d2e4a5150811848b022a0a46c3d4b281040418c48b1115da820611a551c9002777a44815cc234801471a06,0x480e5be8a104987759121941a78e5084cd6c863a]),(2703496,[0x2910a824dada049822c7a44c8a02fd1dcd9d46e423a3c6cd86a22295590a2d48bd5d7a10433098188b0b50e17ca0c42c476a150b1cd503928622,0x10e7fba304100bf676321011c308118102ba40a]),(3227784,[0x910ae2d1aa02057001fa750ca849186f22800b08ea90248fa423011a7ed92e27dda44a6e900672d47a5196c10ad0a85cc4845621928029aba7250912,0x2488940397ad88e44abd86500a65d62])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g564p : ∀ e ∈ g564, valid e = true := G g564
abbrev g570 : List Entry := [(3752072,[0x8829083ed990988318746d403eedec372a0a84a244889a0250830ba444b0842ef1e8420384f001f6ead8a14249600d6250cf28a90e61861a072862,0x1818a8350e24089126288812482128307b505084948928eb10e9444cb43040224c880841d047d9452301f210a80e,0x400b93f41144081a6280a506b8914030c7470c07f91eba35488054b3a0628080d2199aa28a724ddf0114ba20a126dfbb05960400810d8ca264aa7288a5b74094012a12,0x92220022e5b31111954041508270bf446408a83512c83d82f26257342872a3a8bba8124038193ff80ff28228a2301925612c208850692825091a,0x254285016a9842d08006e0ea0a410561d2294c4bda6285c54918058cf2351084c840c7ac9052]),(2244744,[0x1464292a1790aa26d1ce63540a63843d256112144520841114012c1084812940aa57f274a080348727442140a6bff4d440049ce50292208622,0x230bbd6e85202e4f54890567abc8720456d3a]),(2506888,[0x341315451908b16308b52608983f23924c3088d90050746dae01b03448440039669118349d9846801eb74a845246dfbfab2a3a,0x5022422422968a0ff1a080c11a]),(2769032,[0xd64e84f40ac2bf4e4951448528309008bdd0588c61a04ac612c82008fdd4244b024b0d480466eb06813208138a75c851800483737500bffe422,0x5148900b34d0a2c4b922944a073585a]),(3293320,[0x520040bdd1d0324077e1e43098b1a286dc8a12f20985b65a30b457b5a941202b358a58404722f611112b52834418fdf52f3ece430008335e197b9cc36,0xa60f03774518a0a0aa261bd003810a]),(3817608,[0x40537e84250120d1e819a04a0021e7d1153d6c2bb1d481e467a3a2d61b01040575f40280806d076114c10b24fea283ba889128a21b98b7a86540100ef4e11458062b374284892806,0x1159883a03ca113a0104144b3581010e3d134f181ecee8e52349122202e40ebd104138aed4192814a24118ec8852401f67404a5b082280505117d42a,0x28885848308929007d09f4c508908a2d428e230bff4fd124928a54c090f0b9000d64d2a448424432cc053ad28e8c526298890c1504509486,0x24221000ab3d41a8c12612a82929704508a3d2adbc03c57a4a8844a4215880686f51691171102dab3212b219a6e802ad723945751742243e55fa02,0x192c42272903a7551dc47bbcd984995101267da1108a5d22830f25b1426])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g570p : ∀ e ∈ g570, valid e = true := G g570
abbrev g576 : List Entry := [(2277512,[0x10572cb012a14216200428d60c2547427628925442607d28848063f6cb4c85a2583ca14c5001814c300122f63005f8e698612a2230348bd6303b957a3a,0x619e94188e5205050b51b000554d4b248348a0892301340dd2088465eada1e8c2120568200114b502a40941ce618438854cef4243f5e8488470a0a,0x8989071c01bd9b2554d28231d1132502460c5b21846a880288778a0891138845ea943a947a8360a689130d0e1b914a602,0x505ac3216171fe018d4d3390189ae28489934388d034228307f1b41154f4ab098394ff52929084025a3480b08ac2188015c1a048a416b8eb81c886,0x21e872c28a8287a9c26b900912a2485245a8b9be01f51cb8963f0087a6a545e27b189462]),(2539656,[0x22a56f444a0c375837f0f2212044c050c11155565699202958f450501488e14948c3ffb5a244200461ea285df20404003e9f02006bfe95e2221180920828a32,0xa88d5050a0a96114cf4491a108b52c8d025d0108c44b108628e602091688a502366d340482169d12204eeeaca1e0f97a6521424089172,0x10db55ab64204517454e840960959410287a0942865054cb5425212b460429c89832e4068890b522864b001ea1ad4a0d128940aa28a62,0x51023de5ad489022485690d175d22234a00388b91a2403fd96c122230e9d01913150188c25222f8b4f2250c2d00cae67d5486f66d8a3ca291221472122,0x40eccfa24256b18019235e880fb86426500e38fd044a84ea084c990410022522d2b8c5400b47ec712281a]),(2801800,[0x2481542ba13a2c18c928f4800b37e94fc6507421fa56a62c7b2c15b56007426b0e02c334a884b7389a074519db4c8afe75610504a8a42211328634e4a22132,0x131435134395015e398e90e10bf3d1a3ae8c851c10bba9a9211868023001f674c5005747a864c2492861474bf7a251410b5052844e26882c8893a,0x50a45008332a320639152478004aaeaf4228b56885c1272c1890a0e8192344a8914aae8aa111c54ff1f43797a4827175eca2c088cc5240850a0812,0x2a2a01c08f79d7b30c0049eb508cbd49841774f224a446cf1a80230e6001b9b4092033f50aa00b0ae46a41f0ed6b00c9ee10654410012a5a2682118082a,0x735e6610801c2129441c601d08800a35d1286b4e90062591f50e89c7b42909523044b0893a]),(3326088,[0x1d4bd08080251a809140a992445001127c8d140b46020a8801c09c5405ecfe7911240906f3c21cf4bc815e3489406774f5ce813d76818ee,0x896e500a891e9ed028826f87b0d4c75c50264c561018c36610e87fb04a4372d4e586280f9080801d00959a3280872550d000205e8450c84cad980222cfae,0x5809f77d8528286a40411348234612121043251d60e9423104a7f3bddf10805ea5a441ed750c950c94a14065088ca280230804616a,0x85dd1116111076bfb08a141c6a21250c8617408192092950c5ff45a00f5bfdc510e20027fecc3bc541de203404508922250221284ce,0x5027d179112820481619a912701b2a42d06da8e9108561050565021f1e0023f7e10284a6ab81fe]),(3588232,[0x204271d21410a82d14204b1b9128300b297251454603b2dc50482236f41ac422ac2a12603a321bbfd188c3aa030211a40d882501bfc0d226803900c502128407a61c20ce,0xa241290328683889d9443c187d255030902e46154e998a0a8307141022208006060951233e6820450d02357d008320fdb44812,0x1006b03421805b66c262130f7f9000257e81c610651c3582231548003867dba45061a41070304a2201c6dfa01102f9de9688161be9860216f21041bd0930901a2bfd5a,0x40763fab36e3b40d1001d7ba812280a444a05a908d6afe34716f080a48002cb3a212416348a256ded721e2f625e141d44182832a6a,0x244465001a7bc8521821413091c8849132601d23a0650fe8afcc5089100e35a2452472]),(3850376,[0x527f2128963d143f0108350244a6d41a2a83ca0c110c284390c9503a878c202c90eeb04585deeb90448884060b225dcf902f11309501a5c75e841088eb0812442,0x2291a81146101b5879809113a0c22178418019cfa2508a08a122426924d0328009a3820b722261047ee0052bd82c20800247741501a796ce4a91aaa2a30500111434cf2d3a,0xa0910f0751e2309242fb2fa0a205d06ad88d01400612b0803df8d440411275230dc434104a7b748820282514aa94e90469188aa1a0e514b25ecd88e,0x201104d023014d1e9594117920403c96c74c1258f466418ef90a0be48106150ca28683a086b204fb6bd241b9141b021ea043b000567ec33911002f67a2a600424e10f6,0x4504104529957199405450cf51084a2a0324d75c00879d09224794808699a3290a250492c21152bbee80496b0215ba421089ba80c243a,0x8a5a455158deea0d080785ea09075c75251088b52516250d0a37d14aa2c07b079a64922c010a48744289481408efec340df859fd388a42,0x24829102a442146930256])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g576p : ∀ e ∈ g576, valid e = true := G g576
abbrev g582 : List Entry := [(2097800,[0x1418208549c01af36122]),(2359944,[0xd00832962]),(2622088,[0x44bbc0241f496086d7466]),(3670664,[0xa0421792a363ead0321667d500084ac0820c58550939e6801412a3e9d1290e3c4112b44040a110560d47a2800793f60d48d28e8132800761d22,0xc8242b552118037fad0908d066a]),(2130568,[0x2806eaeae40d076]),(2392712,[0x588fc56a3c5d76c26])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g582p : ∀ e ∈ g582, valid e = true := G g582
abbrev g588 : List Entry := [(2654856,[0xa84c044d512b9d122]),(3703432,[0x88fdc800ef5f2193923e0032469959f3ebd06358a9fa462620c63ec0249099e140038eea11a085015593a224c220820c51b80098fb051dd6c21c4425550875ab1ea1093a,0x51007207a350a119d0388f76a188018ffd22]),(2163336,[0x914663ba82508a0a]),(2425480,[0x3029940a20b00573ec52]),(2687624,[0x842833844490ee]),(3736200,[0x87485d0988100b6186c82c7d6ac8815d61f46442cc34a2417925214b6314104cc08d42b920ba55a855007e8d1a628e277609451153fa7561054c76,0x2238373fb0841aa79142d4b040dac9b3528902ce43c204e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g588p : ∀ e ∈ g588, valid e = true := G g588
abbrev g594 : List Entry := [(2261640,[0x8a01a84e8976a030de28029f27b24084ce4803af76588850b622604ba8fe4392a156002f868d4421740202281240784212514f4cc649ba7d62521266cdd22,0x487640014274e283010221708a14986bc05a77581a]),(2523784,[0x68000857d394944040a3144a3d50422e24208227f7140a948125084a31033124048100440156bdbc8880ec73d40a58134694102b5961006,0x4a4084082228f74811143a]),(2785928,[0x11c0031cba18c10881327394ba2108004ebf58e6d2e9bb0994afdabc84420011f5b0483fa6507708a241fd6e90c0822e4451288907066b0409d2c51e47a,0x108e80a8846cb03d85181828001ba7ab6]),(3572360,[0x226133254504085bee4789442202492c106045149fdf90e84109ca08a432314505a202281147482f0ea047bf484aaea80d8063f722596089328942,0x8c2305e70b774744e87a902]),(3834504,[0x15d04126280c98d0694c74819228a518d904080a91a05204b5e40aaac13222849200209ec745e569884519869a7204a0942a213ce9029828d12,0x567023bea0b552007f9b5888212a488113203483bfd7106140242296294128a534834817c8a09e3c82204a201499d0c8107aa884a412,0xc1190b110118061074a2418397bfa11850f422127ad492028dcd40287ce6884558b005bb6ad2556c99c042ef8e03fca08a0990be88894f1144b598a2882c74bc20ea0ba0d52,0x424f5800eeda0218d1c007f9e8dc9628c17bcb0d4a0f43600bb36a94e002aa368151292a868104c22413df1d4228866d32d1321db3440925f208b320808331428ba622,0x212da3283148992868301d88395b85005114901de9b1a7542852850828680a408170801c770802]),(2101896,[0x18b4c92a6])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g594p : ∀ e ∈ g594, valid e = true := G g594
abbrev g600 : List Entry := [(2364040,[0x24308a2904a00a]),(2626184,[0x40a3e5dd4410400c67e50a6]),(3674760,[0x119fd91a01c8108310bf5069902005eeb51047ccc0030ef48911102998cc428b93a7610d0c1b55a8162200273f4420157b5497d5e2020260840f44cea0944e88314452a68edb11304a4a,0xb068294142d283098124a32]),(2134664,[0x6f11a4883081611b40e]),(2396808,[0x24bc467a]),(2658952,[0x1410985018b7800591d62])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g600p : ∀ e ∈ g600, valid e = true := G g600
abbrev g606 : List Entry := [(3707528,[0x1001c67e410411c1e4222084e9f396bd94310192123b821c9181e438f29700dd7761d114269186e224ca96283256a0c616b301ff3800907d5a1094b6,0x42184c59d34400894500a0a050e6]),(2167432,[0xa02f23f450b0000841ab6]),(2429576,[0x2464a4908e]),(2691720,[0x805be6e18202ede4206]),(3740296,[0x140718b449184294001f7750ec1094840a3988210fc13eb11089ca28014f4e8aa202486d2260052df4691858d5484403b51ea6048c21b3e81d1c2141a,0x20302ee10948115fa06a440241a137406]),(2265736,[0x90210c99b75aa0478ba8aca8a10807ea98c8332fe311df461244821132610c13a152c263b291841287a8a1a449142808a5a20becf60ca506e,0x46a9a55999d35223c113f56e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g606p : ∀ e ∈ g606, valid e = true := G g606
abbrev g612 : List Entry := [(2527880,[0x114b18113044a64bd52826dc8108c342341426483cc8a41122296848cf224d105a3be83728228c17a5a364a2cc5414010052250d222112,0x2904953f74866109218a2a63a]),(2790024,[0xa00123bd32a087bb8d3a112318461d2b08a84031f3ea548b124432f1cd5a4030c6a0d9120614143124004faf4a1287eba6d0b4805921d1501b8f54a8056839429082452,0x4c3584510880fa3fad22856]),(3576456,[0x4442964d86885024212463382a20b7bca948c22612867a2010bb800853b142cfea08197b170050eea0c420e4220afc57a645e1790e9125d3ec6b1000e377d48822f8baf6,0xb0006e0ebdc822b7d190a0e0c045d7f1a16]),(3838600,[0x91231f9081255f7ae42249210940167f50ec602b09f4362092a1a244484c4961116814400e71faa4a0d0044618c20106984152583a5098aa8428888a22,0x20af384192103244851712dd32214118c21001db7843d2801085d62881f7bd014922312291a84d43a89434a533003fe7658767eb5120e75abf5d96a5d3c836,0x629a0e304308544ace4000a49a00c002ca74e46801c0975b0021cf40c494260744f6a50204219916948c6d0044f9d190d1a6bd1633a64202ef7a508e89357c1d252c1410aa662,0x111420133795222310a00524e8c8911c83c30900165bd4a4ecd292854810aabc4002aebac0c0c002eef91e9020c5d28174142225000c95ab18c0e6e5e4522d02b0afa8350a35bd62,0x82228020406124542790caa9433221310c0a008431510a9200135b2821291a]),(2105992,[0x63bd1804218e822]),(2368136,[0x52cbe508212681a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g612p : ∀ e ∈ g612, valid e = true := G g612
abbrev g618 : List Entry := [(2630280,[0x28042e3f022508e]),(3678856,[0x110949944d781d4b082188707cb8b94153409efc9a84a25260f017735ca41229218e5074208506a03cdfb2548244300c310bd69ba84c470ae217b240910433064a,0x8808b7d7981304110859344a]),(2138760,[0x20a24ad28c2498ab3bb06e]),(2400904,[0x29a0a22216]),(2663048,[0x2844506201272f5ce]),(3711624,[0x906e3f2024042be914948c3e5650c44ca50529929a482749120405294d90c894118924334c088840938e92ca242848aa52,0x409ad920e0c0409699205ae5a742d87d42a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g618p : ∀ e ∈ g618, valid e = true := G g618
abbrev g624 : List Entry := [(2171528,[0x1142217b11413433d02]),(2433672,[0x140206c185cd12]),(2695816,[0x720272247d8c72802]),(3744392,[0x20a1634c996035a0cc2405dbc867325bfa08c5088d0648431e6608400408610962a0b6b27210d17e92e43021b90ea3d5cb51144944009133c81c51605d5a7698a962,0x12308b9885028a00292610048f3d0305a]),(2269832,[0xc02af3e4a92e83a4b0a13040441e90e4500415108ba203fc98fd08891258a040ae00299e8520114ba6904252445818072ee80a021187422130d2a,0x90ff95e42095ad0a911482ea14142]),(2531976,[0x12410c3079f4b54a014c0054ae8124251248902a1df99147a809bdd16a602a16a925290847153e89ca40a250422f44219a67d724bbd424290faef2122,0x100bf46a0228009f9f528804a0350a820662])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g624p : ∀ e ∈ g624, valid e = true := G g624
abbrev g630 : List Entry := [(2794120,[0x10c14012862e57801f86c220851d1b722489249d260f90afed549466466adcc0a904cbc4a8c100a3d820e46084080ffdb411403f466ac613a,0x10427505997f083aa2432104478b612]),(3580552,[0x48528c41049627a8a66260002c46a58935b31180551cd1248302a251af9eb042521cc8242865881dec87041301070d71d44a208002a0688606171e418ac4060a25456,0x2992aac02001b93a1261870e31436]),(3842696,[0x28913081f0d941d02044a842284a02a0bfba0108514a844222294681f89497100b52ba50a0093cbd149222488d4854222260a,0x10431224608a39084200155fc802c0087edc4a628be7821a489da276d804977a6128741128491eca001d374c8e51d5144c15269947230d0514261a,0x918a88e0579d1948451c811b235ac4a90a2810a5142a695c72100628bb0030125fb11230c220f7b5fcf28b842422a1008fdd82a902,0x5447269d6003106bd180149f90b0b6a4088b199e8088b05cc827700e316c052854aeda0414a003d4f4166790eba200fd3d15c2240bd53f4140288b92b112c3ba2849e8fea0a,0x1845649124c72826b7631184d59b1c20250196b2c0892008c265042673e414a40087ee8068929ae5d62]),(2114184,[0xc4e68c74a6140a5fba14b40a88b6bdea1112641855d1520c21e92c3e9745068a000b87e10111c1426282a861b1a5fa86422031bf486823be0e84940c241a210a,0xa504cfbb91204210bb70030d7f125466]),(2376328,[0x2403fbe962254e720d9a061423143548c94c2828051015ac3ab24187f4948015c5a44388b4a3b1202714f61956bb00175da44496c1ef43087044c910012875092582a,0x820a0290dae01808f446250e8681c91a]),(2638472,[0xa2240c50596ce81213cb6c9500303bd0d89455670b872700126b66ba5c45a959409a9240228589a7b0084121f90917a3ddb12809110a450ad1181000266820c20da73d432,0xc852a4428bbdc03e8f66804f7d32])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g630p : ∀ e ∈ g630, valid e = true := G g630
abbrev g636 : List Entry := [(3162760,[0x1183660f7230857ec2c42551ca9ce4861875033270872404a3f917c1d242e51b409790423141554895192614348760076630828e3b02a42a,0x484cc12d10a3959e5aa80e34da26]),(3687048,[0x480a76fa87523592002467af10152761102a3348d444dcd34408478b6fb088c233bc3282ea4b19c1e70024974a4b22ea73c1023094092bfa144231d208ed3d2a,0x1a07b6247118a0a3143431501404091d31ea120640a7bd204090a6852401c6b506c1049020a690d74489060641ca04238345830888914124230c2826,0x28a906f4865bdfec2550c124779f7f46908600147b9120d98ba07ca0829b5c6a24942d54582ca4020ea880610b500d284449129482b466ff004eeea021247a,0x62e858423155001337082050102435d4241983d09509528582a9c123128235561224a1020ea549401883081a4aa22248500a8a132,0x2cb7a2008b4d0a0e900675d286a0f31cfab4920d44264304213aa623201d7390c10c00e32b2802]),(2146952,[0x805747911210ebd2a376f282103fef2c49217d946507266a412479b40caa16b261028a002cff205915b0bd815040ff23105000340fd0074101437f64582008bdd35e,0x88833809d825120d930422050ae5a886]),(2409096,[0x1681233f7310dea78419c7d3cc19828e73354100419d41281b7f8012e3a3306007379f6c881dc3a74f521c1b8d11040187a7a32106dc1c8a262850a8420e8680d880e75c832188121dd8b340cd37c8a7a,0x1850ea27640518ec0126ec8a72]),(2671240,[0x1545a80490b0843279dd4013a64d5a894222242075c2ea2822a0828769f42c44d67cc13901c2ff4a8c0800ed11f03050454e299e4040ca0820017bba4a50504569bff4704e90bb3044a4a62283a,0x28167d8d44044990c28c202f6cd6a]),(3195528,[0x72d700907b1190a1a20846318b0f10438f50281229c8360b42512764d84a890a4803d75dd57e57800cc7a669411895121d95b580bf5d99242c48808324a12c3bd52,0x12415e135cc90d4b1cd82cc916ae5c82210b096])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g636p : ∀ e ∈ g636, valid e = true := G g636
abbrev g642 : List Entry := [(3719816,[0x809665e884a253041c7c2ba1060c04091003093a0a842250cbbd23889011557c8593b1415c329da0180402ca0800217721c90087d6a09204d45e980822141a48206602044642,0x820a93a00c680409122320a3a4a02028c2c081dc175416114b50665bd0d945966b0e2c813282810c1007304d6b12912307d3c014c346c9006227a8c2086faec5a,0x40418492a42a8c00f67c99020cf474b0a800896d5a26f7a31861452283532b5022a7b241716a011dbead2800eb1c8364409949d4008221c5eb7466,0x4e1e60c110aabee84881e9b904250508c9124ad1c1064806c14491e4040994cfcb280b4563d0a402e601288900ab0a5c90802382c20e880e6b7a5049172,0xa51e4c086eea3b16894148a151428045aee8a42383a8a610019126c6692bb4192215213cdc0131fd1a]),(2179720,[0x11077cec1227033052a2803a456b05080f678018db2c0091308803b56d094441c1f366a989146a46443a2508893ae521198166c420dfdf45430b12a024d5d22628822940a,0x61014a95a925219118801125d3a]),(2441864,[0x12a410800debe84a2e5bd1c21a12908682084852460204a5a9208c2514081204190c54b480457ba08948d08a1413204622,0x130850916c8a0a100940ad5924481a]),(2704008,[0xc5180a0e1071112a16df08525021c624805c8f4b2505e9280211a3080fcf74058a12a4c02250d254450375fe8cc8e686101140008e8d1a,0x4541d49241ab43ac0521121190502260a3a]),(3228296,[0xa142508428a46cc3500c96062de48865cf4d74404f5e89432a2cfa10420620b2ae1a04953f75209129b50880b8969d140106106054904600902a0600477d41a,0x813dc5a44c5088d10c13273eca0a0a]),(3752584,[0x24a138d02d7ed4b159fe812891d6766952906bdfc8c2949982de90c94410e58043d080641f414120229da8a44b08c20900aea735f8a06e1035b7c892249f4a6,0x2410a60ca226253d62b09400c3014fdb9029009dde9bf48d5de50ae12432d6a2d5941002ec3d1108001a9f5c248240024d6a9508bc920db264e472281435e447ff71e988d2da5108a102,0x154514158f481d73a0914d2ea054c00605c2184a3d04170927877a2175042842f18d9ed3002a47e8046081844a5112e0b422a425e2246,0x1850a2040896d11bd2142748d542832004d4d63408089260ec4001be744140942716028414182242920c601758e86a1a57d6222026ef6c318515dd1d80e,0x54c9220051f7b1940bfd6b8184a12a210b026506006dee916c77cdd180c52949016e0d6c308a8642])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g642p : ∀ e ∈ g642, valid e = true := G g642
abbrev g648 : List Entry := [(2245256,[0x105fdb46254b4200947d0a1640366bb11181de930aac0b4805027b00520812058ef5e201370fa76301471ccd1ac8f4848808084309d1415a0e1050422642,0x106b03a0a8a242a61816ed014ff902]),(2507400,[0x110015a26acd006b7fb089500c11c8149360a46288448012490230da98923222284290fbad2b1050f5225315485e432b080038bf3504423d68a6,0xc5f9121440bd2e80a1c775063080d1ad44a]),(2769544,[0x8bc3d1e0125748940a03ba1882111f40411a1782d31a0b00f279699282818018b2ba009903090cd03940a21b90a919a9104bf911480906d9ec875bd60c51803130b468d8abaa4911006f9d0a,0x869a600a49a810452804ab5812b3286914a]),(3293832,[0x18b9a128293d3a0a8a2ecd2955e48d0105025c01607580a208afe4ad3d0e99c4d3e9d0822002507c83650213b9838806c2d024ad52011806743b1a9140025dad12,0x15cce42822142124aead1ae]),(3818120,[0xa81cf30ec622186c4cb300cadc8648411e210a908054777524a05a80baaba404912805507652609112924210a9282570115e1e85250138001549a2202466d422,0x12800edba424802a7f635132124bbd006e0e8d682d12442925e279084c00a8bd4630402b11d40aa9009964e6f7368b12d607f9ba13183044530d7a65142d2081a52c103a,0x48113ccca1050108a466ee7b22417dc211104060b4421a0c1f0fca108d05c50026c9a86640a93943082004657f454a01003c972321dffc01039ac4573749442d6,0x20bd0762910856e53d22248e8162400648e472a12985a51e034b518952943090c9ab980abdd113c1e100492214b0d602a200761d7a314794469f9694b540046d7a212a2412,0x205513a214a1120427bd809211e6cfa1439673190208500ccb7663524502502ef6750c9485441ec1cc26]),(2278024,[0x18a1e5a57a3b10050cebd3425a9615760dc56910330e231e0c41d46a19c450b0c807486a05d482408b84d29cd21025cf90a4405c0cd6221161c440410d6a,0x88a8568850ea9074acb4c54114b54543552111108900d00695e82f92b5b00a5be9031fc674a355026a68b84a88872dd350c91250073aec1010001e4ba52,0x24e25018384d20e944448544982ac5a222d9e3080577b584bc85023140204820da4505908018fda8d5242bda34214141481ff4a2401b43e9528221cdf7d1a22632,0x220b3e89562cd14f215d1a0e60032569c2205a7bf2049173228b4800f03d126d1c0567d9ea408d0fa0e915b903bb53d72110052bd80a800fc3904888a2901142d145a1b47805fce903d8390a,0x248a8ca4d3b23769035cbf920d10a47fd42222c001727a813408b0a8a12c21804211d0241e75600278ea0a149076])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g648p : ∀ e ∈ g648, valid e = true := G g648
abbrev g654 : List Entry := [(2540168,[0x10adea281161374e644c4009e6219120765b3a6a26dda4085d40856c8421b941153154a0892284439ea14d0741e15b914c8436b45840028df5490298e8b0b4e,0x10093374528208b5e73bd09a405e1c204504135a64758e800286744a50442d672d33084a98128ae2abb9010f24a311202d5f404608808032464b25b1c812221292402,0x50c2844a12088d92e24210b121538f9430c4f80eba0a407b3baa20acdc20ac90be304446ea1190d3400943c47dc82043003dfea2d228493683a7a30500141a0a02,0x324d7f59a54940d9390a251003a568d2b48840a115fa8500085dc21892140954539220216ac1a470fb10431b1d8b483f7be8a612244b064662,0xa04245980548419bceeb48f8934428400b37e506306c172352412094172402239841c9837fcba22]),(2802312,[0x1226221106a2280118a96af3e7b42e00c41d2928082822fbe90223291407393b1d3400aa81eb52450d08c6e432201647452424b3b7eead245099407ece84ce,0x280346b214850fe5099c7a09251522141c5aa4a22403cae7619a88779e9c994926deaa13c440564194400a13a4871791601073d422,0x2801ca4bb1498028bcd0262900180c13024944484124124467b201bc812f9182b62072bad41a03fc872220251a8421147110a,0x1625f45284813c916042831da85b186882010a0cd399a826528e129f44a3bb045b4ba71a08a6ec00d08d4a201421d24225009840810c905200f95b392850458f50a001208764a,0x4a1430549c8a3ba42c8014004acda12c4008ff746516aaedd6111414001bd7a2400cc0d41a28a0c28622]),(3326600,[0x73d7464e0d293108a1642f54140c2104254b4442021a43fa700316e8114251a4a0858411ebd8402afbe1201c5a6505de30a30a0140f340e20805604e8ea14002f1cd02,0x401ab1ac242242d41000713348d4331c9142623e910ddba222c2612228748223000dae6c1448ab60bd04962504091618401a6025020c210e0d98e,0x14448404140021072746403e9974844555e29758036f6a11a246a01a3f893b5eca7508b1309c8aceda85100943a855105e55d10497d4a2007c47502519026,0x900879d30c0c1d868d0a484b0e56b0e5692223021a09eb5e1266ce8b50a5201464df624190f6aba52401b1f72508a5e224924c026b3fae648c7dcd70228844a12,0x810344272fc8d02c942a0213ba1051a82451848269061a42d200aafeeb046881fe]),(3588744,[0x8448d28ed8040ada009243d074e308070ee92d21201687b4030504931080fddf8e20f25d305203c3bd422113215142344052c2d1a8dd3d20712b3aa512826bcdeb0a6,0x4c4c861863b1acd0490aaf63106d56915114090596fa1b943384207175b6ca6401914d7a112151225309a91d8d28d8e7490ad20884288662c32,0x8c31c4900278ec868518352a0378dd2d5a046a94d1820b02db23c8919248208940a8204e223cfffd828901301e884309590e23e01118e43252de01e5348a89818ea9162,0x49040530a320a8a12221c24b424404091410677bea55284908826d415a428440890174cf28425824aca0102b240b240eb4e9ad009b4e22422,0x262914313400f4da5303e1bd42384094dad42bbde918884645038132b0450643a0ce7e9802]),(3850888,[0x803d42e944560d282830c5095141351898aead18a528850e850232d6006101d88ca08190014f7a72228908617051d3a92c111890a,0x299051008d2e808fd7201ff4e639228f6ac21204112c252450626c9a04849b3509239468408021636153940010d3914ea00815d2908803556002416c01f08c020f7285a,0x18a4245096342ca90cc60a1abc5020801cddee0094340c87ab6c066bfdd6b9b81e84f24284e993c812482017207320612920042c761518224c628da5bd62,0x260018e7a210fd84099280fe7b4a108c40700f6bd3089c4810330828236f9fd2a1855fb2d222842424222504448b7c869aa742286123389122,0x22280c608d6a49808112426790350095092108a631d125002063a06a9a83002e8366b2c81242e2211296a94a606085d00605c20462fcae432,0xa818337d172259846f9e8d41813c8e312190983e842240a000ddbb425542d8ba802286731a012c18d7a6120083e897ea24114944b0344083dd388208a7312429011419b091d35e,0x2c0a408039a7a8849864918e84a]),(2098312,[0x200949fd95007dbac6])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g654p : ∀ e ∈ g654, valid e = true := G g654
abbrev g660 : List Entry := [(2360456,[0x5853510d066]),(2622600,[0x10522950a008ebec1a]),(3671176,[0x108a1390840ae88950166fa8245a77224522509f6937484810d648cab5790e45862b0c207db089504252448a2d2b4902d4128449d36109180339f4ec608b8430c65e,0x304829403263a8549400239cea5b41200f8dec4a]),(2131080,[0x1d80a182247a]),(2393224,[0x1100ab5ad6a460a]),(2655368,[0x208351a8502ea7d1a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g660p : ∀ e ∈ g660, valid e = true := G g660
abbrev g666 : List Entry := [(3703944,[0x959a01421b2548468e816109420dc49d3a243e335b0d1811d8c8a5292529076669880dc99e1f280470f940d205048da621c9a6d08807f2348929209030bcc906a,0xa11810509410149ce85a1296]),(2163848,[0x1184c84005b2d32]),(2425992,[0x2a42a91a]),(2688136,[0x4c5081377a8a1bf7a06]),(3736712,[0x544414384fee4122268091faf768234bc0cd20852922b1b0f208a1a413e911440c047075acc590f29432a054bd61e90890222212503455a66,0x509225a0056d34ae812c1e9c6064ed42a]),(2262152,[0x210f6298a8104144daf62bf08081a7a8264771dc1f11e17fa44a502006fe790c89444800c95c8444488a079d3b26ada708bc28112c32a021094c2501fb3a4a,0x450a842530908a12aa3a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g666p : ∀ e ∈ g666, valid e = true := G g666
abbrev g672 : List Entry := [(2524296,[0x907a2115682c39e46308007add2094008d8f42420c18410a1e42ebb21340881cd7083a840411d23ec81141a494940553dd259244402304d206810174a7a488420b00a,0x440b6fd09403654ca0c8c005dce61060920d32]),(2786440,[0x401f1be400a140435928315a22a0b240aa883c2c1f21c01202fc3916c904082662e7a1242240354b08469c5801db740d308a09104920d0a880d580d32,0x6820418446803943d2c1eb458ef9412]),(3572872,[0x20891a85af6006bcd5a4a2240a89024ef9d0d884aee60738650642da750c48a098c22011484a0122002027a4482b4c4a18838ee91209a061022444226,0x4103111167b8542112a80fccea32]),(3835016,[0x4a10920468d6a2942110a20960d008943a502e7db1408a254822bfa4a8612834c4039d658304008cce10245d8364a451089284992288d8a4a,0xa8ba7ffb612422152126d108dda27e9ccac82924b80cf2f4c6305efe8522309a3f4064440500abeea8cc80586f20889a4ca1c942988820d3e9133400e2ad402,0x53092a7eb50844448037af685b22010b1c825002f76ad242428215bf7a3211f9e4a9402017f0f5489247d96157d4d0a21404491a6a1a044210ccd03a8972,0x211246943bc406346ac8960d2308d2006f8fa65501b70b34c20b1a8c4306c825bd800be9b118808191296d44389723089c8055ee60108c87284a,0x84be580bd1da413a6363a248a2987a8944a50421b4e7d8d6884e5100ade7516e211210afbc9062]),(2102408,[0x10e3f972420c0fa737e]),(2364552,[0x2a0b8752fd0a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g672p : ∀ e ∈ g672, valid e = true := G g672
abbrev g678 : List Entry := [(2626696,[0x470a020a52236]),(3675272,[0x20a61a8e192b80ad81a874509b217b190a40ab0878c0ee850e54a09931031457504c2102054454c5d286894855204292b065a10a6fa848b0001e87a4a212a,0x5604114249505021490b0c100fc535063a]),(2135176,[0x90e0dc723c208a62]),(2397320,[0x400c6be42e2241a]),(2659464,[0xc10410c4082145a]),(3708040,[0x1046de980194868550c2e311ae84761110200eed941123eec6d0d4628058118612416b9600241680300880e1026041201cfe482253523f8ba48c4b1550c9003f0d6a,0x4a0952c44a241492281a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g678p : ∀ e ∈ g678, valid e = true := G g678
abbrev g684 : List Entry := [(2167944,[0x24100fe00434e4211382a6]),(2430088,[0x915e890640c050612]),(2692232,[0x408142a41408622]),(3740808,[0x490b0632224220149ab52942424d7200cf7da26b105200d85a8488a0c4223099a12816395e423206d4f9ec6620035565070821dad0334094d174164506af7a12,0x430a3a902b3f225846232446244a]),(2266248,[0x88042972804a0600929d1a440209ec4501913a44aac014c2851098212412218c24a1418ef2a6842489460c24ea028c694162146a080a,0xa5d19b5c920e53994d54c184840100d42]),(2528392,[0x890650a39128992835117fa710cb4892964a69112047e174a8a2428037a9b0958802fb38424a8a924cb2612c5113514ed03480a0dd32,0x208fc31416ea02f0ec648104822080a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g684p : ∀ e ∈ g684, valid e = true := G g684
abbrev g690 : List Entry := [(2790536,[0x24230d26f46b4c8c2c0cc14603c20a604116219509cc2800306f906028a0c04e63bfa1890c00a5d71786111608a053d3abc202122453db9ba01490b54df409290a4a,0x282f63ea08a2889419aa030e362a]),(3576968,[0x48568dc8c44582444a28cc0f5d7511250a1094756ebc82445168a009c084d547e43a9c4a50c21002750d7a55090e288851aaa292614a,0x1185441abbf202e41083200d92d52]),(3839112,[0x8904852d0ba4458284130dad4cbc39ba4690068bf902626d344424831924a0821acec0446388e1fb40080880e9d0f5ba684c1240116be9944210bdac52,0x24ce24d0348801979e40c5b8f94a504d34a128c940053fe9e9108df97264202fdaf611412166add2a110984bd704400daae8084281020019efa3220b01a0902e10206,0x18b2e9dd09508026029d211a0f3a180a9a8054114c3552305d4108a0118034f6a9282282828125e722848a882004a5928807017403043eddfb391030f760c341a,0xc113b20428d92a82000d55d436128e4859d39040523401445efc98c1121d10f14f20862904a8a00adb731450e4c19d37680442f424b02819cca0c206,0x2c0f204040d02312b1495208dc405a5ea5244114547cad1022488c12b6e008cbe85c614044fe906114b7286a]),(2106504,[0x2c13404400201fa1a]),(2368648,[0x44161e9ea8a14408bff6c16]),(2630792,[0x2208289ae1055226])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g690p : ∀ e ∈ g690, valid e = true := G g690
abbrev g696 : List Entry := [(3679368,[0x1562941f85a2864502080856b91c40c12bf4394c5088917242ee48c003bbe891a00430668844914ccfb818c3914442682490408d9bd2284012abe81244a79110a,0x280494e98301e081294a040e6107116a]),(2139272,[0x10c52450e]),(2401416,[0x5052252866]),(2663560,[0x41828948622]),(3712136,[0x2220b6efb48492c1a9007d1fd4308a2504ab050ea01e21d8a88800421ec2504000b29a044a610268f219ac0090ec20402810103420890c50871b878411a90e5001613ac6,0x1500f0787483da8118da0708009217178e4cd0a]),(2172040,[0xa2a4a212a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g696p : ∀ e ∈ g696, valid e = true := G g696
abbrev g702 : List Entry := [(2434184,[0x8c286395d036]),(2696328,[0x298ca082a]),(3744904,[0x2808ee34a8e81041504001cf9a842005e23612a0804555ea30a4c88039bfa42010096ba4422028b354207c8390686142825049523060a0ad2007c6e8523089211547a6a,0x2a052a41d095520188140e214a]),(2270344,[0x282a304ea414212508a80b8b69b5900022e198dd01fe373faf485bb61286cc791202b0745a8f4827664004aa5f0903dca09d902ee60095fa71ff5c845049445098602d91f3016,0x34085c11bb91a229030c2f1b450ee]),(2532488,[0x40ea5d1930b9e3fecd6214012092c494ce2866a20503f5879284bbfac2594a9d25398a0982243d9874c4c101e13d43528b4a0044d7b2490008c1d02,0xa2a291c9b856013f1d608c448244c007c5bd02]),(2794632,[0x110012e7d220af1c8444aa0a6ff9cc2c488d64054010a3d8d4742694c281861f60d84254428a21e42d80a412f5ad41122874d0960a88614a,0x302243101fa762a8214e8602410478be])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g702p : ∀ e ∈ g702, valid e = true := G g702
abbrev g708 : List Entry := [(3581064,[0x1107a484a2802a04fa9d24925e1f840994c248d6888d03450028e3904a48d545130044950401280c80812404090ac498811427616cb6243128072ea1ad6,0xa51e48303cc3fa3a480cf79a89120f74f761a]),(3843208,[0xc06c0131363a621b593e9a1a72349025020695f0ba8508229803a0d7a022000d3fa2124e91084a91029402119583914c10a0a3867454842c0441d2aa08021d2e432,0x4a03330d1920a4135282090a8a460b004a00fa074b1102109905492015cfa6a9022446a23a60a08be8e508a08180202da5d124867e2fee8890813f19d822a52,0x28142141d1b7219c9a0a1215bab6d40b2108538104ce00b50ec54500ea1f4a4c509680d8ea0a02007b00889220238787890e77cb893111801367a428a132,0x260886d4faa28010cfb4a88051bea28ce4f0089cd224906012825d022961e25d304540723009f20c0150b46e80cb9fd0550a417251cd42e9da450eb8a037d6e0023768442122,0x5113ad8d225489305537bc8540dcf7a629100880a1ada854410c2518104309860055ad024421472]),(2114696,[0x15104942240157b60bb0a9aa70a1490c2df910c8a124218fe422444a4208991205d22ae8db3c81dd7a4448218850bf206442ac3bfb2944479e,0x28264c6948790d2e30051c7215220af43a00822c42]),(2376840,[0x480450b62117cf30414aa48111084493a3e97926f205184ec38dc1d250ea403737d02510b084ac2245c944159f580aba06d141c4a7b005abd2a,0x114514b0812e3b1494823502cf4d13a]),(2638984,[0x29504042d08490c201a93ca1108205e863d31a1141d08c4497b444e17a40892218b33c200820812db5a6492c18a20034f72111148b6001083602904a0986842,0xaa2941861a22c4967f1d1402]),(3163272,[0x141351ae890e504480a0800817ec4483000159ff3c9d0344511506f4da8468148d3504c20a2b1d623006e9eb4e89526839cf74d52045101643ec71519288b2db06d88618912,0x8999e47a8a41028c4988417974084a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g708p : ∀ e ∈ g708, valid e = true := G g708
abbrev g714 : List Entry := [(3687560,[0xc02b23b16de81959e41950e3e8d82926892a288a4618620844ca41041c1d0c208581a54e0404120d484a4d46911d8c012b98409d040101094448c86,0x4c5060953807ba5b1400fdad4aa15a1884771b63a0b04ba152b140819d67ec1b4a0a1523648d43874301a11928422810802429af61f3bf433118cc38e402,0x1284481609a448796b1ca0039a7a0724c0c13026164281482bdd6a2c3f6d160088e30826b5328140a36af40091f6cb622500c534f73d1022801f1ba34c05e232171462de,0x18038e742a283052d049085aa930508542bfb7f4220b053ccb6aae04a80a844c86a1300404f449b9ab6186114ad08a009c6f44488902,0x480301b68530859523087ab685c864df00538f4524032e65230842d24b18c25a54454685ed02]),(2147464,[0x880839512014814df932a1a208867d05435aba462213e072e275fc03e34d4124301012b1f19825f4e85080831640950802a17a390124e35a88115b50e10400119ba06,0x92c10430895103023a860893a]),(2409608,[0xa10e02e157c946817fdca02cff208266f4002bcf6251140200400b1cd622228f2127a1a91110941325822055092944996f24605f1f2b0868a020033630862,0x8c2329130c6dc80621142a]),(2671752,[0x28006f68d2230a1a22c16142002e67504a42491530860891044b1dc00abfe908888a8c4910cc6c8282cf87d86a9c8be0ea12084940a543054c1f344f952,0x511122ca7a63dd41b0893208612912]),(3196040,[0x45ed9483b1397220484aea0c24c03ffdcde542d13cc421143fca00c5446018b7510a01931c814148951c60c235415cb502984ed720510420061f76355042196d53a4114a,0x1417a487f089d7b1129a4067bd32]),(3720328,[0x186021e174291d6157178814eb4824a99a80d88127da2544410230c10428c550608dd3d59200200612d92c2039af400085de594017c9c48010d2bd62c21022221509d5f0852,0x2a08608590317383870ae88588912f502161404b600686fa3c221560b08228942244914a5107baeb114091120d2a005cce8a491df28128892458e6,0x2e8084656081084a128541082823687d611ac000947d59807427ca0a91f3082840257ab90c6841d5d012a20c326a8c309124c1082c0ea425543678258023075e220e4276,0x51002db7a50a18846840b014241b281151528d71825b7742251d200aacf5e0821f0e35e952e1080b648014a8601994f54c53575584ee,0x222c2d80227e911602820a4cd6bc958a2ed11a9129040a105b1fd011421e53b6a444b1ae])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g714p : ∀ e ∈ g714, valid e = true := G g714
abbrev g720 : List Entry := [(2180232,[0x2488d44400675e84948508bd9d3c8800250ea121fb400c6db48040429495941103ace869461688108023d09400f9973681a03c8139400fe9860f0a0242010330ecafb0872,0x10b8f208b945af04010724162]),(2442376,[0x22001d75d08449225180232e50728560a3d288a50510e30f08236e5080029bea0909028498e8de681a21237afec848619880075c361310876b96aa102,0xc240b85d09a0165b483a52b355e50e20862a]),(2704520,[0x50102660a0288c26550d90054cc9079402507d612844940b6d0a2041d74086939f60907a5771e4801095baa142846c45003871a22450b0689004ad74211400465e442,0xa1d85321009283480c8edf431904030c5d32]),(3228808,[0x150ac450d21be16003c0fb28c4fb8f17c201202f1862444ec46840a0a819124428a828c501234bd6861615892c46ee60a228e48b2a0d4189486,0xc121cb17c8654836540408d03660c2a6a]),(3753096,[0x4b58dfda4bf21a0448d2972818cce22462413b374352807316004b04918117a9ba30c4c14c4d142e9c21023b45068b93d005858d424129e594292808d39d5293a,0xbc9fce8506a90002a4e90996e4831c50891c963d4941220215fa17917e7ca0a888ae01231b00b03c801f853a1a4a0ac3061121142840840812,0xc24004faec708b0e9df1d1948d92130894010c9a2522822b66180950e3f074a490148eb50ea8a124ac8032d194214c013ccdb15230425064a,0x100dd282422602423584212210c7201b6bd2095620a2004d26bde90a000db9d18410a01c2110a3c87ea4200256ad4228201893d4a497f9b5d3a1d95a6103dfb00270f44c40d1db46413153ffd7a,0x94819043210a0008b87412a8a412128159f2f61cd0098ff23d182850a0609414208a18445006]),(2245768,[0x88c964d9e82a50a2c86244c6b2859590e4206076f40522c64072abe869142390905a5144e94921d485489204403d3eb9880e21b0111025f9b580a,0x88430d0918a13141006bcd128cbb9172])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g720p : ∀ e ∈ g720, valid e = true := G g720
abbrev g726 : List Entry := [(2507912,[0x450858509214e2bb0831605141144284605ea5072ecfd4098685222324764341540957e40181034f284a4e95a2842a400169dd421080102bb1c90a,0x5209a39334f2c604342143dcb4498a152]),(2770056,[0x2a25a159004808d0db1a6456a4119436407926894601337a421408885902c49022867a1807d194853880214ebd140a03b90c527f7ad6,0x9594892ba00530f287a]),(3294344,[0x3d1fb800b0244300ab30fea893c50000a99e14941332b32108e0ad84228d268124904a33204bdda8b08582a20c28445bec66,0x2273a2140c1868690d42c492a52]),(3818632,[0x8a0894016f51b3d300a4ff2091089120132cd8054912900a145224902201a78d3248212500dc8c008bfa804516012953d43a94341a811dc7639100096fd42a,0x118124e96d072685a4cd12c04717a864044fc2124a1d1893882b7750003827611112c09284094a084acce6c24805f9f52d450802129551148b6,0x543a58fa8428840d45006f1ee45084186f8d5032500364fa8712806acb6a12851c7d7ad2864ed00266fabc27874514483ea0358c4624282008a3c84a4a30d06205523ec224a107387c82110a08c26,0x4240c6004606a042d4408015b6ca12a908860844bd900086cea12200b3a6c47ca35107d2ec508b044cf24904936dd00227f45627778022b69088943280905e0022b69c4612,0x14c5691143b12a91c91280413c01a84a826689a41890019cba5b93c75a90c12285a]),(2278536,[0x448829f99b35508a5ba2525842841002583a7b20302f6050635e003d6e891890848ed24432450c210894265041b0e1350a908819e0ed624852c7a3201744f21929eea34211a,0x240246cb5c210a152854d240862b1a34cf6c074ae0a8a138a0c235008efa642d840e0ce6852941467bd43249021230400a31363a517bd8ea088493d901006a40ebee,0x42ac2ea30801c10d5a0812920955bd6129048f35144904c824001c9568940130b6122044de002b6b40a194a794192025f37300a0f482644a5cc0dc21128aa882a02f3066,0x10c02bb0b9041122844011c3286309daec241d1a4ee08225298450858220026c6d2b920432df4a252d1d0d3529260c242900400ecb5216,0x50045f5a25400236ea1a407af5c89a082e0c90014e39163d50504804b030024b0e9450494a89024cda06]),(2540680,[0x9029ef628a085812316059af6c21d69e892e04c01b0fc823aa62825f9a0084c8946100ff3681447ae8a84ad6c4cd7104064e443142204a8080681f60a,0x1204c20d00c2b4b20224a48c3724b952150c51d40ad9cc0421fcd32261221331c0124790441f2bb00aa108e03ea08414d82950a2045a9fc0081cd5a,0x11f3504d234090c1000456d2a900a7fd09268114a59547700449ea0930d0065ca6a914016abdd2c80a19d22b03094b8e26907ece80861450c49056c4b050dc3a1bba0610a,0x6014e3a818113eb4ca403cf1a48c0c1d0226130070c3ead2810a1d18512a4854a06a9ec2722ece82c8801bb70c0230c14a888e07aafca8a42e34b756800d01a96,0x242121206a250e0581e992828455d13d274c572410c73cf2116122a6580dd42a684a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g726p : ∀ e ∈ g726, valid e = true := G g726
abbrev g732 : List Entry := [(2802824,[0x640946434510e0813a49250690e001b1756ca1c29073228250184104209cfe82932da48352547089000afaf46444900052bd8a214284094509243167b6a352fb912,0x25141ee87201d4980f9d468205b96eb544859a683621a1cc4557587445428185253a121349b0b92308ca424408a7fc02203cb8820ce10346a3b80378fd9c22ac47a2a,0x58c7e43c5081cdd35cca00510d10a08885292c2884016e8e952407acd295b4e504c679744d8427718869ff65071a5766261113a1055ca0084a53081493a,0xa83cc8d0394123910614218514d000d87a33004f49b39124423002c81cb51296531284a02af1840461a2d360245168492ec7a88bd5b19912a52,0x3900581fe54308b024454525694280081222200b04c90415041120c762518a45a]),(3327112,[0xa0406bc8506a581c548e902b42890491d000869a24271f2202a3222211429168c0028e76112142522641b72213b7414a1925019084586b50a12,0xabda0409ac112a289113d77178423036bd2a58c002225b09080e5eb4c484448d489d5d44845121215c226046a0804df59d114a12850415201bb72822508196b9be,0x29882ae510108aaeffa25906c9ce44106323900c22a94529248a201a45e514408f9e419f88a83b083000ac1e4f15d7a92228b912533d55414840011d3a50801ff8d2a,0x418f5d08a18306d974c89abe800215f4ad34acec0540f7bd589525d216fc9c1a9145a21b9f30014c344520017a5b39950483e2734ef1114e897840c0281f80dd2914d0c80054a7471280547df080a,0x502904d430889908b083dae44400110ba8410271142429429198508894c853d062c1b0f00815d2981fe]),(3589256,[0x110322b005fad38840c0e708128840d4040520842d42904edb4af94a081095522d524419f6448349f9e810400e82f2004606a1124449004023281b114880401185d02,0x1797a50642867990d0ba9f51a42412c22c16abb7ae5031d4282894847c0722f4481c27fd1042040108db818343ac15500cd37620a01faf4d62028e5f902118622,0x118635b56a04410b0348b591212cf4ce916a41110224861237c009efd055114042a5f4001c4fb0a94af21848314254099ed1a24304229dec0908c20609c7215c2284cab9032,0x14287349f64acc9a96a9850f1ad5c02975e98888852230895547202b35b9a1289422c802942e2d02738f31579280112a0a22c4801b57ec5a,0x4036de9a15d5301449103b134428c2318618c940050efab251505171b2128dfbc3022]),(3851400,[0x903b9fa045d0b581b4489f22da80440a13c89280dcdd3512ef54e44623b12100cc5a68942803a50cd4ca05046c2280248811140060c2c4c636961000805aead12,0x1520bc94161ad3a96620193b42840441f305220007bff40bc4a29a20435108682a8ab07d62dea00298e84c20e39fc84630881106fd4290238749440229276090824cb513a66,0x48012137a428109da8f62028a43904210033a3c804211624a9882f8d13241965d13141eca0252824815b35000424f495111452182879b0224914579d3242037df081a,0x54854c6495a90333a7416847430e61054aa1c800101f44c8915a2ba3a8b0862402a08ab3646a0498b627e6a0d541ecc7d194018c36113b2428e20046de9290d3e012fbd43aa402,0x220411285110808043080930111462453f48920b03265268369c1a34ca728080fb2c203fc3d0b4a14820221744a980a304e802,0x801013e8a92026a2eb0250591e4c54a98be1d864309db6614048281039d68a09a4ea90692902072287d38940157ba3a5273c83702c6e911020ed40659d41a,0x10101edaa4a93a06915066183a12]),(2098824,[0x23245ea192350023e3d4904305d5e9ef50a1455a0a08d0804f28e8e4c812281201a7fa17290a084508d186c0441fafd242423f0d325281041226,0x164d30862809ddc2129850402b91d96c9a7c04d6d4a]),(2360968,[0x251141044850844cfa0292e2a8bce62207d26c7642725e1041082852560dfa141604922d114810c1123280432b468898890777b7d32,0x402e07841d308116902ccce402])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g732p : ∀ e ∈ g732, valid e = true := G g732
abbrev g738 : List Entry := [(2623112,[0xa4007caf4c982013ab79401040930c18a5225161297522d443156094046b43421423f6870e91a24900c0f1c881041ca7434c220d0f8e410951125042652149e,0x18893173a026808a1244913558fb60a]),(2885256,[0xd06b5d28a245708ad23173df4b16482a4281714081a7c8061148d1297a874aae64290891cca18c5b7c20a09c112c247586a51202a0a65006,0x232c2824603182bfd3a011402]),(3671688,[0x404102284a285b05ab0a2296a48520061d094a4868b841265d4a984238f92452d410913149d51218210a080d6de9911905020a1e20a6,0x1544d2f2210b281104c22578821dd80149fa91481c01f77280211450ca40a41a6461a7128a1290a2140462820050624894053ad8a18c3ae3084a,0x88812f21e9e420216d601ec1a8261837d4368200a2260a504043aa390904212801f779028f9a041549d4224624b190232174aca1101452923a8001effa5a,0x1405f869d4824235ec251693840c40645691c842f48852888f4010b92845d7ea9a67c845150863c908681b842248150a0192120d88453c822,0x2c11a81bc5d014c92813b5c00833c8a45003ac648158866a54524952d5a76ff74283216a321412]),(2131592,[0x24251290c4483dc1b004019c4fe7304cceba464000e8fb11100253698428569d57ed0c1d81d02a2802159d431c3d805b7d13412b1752233de4cf745e21c817942,0xaa33441419ea0856720042812]),(2393736,[0x8a0b821420c0b082e066a551113202feec47922663877ed6b1428a00a8ccffd2a50a89b55c006ead22250a3c620b9398606641e2f658a0c56,0x30aa2344816407fae1012c2c32]),(2655880,[0xc341e649304937205221d581ac1d2548488529410404cbe8d122282a000cb3a16114706d03662a90a5094408504c8899450dca0ba84c0a68fbc50124b50ce,0xa2441fcc1f286340b9531850bcc57a1132])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g738p : ∀ e ∈ g738, valid e = true := G g738
abbrev g744 : List Entry := [(2918024,[0x281c6be940890051cc822616c4b0e222124e97a84a80ee20d6040414d0a0684282140800aa5eb12420ba191b158c61f689a3577a3200875ea0108a44cc88208a42042ecb0328026dba2a,0x45c4ba20448d0b05088b02442823c907a]),(3704456,[0x240064b362b327b803616b0b5242a52de0901d48762ba21022192942c088c17246003ce32416a116091149284be3a284624a04a101678eb054918c4102093e99a76,0x5001105e819216496eb52a10a81071df456180124750aa40a82a17a8c616865d4b884028488d3b3a8671884c8a3a875204222644af27256d22e20eb6186076,0x187d556a51124054c8288eef70400474d4b84053ce748428081a1801c38d296c7f981550845124823d35ea03403fcaa212a4ac104f2a9e9889c77e45220868f6f60a420210b614a,0x12e66824ab03d5cb910d0d682d22100461d0a805dcd8aa2b3fa6160bc20c980e27a4803110481e422550b5448009f7d82610844a6d8c147321131830960232d388156ee472,0x20e82b4e508a0e94ce3110b91158c111a1492041eea842ab9a74226388097e0ec72]),(2164360,[0x8899e1ba12282b52c452d73b54198c792528226e44a019284a089619aa4085031d8a21a0f39410828391009136a0921a7e40a491c36d32059fc861a,0x151202680a508d703a8e42d76d0d6]),(2426504,[0x98048003b04a4c1d09c9c8a028016979409d509448c478414152244549432244529c4041da00815d192808c2866422432,0x890310145176813222002861b39e20849415a]),(2688648,[0x860a50307ab6f4d6500100b28006148d24451aa14242a6812b1a50a16aa140a889160f215298909af4d4a42a2f9618d0a0385791aa902507d55d7a,0xa60aaa686cad46321209f4b752228ee]),(2950792,[0x1af350900812410321d051114718612611400f56e898690880929d40240890a88a24039811228acfe966951d08879c89d6290891769148c28c490f863a896,0x140a0368a951309620349b4811210168cfa4a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g744p : ∀ e ∈ g744, valid e = true := G g744
abbrev g750 : List Entry := [(3737224,[0x61014e0e102148a252fff0192351aa42905d774452500041ee1016419143b08a02fd6951461a39132b642492ccaed9c100044df20a888c444042d1140466e90aa72,0x101977280089221190014087e2f43468c0402e001f87970671c2048922c00841095281870419884802d5fd08c1c3ba40888c9471af080280373695a403f5d492821f57d6a,0x12514710741ed039521408811e5dd21111044a14135380022ffb258505c224a98a085d04e828a84ccb4812a28a224c211280204c7c84a0a,0x8c8506000a01e95e2240cd51410867a5151444b089484a037ce50e6494495085034901062ca0259064492602a14ab3a522908216029091a,0x220114d3a448422c48a044108188c274889288114a191c1998272a808725b2852]),(2197128,[0x24a10aa9a4450819ef63c5d71050ce104560a09920242be99d384244026a7eb84480b21cc8c211231c42275295dd5aa52049480466e3b189241a,0x8089531e54295773a02]),(2459272,[0x84116fa6c61020a1b415a6310836fa452080173df9050567a602961690535440a88d32a085177fa2242950d4542ad8a9128241eee438801c236d0a6,0x2402476989131934080a40986d86511d016]),(2721416,[0x12622428642321e4109601492110900a4cd1131eecec84a2403e2734ae60bbe62c294626b26a1d12630c07da71092a17a,0x1400a7eb50825244928091018024fba3a]),(2983560,[0x460b0818491142e5c4fe523d78dd8b6a1220d29107c171c951f6b4638717d6a5005fdb5003f464460956820b5274720055ad82913d9d0a2111ea1108d0004f8b5255886,0x401766e478928728019b2fd10902]),(3769992,[0x453021080a1fba94833a000929ea502635a5718590028b1c84214c107fdbe99241185141409124061243255842892220a9570008e9ac112836,0x6d668a1c944a4a42454bce10a44a44e47e2c4a03470fd98c81ed7a4208007fd348890079d8568170e6a052121201f7051127c613142849b634b0c820806b375431010adf0812,0x22804102225311673c00482d32028f68c25211c8bba84a0140050457f02030805a214212222906984c88a850e44309d13b3644c14944eb0a10a7b6004aad7a,0x1081045042e5a1228028801a7f652a11388136d8024d7219292001fd344910f41e7ec25042224914a42341a628404aae82a621dc656b420008e1d886,0x60b5d83abaf4744614977b7a80861475086396720949500743734e18036834506c620018db44aa1a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g750p : ∀ e ∈ g750, valid e = true := G g750
abbrev g756 : List Entry := [(2262664,[0x6206e1cb4c114f440594e85ae41415298910a096cba2d4c40152fe8e3c1ed4344301024a050fd9c8a2c8612a7289051e44484a2089854fec31c23c01e63a52,0x15094ad04ca285b519e894de4620b43de9942319a5c8048084fb31aa81163cad986185a348f6091979d072480029fff4200823114f254b560401633a305b40a0004b8f6e,0x800248ead4264208480b018ffe808a091901ddbd15495101231f9e242fed3a4843402b7d6910c10842283461128920a1543080832,0x160968af52204d9f51524422308118523f6002536b5a40081cd525521462a3a44a4085e860b861046625d05e51c844cf512ca0096b9816cfec8a6a,0x84034291401a34e429109512045012407a9ca08921208500681bf8d61c88881054880b1a66183181fe]),(2524808,[0x3edd43e548422b97c720cd1e90210094fa071202bc4e282db63bd391d63d8522c26b5446da4503728542c4b9024169204080167fdb9863230984e,0x130a4259c3f30e5408f3c81a432141104010042812f3d05b2f8f10408cd8230b04c1fde96009088a045400f0d80438d2aa004bf694498c88e2d24090bba2a,0x159050802a1721d2628a18c9221449995b6f264516c40800c04025d03e49351118678456e9401172584c4828c2a4a185044a2282e,0x8f357988aaa03fc742642c0c20533da1ae7605310284a8c004b1faa492274a70060bce914ac11c0a0214ff213a5d9b589856fb750ab2d94922,0xa02369e5e2282015da35a921080a419afc40fbac216425c7621d10b0886813a4026a743486294e]),(2786952,[0x104a030e6f5215bb8425501537f53091e48a68995141d6402d07c160013df48f92186fe2811890ae4803a9728192038c5a15402613f5880d3daa6a1844cf97dd02,0x2b2fca0450a1250a0100542859214de09022a13451ec20735c84c82152d808014a21a440450214a4106f6a0410e811088472bb948decd2442,0x888a3bd2743d1fa6a885c810b2802567408c93da21f6bc0273b44922243b46431d42e33a30c9188c45402081250072e3d1930b05406,0x80d17c005fdd2884828c9d085160cb4cff7d14e312110890c810e0c499161243d20393bc20210d0445002abf66aa0b284423002d0bec4a,0x45084a01902fd08b29b0192424212a40284f41520400d9d791a95209032205d02]),(3049096,[0x30404c109e408030439538430d83ecf295702412527101197e8ac48d9a07b0ec4008a2d2250041cf568823797a74244517df4cc4896211441083e207d43a,0x9026d8db04980a59dd112a0c0c5126a9f6945680a427d10c032a9c2088410a044a41423901491d4b528a640d34a592045801902002659763a4a14302022c12,0x4010cad29844e4502201842e125763b25a021ecfa07106b93a41fe37416a0e60868c44885ac0824a0b4810744197a30822c818e920216a690108e832,0x10f7ffa84487114b280b171020efa31124ec0a112746119e31682804923ea034005736952108880599f4688a10255f6822552c4214a,0x133092a548691f56490c16a58108a1540b596c1490016b5a8b2226443147d59c005b7e42a]),(3573384,[0x4b8450580aa1feee428c500155fa146435804c059a740305a2625d134ce5990a19118904220439aa6097ef009f8e9076622d763ad1e5301bcf0822,0xc087229f4525010362270ffc840c226312488298710c8291b6408b1258126020480bd3b4614d2313294c20151e1174448a080139d3e100fbdf6e,0x491351b8d0082160cc98490086c67d094b0f3d08a008490ebe9520f1ed8ae4a160ee24fbe430a22c62286280085235cc94089422a085020483bfd1980822,0x1404b3f945ab0805acb50686080fbacd389100487f4166089432405b4e86a20851a258649504a528c2a1060990144240a4422c2f21888c08dfe5f51042acbd32,0x942694a3002314f231404002717c83a90ab1ed5099ed069d2909004a1e500882838da10a20067dd2a]),(3835528,[0x21864e9e784192220c9a2b600953d248028916931231290cc64ae01393d0c500863923401c73df216221d31d70204110d93a731240a27e1d1cbcad02,0x4400360b5e114f423155a9d9c210a51251aec5d2a7e9190858009d024a0c7b690904606002b3e910b6de4220f4cf2052446c889309485d00e107436,0x948b2800cccd12a251ca80734fa5bcc103dabd39a442a545094241b202e02e44a44449a5a448462ba681b4450edc82c64857690eef20958521085862,0x1020874a26953ab512c3a0228903118c5bc98625c84501041a05ed0a8ab51e64058884880adca0ad08428224048a758749041cbd19208402c01d2a,0x846254d494528e91120c80b50ad6356142409100e8f940550c1414c47e1d721222d65af2a4222c30501f9dbb35c40e5374610043c7d1052,0x1a021c13a40c09169a04a82a4408d4390a88087aa4422250a4b1a3496e091200e16d905167529140a10a56e5142050437a5795a984c902,0x9001fdf4862944b9c13e011c1d4784101036])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g756p : ∀ e ∈ g756, valid e = true := G g756
abbrev g762 : List Entry := [(2102920,[0x1c013bbc5da0885101c96b444908c8612d78c435091409c6140018bf4621af940da103094eec228a148ac6280429e45a0809107375405991f58894489108ac3a,0x108826d16900484237ec2654304c9b2d9d62]),(2365064,[0x8862dd212402aa8895845e568d6202ba2f67da040b249a22c564881adba35101391909d228f4eb471afa28a5ecc24059afbdba24268e8007edb1990962,0x13045284a0c9ebd211a432]),(2627208,[0x1201e87b8c2df4a03d702a6814274e989442c44220488b05089001c5f588e21a25548b03688489042236512694f257b0ae1858a184717575822,0xc14008a08ecb6cd625089419dd0e4152]),(2889352,[0x10c09d9eb02b8b4ec90e68c7c3268221fa685128660098ff20d12a3b3091172524616b2d123246044fd4110c410b48890625a05d98c200410d3a4541d1236,0x11254122803c44601250e]),(3675784,[0x11a0022224210325714354265268d080dfdab29162a8691890091424c30a21288374fa6a81ff372049230800725e8aa2241a4d0f805d875842,0x1289863fa10d0fd1292a1852200b87f48455ac8a0089111a4e4430b5c89ced41a4094b972352a0715e6c10846a5813204606f58884340c98340a,0x5516301e881222e06d2b1148538100531c21e95042c20b8e6b55501e284a10441a8614aa2a2c7e8ed5b5d0510888a0a10a41110a22df5a2035acd472,0x948253ef408817f3d12aa8cc7cef917b480089ba34c481042324003107303548549bd35e601068342c7c3b6184484017e86b14a08cc3152201b1fce9d2006557b25e,0x102557541481cd7d84c20306b4260491d62394b9334ce8b004e2ea1de494910218943202073e600a1dd12]),(2135688,[0x245ed50c868c16001003f796a51108016c6767260021c1842d2465140e7987d418a21e34918c309b6c089047ad45201bab71e902247d3288533036031959d2ea893076,0x1285f68d054854fc8764211dea1510004a6d12])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g762p : ∀ e ∈ g762, valid e = true := G g762
abbrev g768 : List Entry := [(2397832,[0x2006c0f66180906e85ee208a002987a4803c29fce5002353a518ac9904184ba148c25832c01dbc748a20e135a70900a12ca188420fe9908504704a0a,0x454551085e56924449422a927905aa6]),(2659976,[0x29d5c853062ddb04041416903e238408959b2ded9ac41a6ce50a484290c1721fea004066f5a2482f4bb19384483195b348213b454168892090762d6430dc2bb745a452e,0x23eba292687a282053e765900fced42a]),(2922120,[0x8c253d20020f3502840cfbf44a40b948022b27801713468891480030a9ad485a32f41508090d7d332444e90c30d28d40e30c760854759008688d3a,0x85e509128fbc8494a1a06]),(3708552,[0x13003c0fc82941801d0f51ca414289043ce2d5241bcfb5cc82bdd08904502caa158027e74aa4a88c88544c6710156de699160889660e92f8411bc86d4a24128249001a1f4a8beae820cf9f86d02,0x9544345810137342ac61146b84110212a48245406ccef504241006171b5620092d34ab40ea066a0c4a47b53b051bb2c9606131468d8404aad61a40445793a,0x4b0a0123ba02450810a19122c0a540084b75690ba0d4229020e96c0732840b81350c94c329604872be9092a497ba4290204e0e2fa06,0x1200ed90d609446270c23b5ec462442492e9ad43a1089894cf45813e8010d88ecb451a097d2fa3121a337d5002444a0c80925c81940beaea10918948002441b24a03b005917476,0x1451c68004afc20c90ee2d1ba140a00f1891e4ca488a18b0c9431624d4cf456]),(2168456,[0x401623fb4810d2bc912358b642264b8890226020e78428600c4f1941d1cd76003276a0916a2007a9eab17ea2dda14a4b1a9110a30a8248f9b9d14a,0x940742790a95a40101f669060652]),(2430600,[0x105cedd114413f07e9d10298736821ce3c9bac4996e4693ba2a3f00610226b28208e242367d8cc8290ce54e2548c38d0c234019d70872,0x1209891310c050d67ec02])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g768p : ∀ e ∈ g768, valid e = true := G g768
abbrev g774 : List Entry := [(2692744,[0x282242aa002c63d624903184ba6049cd3d28505e50104bd141836327d49cafa0baa2110032ef28449d5f0059fd606a67aa2218ae9505210440b7e25251e,0x8704d3128e88672073ee43a]),(2954888,[0x181100c1e699520950881023bd368d2c102195a861421d4256c88009ddfd79202597a5046e76a5083f0b943040474c212940215f001b1bab94263240ad99428608900802,0x41a5c74225889041eeb51ea412]),(3741320,[0xd01461450951114028224e88c40410d6a4055b1b31a12ffa0b08800b3fb0de704402a403e8efa00d0400471f44c69ed324a4225051d4d8e6290a,0x200603f2d2a2077e74341c450c18bf03b148eec98016dba1103f4710b5280e44990a890242c372147a839b3a2648919b502941850ae140a0b015ec1288dea7cd442444a5ac8900f265a866,0x81920173344c2002da7506a48120801297b2445048092602f10da85311095a8004afd78e8f8425850019075022764d0562d46990763005037601241e,0x100f0f7a245074287e421140614792a10a12367b3c88a0e9418140992620f235182022f6814a14248c2c3bc7403121a2d480d01d20a2006965b012200858b93201e3db487a,0x110a8c1e8045434821a282599752d14142928340b0364a491c90d596a284c815923e46a]),(2201224,[0x1010fdd0a8900f2802aa5a806fee508890c3f4698d04179749b01861472603f69d7256127202b69d01ac00c983629521181e4b51643ad33090a8894a2282a,0x128a41100402d46b11410218610a]),(2463368,[0x108ac6129288bc395f4de4107fa8449588c18589e8928a01ba07a145024393157d2120a005bc6ea0a7bb0c2c095502bdc9d0c4800ae7b1108b412c0d7fc82152,0x5090291403204c4f2919ce]),(2725512,[0xf240a7cf4c2160850532d438602870e88122a262c1fa29210a0929b928894b28289488d58228852d42108359dfa485dcd10236dfa0024fb8418a002e4ece6,0x28a02c10f43be6a81190a02])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g774p : ∀ e ∈ g774, valid e = true := G g774
abbrev g780 : List Entry := [(2987656,[0x1a1004c0faa2208902840263f284085888448c144419718eebc811f5b50a114648ac60400abb3a0a5436820262f75eaa30afb9209522009bb7cde,0x1180980f90089a6f1140022fe8de]),(3774088,[0x30b143010d50648d43107b6b66b1108003e574c62007d47414833217d3d244adb01a2516910a248d8c499a403a1a720492a31200a13a,0x191464ec908a1291e3b928014081353469100e1cba4115b90a12225d8d1b4e41f8db085243a98062ce504084bfa13eb548001a87a508a5b21553a9621832808642490628025830802,0x44a0120410cc508800391dc5e91419400fdad0220012fdaa410048b97b5c618094481824a10a280465d86862404348ee821cc00c6bd869a04216422aac00689d4a,0x1737880033ae884416509e8cc44130eb9421a221a9bd43a58521510a52a1608d0541460614b8b04083a91276acc288ca807dde514fc42c530030dad84ab6,0x8037df58888090b34e88800f07a02400ed9d808885bb00607720c208286b8894b0ad43a006dae916848b5e84912a]),(2266760,[0x11089d13141ba15d0d1404555801247a00804d8ed2c2341e7be8212a4a125248d50507f082a628c487e96a1dc9521c4512a011eec822443191a9710422b7234422412a,0x40257f55540401ce7fd31c229411430d1e89881d3af2802a120124b50960162ce822069e3541a92801b91c0808a14844a0100cb50c230912a430d5d1e941a285800c59bb04a0567d47a,0x25574f0d2bd1d2485a04131f58032300226beeaa00a31d15a484afa63a50ba039c12518a1700d92c5040514d490a8a0c88ac2298a62,0x62c80927bee108422070b6d1950a0a1201bcba8422548e798ebe55049ef68c7626a65075041080acceb120127ad9a109d0dd3c86704552191094aa43a,0x411d3500cc5901718d10d0a05099bc208906dec0104760b2304242f7af1830d141430c04c58d43a]),(2528904,[0x2956145052a40104f1ec1422aa4124508925db36a00628c986768520ddcba54685e468a0900468707916b5f4244802497a941a,0x20906dac0ca1889349f6885774e8f105802d4520821ce7f7475514196b4c1120d2a429214049130e41ac5848520d4422858308154bc852862212cb3d4a34e,0x62a143a6089298c4335aa0218c50890374f643e1a2793230c3c9855af34c2301293a8a28a98b044c882037b2e9c92a29004c07a06,0x120a189c5e858811a7650012a3224b0421425942fc95a1520dc8d18208a608a42b2444fe64194e429dabb0240400ae8549163a,0xa00d997900c8468b4391288ac617abfc9112842494a8211880beae98cca4609422ff0157dd2f81fe]),(2791048,[0x45055e84a08216fcffa949209c2f471001637510a83d601d11286bcab4891159a0125494004d1d528c003347514904a6d20d02254400549d10108801a9fa4a585e84fa810c2942a,0x30e30855fed238926284a3d142de445c4f5ec02a6334307f4164443129548d085097b01e206a17d48822858d4248080f0bd846,0xa891288947a22845cd045448944ded9e4843390801bc5b41193a22916508ad462910a05843089c29a2da1a940460e850d69432,0x2919050553b610048bcff41119284680d6f46e208a85e85cf44d480012dfa17080c95a4102d6b48922873410406127448c45096112402248ac776da0a8c2c2841aa780150b612,0x10710ca0846b63d60aa50a4514e4612be6ba06a0a305c2fe10250446397a4200408f4444304ae]),(3053192,[0x806197a221296c50a1410010e348889eeb93820b06c60a90a5830d275514054a10a080150b9b885288a2a1184662,0x1848b1815607a144147be802200495d52112088221075a89903409141d0a7f80943a0686b6f9128102492bb1b0c4223d1bd45a882a5b9f1442a7314f90a94831cba52,0x11187a32b6d81c446813cac481faabc1f2400b4ef2a544081f3680a482802c11c424a0a0868222201369d2d8c28d18006ae681100173269422e802,0x408d3ec6094b42af6942744c012c25841d108a6081f01a861be7b0e2833120c497525150d3b90e2198cd023aa67d84881b47ac5082045a6d08440b08f2c661a,0x4b1100769ed0c620408894244224b6b191530c18305004c5007a3d212e4efe766384e3d9850a11a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g780p : ∀ e ∈ g780, valid e = true := G g780
abbrev g786 : List Entry := [(3577480,[0x11d062807c7390458c44c3c6be7b023d76eb911004ee742a192e0d72309a2480d63f404502505819e4021e5a8c62181060e1144218af4758d41956eaca001b7fa4708602861a31402,0xa18a2450a0a2198408508c505845037757b3442e28746c5e9280dd3fd21a920cbcd208aa57b29840220865041245698fa8964033b79168972800278e18188d71d886,0x1b0328188a224028467a722004f0e5027107af5b01b21894005b3ec1724801a027a4a5040430aa260c93019f9b5a30a294342bd3b48241aa8e8ce6a8e90e0922,0x2009f5d0020776d4b2f4b504544318f50ac41de9ba41b50930a000704e431410299760a1c903d6c688c56c084ef4e4450ab653e92252144288be440a02727d3a44490e53066,0x2a2c51100f5eec56210430c81f43080b4a0ad33f1cc192400a21d048d04091450344812aa32]),(3839624,[0x11045008159fd8cc214a0811a44e30021fba1a55beda224288890118961492244c036e6d7ba2169c8213292844c202d2fb121acf803f6d0a,0x1429a0445b674a7310a1c94228f1bb2858d116d04506a9ea0da0b938016cb40a906ca569c815274e911196680ec86d017089400427440c1d3e850c433ca5d22,0x4096083955259319046847d6b02748011166c25080045ed13916dc02e36c50900c8dd47aa20afff7b008054bd234c24e11a2c140a08d212ef608a6108820ea4a69110a,0x1210ce23bf605182241b224509291080716f40a996442bdc1d44292840309064203089d94107cf7d46494b410918eebd388a6a,0x50414231b491ba0029ee9820d7bf2804400acbd90d41008fc3a2a1130008333078874ee406c3d0221830416028d09000510ba35424104261a8044232942,0x14814a793c824837222a3d801252cc047bea1400e95d311514f510448d2508c640920732ba1a8b9642944109c490b40821c10020a4fdc0a,0x884456901122]),(2107016,[0x222e778ca14584891045042c119080531e8a8896acd2da12d051d07c501fe28244a0812a24e390c11c824908d93a532101305eaac476044317e8cb11d012,0x45e1eef942d480619e45801824c8f69d432]),(2369160,[0xa136a684b880857ca0ca49f4809ccf611a000addd02547f25dc118a42942883d0054fd0a509628910f8069d0807b3ca1422410345019dccb05141040aff7226,0x140db37d0228163746cc240c50a6bcaa6a]),(2631304,[0x34145048f968933e76c44813c2fa012014d8ebdc88a1c9146c54ce8e889467da1835f70126b906a118dd3c94282440dec3b061001611d122b9f249a80e6286e7a7c8054801493622,0x31204488500d03a64910a1422962]),(2893448,[0x244367ba895201ccafa22a13f3f6c80f3ababc41118e8c458055601305280ff0d86514029be10343be7424560e228e90d34c891ca0913ad1722012f76c7120050fd52,0x20a3012d7482883ade9619112aa5a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g786p : ∀ e ∈ g786, valid e = true := G g786
abbrev g792 : List Entry := [(3679880,[0x10a6798262a086222007bdf444810a3a854b36390248924004e2f8a1e530095fede2041ca12a942cd4011b1d82e30140248424159176b6a00461a,0x6003beba3a9614545005b2fa0450a0b2482243bc41e912822ca6053673984579e5e8c2141599bd1b5002b3e80809a1d3a24c82bbd1d434865044816a9ca1c6060119409036,0x73c9d05b0900905647d48e2ab801f7bb09d230a560a611e91c946851a5564fba948eb97001cb348a92226d68c74848161088504c944809540b905eb1201c1c74ea902a,0x9109547290428da3c8482b23740088469caf44924fc6f74412b128b1ef4113ad424440b741e8031550400940036ff5a8430887e965006,0x97881a05a8c654232a06811144a9022868c284020c13d99d226280401f01a06]),(2139784,[0x3251e1d90311ab9fd1994a0b08e1a84100f43a8b6211f57d082d53a99a03fc4082288a3a10a7405486a2200906fe209647d1b9009c8d41200d9ae42f434fea20560d801af3ec6a,0x1140882242400c491d005e2dc9a506152]),(2401928,[0x1032b708334198bad0a44a7d801d6f50a1820648a1442027c1a6630c07b6b3a624191b750ca4080ce7c00a13d1d9071fe7c8d521099888ae9d89216099490b2511d2276a801a01083a0802,0x4a8a488013ebd15842c00806a7721422]),(2664072,[0x90594e0015db66223eba6300f422cf11a082408c26e80d284b3b8008a5af38a117677a34c45a07b5fb3d2845615f78405888005f4f21cd84800ab8f4e7c8b0558211a,0x1501f02d8c30087d1d443e400c3fed00902a1ac82832]),(2926216,[0x501ebdd58407d2e502650451cc6fed44b92eb015e6e9ce312a445a0019239188d05521410a091414a1426f20161d3902a996a820d101fe3968f2122,0xaa980bb7a48531b41298ff580a70080a]),(3712648,[0x423477832450a4a090010844c9feb912084084a82b664311201ceb213291412409ceb902892836214b42408896e8392516200f5fba66,0x410428c22226280f7bda6104521d921434811000b15a74200428f615426b3940ad292130ee8ba5aa94e49adc5a488dae4815228d0d00b2ce998f80d8ca3406baaf9046,0x25777ec948941230516a15f5d4114aa12282119a275294500d82e428013ebe1ea18a02921484314912a3a4029bf28621296889236a91a,0x5060c26684644c0d550a0419e672902a446e109d32d6c01997d724848110357b842d8881d0f510040d0977a518430469401020402feda886,0x4a906e90a51145020444c92851094fb21023089422540e8c51830510e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g792p : ∀ e ∈ g792, valid e = true := G g792
abbrev g798 : List Entry := [(2172552,[0x4565b09f2d6a098cc80e3a332803182055f64518e03fd01794e6d848030c0a18a42a914149213915a86495001112e91494f00c6cd0210801226ea2dc861b40bf922,0x619e8c345022a442b284a2822]),(2434696,[0x2801a8ed28892526080814b241421105064a2234d2b541041814059163c81494178801d1f97a704a0861294583160684a,0x5287429909450514000957d614428c6]),(2696840,[0x4072bd120947cd052401c67e0a24c57960ac39844b088af3c5094900d79f215285872005f4d7242a967b78e757c82a6084020d4f802107215a4a0b8feeac8285a,0x405410dad3a6161299c793a]),(2958984,[0x1138842f648a184876a2005761a152d9667c874a01cfb8a0050a13a4069a7904114844c02a7cb403027a1b0bb1d8a224a9430ea5b0726ac3a,0x15815a01fcd5ab7206d5d3bea800fa874f6]),(3745416,[0x10c11040fb5008a005bb745244a1f70ea195a154250c861307a617bf90d8152504a1048c20440c7b3a1286703b0c52488118c842912b18974290407f21b4600776da067a,0x284006d3ea920407e083a4ee1c86302061101a80aef69844a05100171bb0446c9806b7b4888ca5a4b841018325a87440afbe6104005c9ec4a40c98d84266,0x582363b214b5700d1ae9ce22c29a28ad0ba229999a2449384048ed2a502189b501e231b8d14388803edd12100737f8c5b4a21c4904519206c3fa0e4213a,0x482f7f5aa03517e81288d2ac06991092853546dc108c0025fb408600182efa25657180618f4a88124dea28a12b65079f0fa804081ccdfcc2bc81f2b63882c926850846088821452,0x98100224ba2180af3a55528c4790ba12a845a50429108c480084088450454c8444a2d12]),(2205320,[0x9283428b84c070ed8ca83a5610b4802b06c942acfa0800a51fcd01fe25001083989561dc0811896401244802949c002f769911408c12b0c98803b2b4a08b6872f6,0x14282101244910b02a0810042270832])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g798p : ∀ e ∈ g798, valid e = true := G g798
abbrev g804 : List Entry := [(2467464,[0x544ac50b8531831cd3472a01003d2489068d648261000f5de84d482833f7c9a52c6098b8e8c4801df0e4ec6725f4d6b1003b93f1798233f6ba806,0x49a82ba62c7b72f947a906344adf6020ee]),(2729608,[0x228026b7274f9835d5df7184c230a9130c2418850490244f6da520777d32222040801977b06c6190a109dceb014c168ed12a2a,0x14406f62340c921d88ec600cf7a3102]),(2991752,[0x28016b9748194282454af4a140852924081f9bc7228a13bbfa74450e50ad1141452201d75ac444200d66f2b6040288b4289301ea699ad4445069408202ae89a46,0x5088c26b0380492c084a72]),(3778184,[0x24230284b08440808892817122823a86889192021a7d623d97a12440294010c1c80220e3e892ce380578d51448154222414c390a,0x20438bd4328a01880092ba1084892250b1474495252c0a24c53c947224358fd94090ed174044afe22dc3b402fe7e44a92aa8a7a,0x524510a5842c0c91af6cd40a6280ce8bba9482d6a23091a3d2e611a4a141aee43baa892212a13fd0a1928a11761d124a41a4a72,0x5341099288204c6b822041fdf56d4538201334ea1a460a09898a0a8cf9a030b0e820431dce81682a24906426cf007d1ca1af5042847a30c20e8a4fe8040822,0x91199d469264944920a2a9d3121a6b084811428443a5a8a30962dc42e19d724ee]),(2270856,[0x101477fc31250543fe407f842824252c0992a8210805f03448d1b600e16d448c01b7ba90a8004b7f45405e7f456460d07c44ce50904c401fdfa0be407f9498940a,0x250440840f53b052804604ea0228906e489211220700ff143350206478d9802bef40d434484763081a024f1f231305cd7e40040036ae8d24008e3e482048147eddd3a,0x200543b50444a4a43026ea00a8c8503014600356fa8c42188d55e3abbaa24e280ff40298e8546221050c3900b009bdd61c888a4204a4bd41a,0x48005f67c120822ff1e10627801fe2246a8e813e230c6ee3802e83449250043ea5ec04a75d22c44e9305061c8d80bbbca08989845c701fe1459a6584652,0x43413a67544430c822c234a944a28449ba4f2429025891170c890088a800497ec22]),(2533000,[0x120368f241224069f6a45000d79a884a420441053946312438c941a7631aa4885a02ce7f93c3ac6cc08a000935b1511013054fe3051c8891246,0x212892184500444d82a40e1a948c1a069103d64bb09298ac027efc90041c9110c5010f4c4c92005e5d42a240b1068c50319a1a60f70a291a,0x248a485008e40f8210906111531356c940117efcb547548504252be8bea807d2e42220fb9750a888a88465f5188c1e6894a44889044a9102,0x521558b650889993ed1380f827444a4920a0228a901181f03003bebcbe4b110cbe9081035875dbd88c2030101025424a4a1a9422,0x928580a506a84884025095284828119d491846844810a058132482602e518e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g804p : ∀ e ∈ g804, valid e = true := G g804
abbrev g810 : List Entry := [(2795144,[0x14d006294ed1241cc9a07a464985d846a64940146fb19109409a3269d4a88295d9054488fa7cd82d28638ec6c6244187ab630d7211220c1128a630a5292e802,0x74094c51147490a52f300215389efb00129b9184a120512682910858842576d428a44b0e9613094962192742d2496922642219b02d104095fd1e,0x17eb2003796bd5152042d69f6e8c01b47a112a103886c4180ebaff7205936fa1a550af200b42a2c0948d451410a3fd4090274b390cd25b06c66c200b75d46a,0x284a9a429f469d285302110419298284246200688f4203eeea21d402c73502505117fb3952508ffdba3bca2912044ca576027b34eac02,0x108fad2080a31fa348d0d0861605089416759409884ca85058a861a4401c17360a44011d7ec81fe]),(3057288,[0x1202930ea88a16f406481130c405da9740419d2a46148540d2b06f17872002abbebc410881c3fe7a01727211a185154281a4746e94947b93a5800c7ad312162d42,0x10f647461991001613b3d25050a110f8328e08039408004067f10438e6f1116b03ebfb01201e413d18a4885f8428d4802ed0ec6462a20a08a04cc211619121a6e5d432,0x920801b8f4ecc228854501cf4ac68301160d9003a28010852a2915fca0452840590f4e8814615a710d116a016c1fc38d1a8508aa144a82112a,0x11108150681510009858401d069b5a8a48802986bc401c43a3b9401a7fab112b622529ec87e2eb6c04ca2866110b181dd14f28e9003adf4c20448dd462,0x94cb107075a9420206f30a1aa0013535288a4a228285048a8887ba4900114b60a]),(3581576,[0x80944f604a040172bd1a3616ac4d27078802e67a10a2584284103b90d42223f3b09181281ee1bc894402788e448912c0a4ce18a3a18ca9b68c6f2d1a,0x10a12b5430918628ed1409657039f0d22771188c6ba48415d9ad462c10450405ae5b42d50d072a46310a0981a434db6f48499366bb84086e4c1072,0x6152821252f91190a226450a07e6f74621a644824a1109d4e12371058d5841043274244420f326101242845134e895804410c7440f0bc8282a4a402,0x21003aa7c84ba1244663e9020c98ea01111351ad4311850596187582f699088d88441723bd21841307f4214430b4c258e49428412c147b4c11852e,0x2289044a0dc88163218e2140958b5303f3ee8d0243fa2a6290aa002056950502420850a02]),(3843720,[0x2b1f45668265dd7d0ea98c9611224f2bdd217256231d0152c529daeb0472aa5a430d14113ab65c00b65d35220641e482a16b3c8b6,0xa97088d514211acff464820509a0a146aae4005bae915120115eeb4a9104488a06c0b5a960c224833f00ec1a683230820c8de5f45a820a112,0x6f9d85e4401466390292005d06a04608e09ed6be4055ed7240a10aa441190744002496c61415115154708915b22558f68218a850641819079602e,0x406525d864a4f490a48810028a748bcbda081116002297239282418a81609fa2460115b98aa850cf728a1182b063260783e8288908a861b03f46003f0d12,0x200de2d84c85394625b446221329292150d2bb8031488504cdea34c0314fe50a8e23eb5a0d71d62a0c240327fa2e98900d9dd1a00a416a,0x22143ba8a0e6ede85064a6043405188a0080103186b12072ce9452a469e95948485809400487b63311084452877256c56a4611a859a6c1222faabd4a,0xb097f5c7904442e020ff9026442338a01559e4286]),(2111112,[0x6119002357b1494162bcc22a880d9c4c204acb09001445a664a09822808fccc03adf451864a408209450944a844a104401a2bd102a5602113e,0x210307ebead4992297a7ab98a42a]),(2373256,[0x1743ca0089bc88491a890124883c89f629151d408a535123102f3791c8d798129f2256405350a00f8406899550514f9d050a987a229421320454151008d4ec0481e63a1412,0x209034427730d6112a19b3c825100617c200e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g810p : ∀ e ∈ g810, valid e = true := G g810
abbrev g816 : List Entry := [(2635400,[0x40c25144223422423428a1b8a0a14414005a8d2b10113ad69335208bb74262892008907ed90a05103623a0460c02895b6018ac81b30044fe82506023618d52,0x20f02fb405d02479c80687acd132402e33bc83a]),(2897544,[0x1019d6d8a2040c2834a23fe6002e47fa4409dcf41e92a004032f300158344ca1500c056f9d929084f9afa0310411222084040495fa7b18204c93a1740de5a20670641da1082647f4c56,0x52291093010b48307da410a]),(3683976,[0x882ccff052142994805a4f4d442198300610fa42d9140810207afff90ae48092beaca00be3ae8eca61a40746f5212c0428d11e7a3a122540fb13d52892a,0x54560f70642355215f509031112419102105029112854409848d602958380524d121841c8bbb19431077d7b4ce9189188208b16907fadc21a66096,0x141a09144a3b1006d969094a30458f2933ad1da5450a4a90401a2834ea9706ceea8220dcdf909688a267a9120c84ba9020a922244272c3a,0x29438ad56016edd111420cf44e4c30c7805ffea358fd7750692281506b204d29841088212a416e5c8694400bfad0320293f54480c3ed42227d30810e4100111bea8210a,0x8b0cc210a89320d02110f80cba8f68aa42222a40042e4894a63e815d051184d0886af9ed6a]),(2143880,[0x3822340c204bef449281b8aefa128289680986e90917c15940d1403ac7a0a3552050828218120b48112110024a750492e00ca324984a67bec003f5d290034f721476,0x488df321016181687a80788085e34ce086a]),(2406024,[0x8504013c3ab448107d1de9880482f44884628d3a629430c011c3d3d460c823f3dd4662203a23b824a0f8a1521506004091a0053e7085288120ba3e24022b6c218a63a,0x184c812025214400271e9d28a1089454c6]),(2668168,[0x1884dd3b22c2128488ba218226f532945047201257082082ba3ea549141480a8db90caa406832fa0860b772fa73c89000c89a2690280807d42240842,0x403f0b228c3605d05c20dae75062241292e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g816p : ∀ e ∈ g816, valid e = true := G g816
abbrev g822 : List Entry := [(2930312,[0x88228840f357510c8a1cd0002f73c3c41efcb55059d47514c605fcf60883297d60ee5050a9290e4410a04a400db602a242529088d004909822212a,0x850510a11b200a6af661de9b003d1bd1e]),(3716744,[0x250cd828916921401840016af428f1bb00665f22c951d0c08d2880651b4cc20726742832308bd2102810413a5b5a914080869529927103321b50c91a,0x81681b4c21401024a1460816e3e0843209383d13aaa3b2116d405137615a0e57a42891062221112a632a8888a242240f0dd82642a72,0x480150fb44082500d300023af989257925fe63d0c8246c940f6bcf50c1084265312b530c28754128f803d9ea00208445e50ec08203fed7b18488f60b0244432b7005c3e50b24140018ef652,0x8636790882c938c4a88a28900a940aac468002fa6a51ab1a4b488d18500d49d11900a7ba46388b9026221285e924984249993010628015b3602,0x1c00a81ba03504318c03209cb0224a2a42fe7e42121042d48ce500ed9e9e8c0dac3a72a204ba26]),(2176648,[0x3a832205e0eb4410805eb36814400e19c8b02a611673d244a942810503524844e6bb0954282d7d05541562d38254f631df51ca241ecc82019b1e9c9041442a4a,0x203f9cd6a8282868a85d10a662]),(2438792,[0x942003fcf42d1482461a16502c9f61a24c630445e1001279d0cc548a48004cb784aa95a571150a15940608990f4cb4a33618e583c0072ed8c94b2601656d4a442162,0x309c46180c5025608403f5f0812]),(2700936,[0x127088004d4d133008cbb46d4128904894120f206d5dd02b08505044a12709deca48c243904636b1254c2448a51877904400ccaea96000edbd84489e642022a9fa52,0x2840429f52200124b51690664f30d601127d2a]),(2963080,[0x12705d010c9c854493a08612792b04302418d4124800466ee20a112a39d1f620217f000b93d5f11863884040190bf4003beb4651455210a0c0df7d13a,0x280186bd4408a098a05d0b8502089002])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g822p : ∀ e ∈ g822, valid e = true := G g822
abbrev g828 : List Entry := [(3749512,[0x178440095fd7a201849b51e46294881061085894889002cb7b38c07f920a194a902ad0ad1900234b94524995274624fac7908601dafd32,0x5010016a3506cc2140d08a11a0030047796852990a10e10265b4c184b9623414864812370cc4eff9280204d4e6812a1003087c2943059248444a480a,0x40e79e94a02bb68112c110479a088505218410909a49358030c33fe884ae32274712801c3b40cc2fe86cd50932bcdd44b0804178d61641ad35c88215e0bec7104367587a,0x4a4a5089280633fb0117f50c466b761314320e6ff4af13375a4c148cd460c204542e010d36110311be4042d2806f174a15028aa4001d4238102719800b1198cd01fe,0x8001cf9c8028491246091ef034ea0841c876502008e9b29a0fc030c00485021390c7464aa9c8212420812]),(2209416,[0x12241a00ab0b5008c0890041805a6871274a97a64a01ceae9d4b522805095501603f36618a4a48ef7a69a99c900ae7a718945a,0xa004048920053ae43b0c25280414d02]),(2471560,[0x212428c3831588382752489203774d8ca9028632460da0232ea39a8a40c24be8c2477058009d9a86316e61dc4220e4310644120528a6611e4899a683a,0x44a65a9120082898d3e]),(2733704,[0xc7400d0623f02b4289648a0c36286497ac47274410a309143211c3a80529011b21d6765a4ec7756d4340d45a72f4ab4a2c6d22,0x4481c6c474aa920062853a12a61409080852]),(2995848,[0x614230605014081204459e4085a7912b0b090890097c7e82b90110ee912b08ff0e6c022492beba835403ca9e905045c9008b47906b02117a10102081ae1d442,0x488cd89d02075076192480860e6c41132]),(3782280,[0xc2854a0320fe9414430d08510085fd09860c23acf68560e487908ca228327e80a085200566f214820a00a890a017903ec1a500687e862221670e9050a252003adf4e53ef9240a,0x10a09123250cac695b75a272304a51b3f8d0a844e6c1409489951421840053ad44a2084a8579c461162400b9b94351118007ecfa1881503287a,0x485a7ccb4062580291409492148f4a29d046a00a085e88b32ada028a8b914b4a9081148952019b1ac0120fbe9b589d053cedb64a84229eac10850024021b4e82e,0x9016cfbd0a80494e4216499042aa02aa0a062fdd8498ac03e8c11a140802a665053152d246788a0aa90412dc1b3191142100addd432,0x1414b89056610c321c54754a648bf9e1d2a100b76e4a25141950c518100834e442])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g828p : ∀ e ∈ g828, valid e = true := G g828
abbrev g834 : List Entry := [(2274952,[0xc098ef42252884064dad40406f532290a820830518206e760044ff210949151211222924c093094a0c31c8454578806387086b8e21c500650083a,0x44512218511302b6d3ea086314013ef0822c108a352628c2405b67a86308d050c5fc451522090704065d3902c173d9ca0622918eaa2e40104a,0x8719322a4239ef803413a5644300932833ded18882187b918949e2f0650124911112004549ca1101181d08845029341a2724c22448e1c92e6,0x4a149047c5fc8372176b691244ab990ce6429ab4c4a8352c12b5ed69a0889185868222a134a9402043a8e21ca7cec48449055b7940508045fe406205fbba1a,0x28160a82b40cf4091000b1b94292060a5a2aeba1208ebba98a888508482012a80d8a844012436b501719d7a]),(2537096,[0x220008f5aa4806a02e9088282444910a128db71e428608a40aaa418a06b5174ec880028869081139800935a2444204c5390a10360b400370746486ac9ac31888da861140a,0x4a94c114fe8292820c28a4261d3df20014c74ef420023e61096179f222ea4a8a69ea38d0c965f08035190c1d05014a12292020a3639058f6811f86a05a3f214a,0x28228f185008eb4fb15cdd00c455fcf19d76000b6cd948804603a421062fd4184a24b58825573055100758d2bb41831eac20ac8bd3994a1ca1413d9be1057541016862c2a,0x8911958f6aa422a15a226af9ed408921484c8005d0bb065016e584112618428e663414111494229c90212860b540818082895a,0x44124e45aa09243e44a8243dc8d5143d890430618a8d43c0299ebcd4e0ad443082802c282b2e92d02]),(2799240,[0x491d444dd324420634f5c225069092fc015cfa0a9787404941208094bba5b5234d8011b8b580b10609058ac823ae1d239400a113a62a32b812,0x8e856a590a1124b1ab8005aed32246144510122fec72a1092795f9054a7029c00413d192908100b6fc8928803161ab44821e98045fc208e2490a3ce,0x2a4281db7904e42b80c302144854901120090aa965034045a00f4ce10811f3aa5b20601bb0425a4d4022490f11a7a844ab124171cd1a,0x28a58950b5649201c4408e0211a42001a2bd0a940c3a4f652a12004ed74ca0e21d2446824c861243b503084c60085b421caea01189b80989cd2400b026b5890362c7639800ce5c82826,0x86870b81e1084a1925022045a761111220acfc99ea20bd9d94092b4851bfa02002009825f442]),(3061384,[0x8009c0e90e80413e440954481155ca9180450d6944400a81a6722adbd9a91b500635fc885287497b4579ca8301a489b4590ad0850a62969182102,0x102fddc56de50054dfc8e1329c41314fd04b8e080b881b035a20cbbb401528d2040cca0418036e25191400413d1ba2170401334f8e,0x5255b05a920128cca14840b8e61809c977c44a311448d978a289d7783d2003bc3b2cc5302f6d4bf28ab1d51018e3d4a405707292203ce99ac0920a9b748141412,0x861001965d60610dbe9bb11286d5dac3c803fbe413020b82942407ccc9b2d4c0102d51a08c469ec140d28219ed475288810751518d7ca0125fc874e050210a369fa4ba80689fa02e,0xa2244150892814496a00a2af736a1928a0043367d35980820402d968d928119002813f181fe]),(3585672,[0x46128450d231c5b70c2414b90671d2388c80871c38214c4ed043d2492250863f47468821a088c2a0a4690b80122ba21141c0a,0x429d30c307125bb15a210008b4d6a8308c0ea322a3f706909863110950dbcaea9a1043611b218442d35f44962b791e18e7904cf101079d0890a0280293892be84fe492422,0x28a0f343d214291015839bd148d2203380202df10f487000470d0bd4c8284ee41170d1414005dee9d30a0a14016aa00de5ae495011401237842922c4a,0xa0d8d69484019d740a904a092c1b5ac504a09c842234a6161c4e5b52c88b06084942440e7c7fe2275ca465235843404881ef7df436,0x28db8036f6a1923010820095f843441155424a0a00da3ea08212b30604205075a7587492a82120c8cdd72]),(3847816,[0x70972900a32bd2004419bfe8481d39806517a1518628ce8404018408edad98a280681d0a30230a02c8fa1d4048eec429845011422522828904a9399bf481821122,0x490e373ba726134098839efa3341282860b9402a61e509542846a2113500853a3144241862e106480557eea12a50a19e46294a420617940d545ec4a,0xdffb4cd4002d76c75403401c84520644fa319ca1a1c48a042efba8063158252027c6391a92240888a35cae7a84143505b0848119017222059c16a2c2282263fa36,0x2a209000943d523af620db7802a7ed002846038a1c60374910fcd74686e4600a93a8240ce5d884938c0e80892409c83061a42c8b00347ec248021336a35252442e,0x1086670fd00803fa7b06ea020c3f51e618a0214130b0a8c282d13f83a30c4826280d2cba0885d2fd0285d830808843f7619401cc182806a45040f230400ad2f210d457622,0xa44a281480133750c521906481529d20a05ae594251001c436088c45586200a2ef4549145090146e72258922c78ada228f510a00d584d80a0f44e9812,0x3142065af4e48208ea1251da8962122])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g834p : ∀ e ∈ g834, valid e = true := G g834
abbrev g840 : List Entry := [(2115208,[0x88035ff50c041485422851450c254ac242208afe428400226f4475148e4a28b0a14053fb8429114324c832889c2035a950c2485066216ac228c6,0x500f0be5ca017134a911863b54744abe45320941a06c4b06ebfb68117c30091da8444068b1d144a5389a6944eb49221f7dd815282210885203dfea0c2102,0x29cfa210856fb2921088a89125350a1aa205ee16c123ce6e20851498a00f36d8298056f3a81440055ae10012c1424d024404e474e4a81e61bd42251af480415180477d6844881817cd22,0x4830a90a88c22248806a2610166084c00f63d943e8f28490b94f78641413200dfb7a0201107510a281880a0ef4a0ba924099b648426133fb7a3987fed142280c1dd100a,0xa125fdf9a555151114091af6793b55cb5d14986941c297452804216a5222b2504e]),(2377352,[0x240bfa33500a1244a88a080140d69ab4918899141001273a0680918d24024007fec20650080497e4e8dd3a22a48c044a40101a0eab2fd01012900368e8a92080d67d3a,0x2054ce568850e9204340082f116c76300058dd41244569462c020e94006d57302100d97d1baa61c4815b43a4a517988802c6e95265b01a9f50443224d22,0x8211a4a0b205b86b032ca103c4a0f55601120f0e0397a837f3d0916a30241e8d4115159003d22481589d1632106de10118a1230c07a4d02814802964d472,0x54c6920e0d20be5e6083060a9141433a412a18837b34308f9440198f64245c930ac404b0dd2019004e9b4020a63c10445820feccd60e202e67246,0x119cac6b89209040d21a4cd6924031945ca090f0bc8485014900a48f21ca67a]),(2639496,[0x60b5f66014986162fdb21424611eb802d3f213280285be8288147391883cb5803eef57a19a5ea0098ae179d1311280229420545fc842557014b53a1a1128a5261a,0x4096ba80108d0888a1c600580384392429824a48ca5a7434480da844e4d6e84ca0208a608b18452184a408df09b0180941058d6,0x202c0f90a0045806b946c2165054c5b04441dcc01ccdd73488a5800c31ac3850cb4616090d453db6146249250e1283ea8a361a85709da044cf4513a677445060c578f9cd608d141a,0x104b3f56680483e286a335911844cc80207f613a16689623f01f2d50810c25b121c8110efd0d52200820148df4054c040c2edf2d535eb6180ca2482a,0x234144d7d00f77ca14e80371f3040811024c28f2805dbd2e86a2b6689c981f34cec43140b84e850c0828455aef61a]),(2901640,[0x14a098449052ca08500a05d2fd3a488862898b1ea04dbb485c6ae42a250046224a4e0871302800690ba7471c3448020955a1440130bfa830874906e,0x12e1251c881bff4b02b04081b108a0316b3516922179ec21e89ada14910850422814a0257e007eda1110a5450092508cf4ac3a2112090a,0x1000cdaec95233da91350a6b8c004acd3222c446a04a808c49421114cf772110c241126422141528a0ea4906324901e25a804a18422eeac32,0xa0101f4a608225635189100fd01c850b45048a131874b4785e88adc60422065504629a9065a19160c924690c103880ae379014600e937908335ad72,0x960d0018aa43250aa6525122a0b6077cd208c80b5a4d9c2551d4ed1a88610a02a42802]),(3163784,[0x4241e429c3e4146aa09e1c9019902854480940249703200cf7a294c22308120204a4a222c29417779202231c10528496230a844445086,0x2204d38e903f7dc20089500d6be28c23d5bfe7423488fde808ab2cc0302a8a9100115fc896a58125047c402753af621101ba4fd3081006226ee9de2215be,0x1126a9ba5442280714a682e852232195279610d41d797468b2305e1130954209f2201488c87209478a5b68ed886240202a898518d0211a,0x25812a02b52fd9092450006a5b48a22120290610e10616fc69131200d6df25498052861a92444cc421466946b82608634f508049408c36f429425687c136862,0x531d414b460b0d708e1d3c4814432341246aa34094520420208f117184013ebe62981fe]),(3688072,[0x1128e48511412208481391289764ad000a999091a2010e0ec10b27d2c0a482486923586143d00fd0f61160ca18e42e9688c8140004acd32230c91a,0x2420c280d56fd0a14020d0694a11354b750e889c6292a11c810df132c022512683c300341e217a11510263f3058dbfe00761f30314242210064ad4212c0111058058ae8c2240a,0x1082c6008afe98222d61b4768308223190c34415f5e286a410a4a9893b3a16a242485120650207f02d089538041112350c4913112ce2751050402af7436,0x6b5f61da819a565058a421040f969850ac2767242206c964540620f357661002416a58c22202e5ed4124400c53d29772fb088c14430406c3690a002097f2d1a,0x242e2728c1128506884462fbd606c9541505345a950b2b685d2060ac608cf4442c0bda3481e8fe500885f912142160ac400a0e5a47e40a3475e901855a26,0x8f2710422062a64222808d35fa02b12888a1aa0a874ad92a6e1751e941aa55d0c92245181401b040053fe42a93e47a6254a68181d1284005d6f4688a62,0x22568c0d25c8ed1690a0822c32])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g840p : ∀ e ∈ g840, valid e = true := G g840
abbrev g846 : List Entry := [(2147976,[0x22fa84004c1fa198c908a10422c1990090a680c14001de1a9440e14f608885916b12851514e7d11a9c0121da444856d688d2483a110942142042c3d495856,0x88a4190ae47a80c2272a36505528274491a0830a22a58280f8635863309d2dd8248959048aec287524a8940777d0a08141206488d44a4a0c48208662,0x98c88151b6a1d021444d096a2922452918492548031eb44904444c82a10a321fec84241f0fca1d2240516bca0610834da84558f410485920414154005e7d5a,0x22e72ea0a81942818ec4403f90baa1104771a84450a4a124650611784d928b34c01b035a924006c2e8a3148141110803b9fc8e2a15250241421440b27ee89a2e5b9142313558ba02,0x50814b82d4b2800c77a465011068012449450cb990851034fec215802f2f414960ca402]),(2410120,[0x511c448455446b1a94c20701b7b44889b90a94012b328426194c0f03d849215611228b049844b8b502e422c638c52880b69860012ef5872,0x211a0490a151002a4b609114e4f1422b9f4ca18c9427108785a74a08bc208224e8f67a484145714eba8e694147b4431fd56c274155722c122000960d2a,0x9412b40eb36c765300401645a864980841232113135065121020349862ed28211a3006b6cfafa1064b5e42a844a444c682242402,0x540414b51004326ca4d067b91b14a7fc804460029c7a0331416805f86a44a0078bd5a80fb7dc460426b238e2311a482cc15d3522409dd6f0660631e9986143119007ddd162,0x14111220347a351c8a13514db04421016f566c0648034e5ea48295db21c938930b420898906a246]),(2672264,[0xa14192809d326a35254348920136dd8b140c1146252020060775064a9cc20a0451c920291110355190cb3d15a491a11511921260d42a,0x14382148254f4a4729f61022850e91001f86ad21080203f500925620a00aa2ead24002bb6a13227410812322c89a0230501483adbea82c2284a2a542848b134080150c56,0x922504499230003e3744123973f6a09d2402e76ea12a127b7b1124a315215848830e104442824a2243088800228f4ec546dd12154242e6a1124b42122,0x3005bdd512804423877a39844a22410a103857908a15080b49d311048319428462145a5043a76fd451349b0524a3ca004e3dd2520052f7618adae422,0x50a45ba810024a298624ccd00089fd0b1238742828442114142f4450442838c6]),(2934408,[0x288a5042026097908c9410c2109918505008284585440776ec1410044242172b54c4405cbb364a00574b42920065ad84d016c03a0647a5941c9102,0x14080b39fd4a686312090c4b1aa208540a341941556ea25a0298fa87504a31d4a2014df50a82197d258c01968749103f30d80c8451cb134ee6f416a118842802,0x5f573096429250b1eb7991bd54114644c68610d4a620990280454ce4104060dfa81484008b7d2280eac5d1520243f50281133287e6f7404809a4e422,0x92c411eebe885a4539ade802081069983192249134a7d2442601f01a36824c192022e474734100fd66b58827914b08819774216aa012b3b3caa429222325cf8761a,0x2209e47e102600fef082b1405bdd8562585520a00912416a1f428c360246041121c902]),(3196552,[0x28142a922a184a92c100d58d4920ebae9a9a0082439400d2190952d244554f60094549285c71afbf1095940a48efebe4884ce,0x20245fd084a00b01f0c16944a176add516644e884001421a04a095c198892122120364b08437676848c24822691123d92182064a0fce,0x24324493d7c034af9044803c53c88443421e1511801713081b844a0834f6a197a44e5228b6628c2a934005a874c8c46000a1d680a243a24804c2216,0x2b004820bc7632482051ac1340a12e21043d57a4aa08e87a22040d448040595019ef2ec884e3ca024c51e262e12fa5248900da7da744802e9dc822442812,0x5027be921da284bd120abed310208e821a28445252c49050c47d8106681fe]),(3720840,[0x118695a4a1121593d2a10145dd200308d0ed7a7311584242948ec6f4b8a838b237412cd00cf9b508100482d4a48a5e9bcf840548010bb82089203d2fd22,0x8212844ac21aef3840d0408c2881083bcebd3a0404a1065b0822252f49baf408c10503080fbdc004cdd3a42800062dd9c482520441807d2de46a2027cb998952,0x20174ed0841a0ff90064848d242a10bb960949ad470490c4941480abd4f22501b0a352c1210a40a252004165a0220421c3c1e8a2d5256,0x4524ba456205bae7a874a141414c19443248850097103379b1519015579a00c984d0cb269150c2144165aa4615148ae6e085a,0x10889ad408c87ca0a2513c3c1064a05045a92ac80b2502848892318e20e2c9a8e44802d7b40248df2816149d824612114a01283334ad0a842280e,0x1129748309995421bc6c898032b4faa5401896d53d443205809128107d3f9a748345f285a63368dc20618200bc3a25495504610a4a30b0444400848ca14e,0x2840385b481950b8a02d036f68086db1a206])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g846p : ∀ e ∈ g846, valid e = true := G g846
abbrev g852 : List Entry := [(2180744,[0x18a26034c072458225f679224cb34112392152007c81b1192141c434a3e9a923313411248018c045b77b29582054e0e924c3339f0822,0xc08a78c0beaf4768c396a1ca902d451212cc8ea089f7d2448a15a4af9d9d132884ab3759b4ea013535069405f65d35413aac00403f874332bd0c34d2cb7768c514246aea1a,0x880457f2c29315804420c86b128164303aa90212d314542301d03a822c11353208030ff468fb0e00fef60aa39e0f432a802823d40928621059d77fa402d82e,0x10a2c9665a82c550e12281056ef5e86940374d720950444989400d3ec031de8d28884eca7b2542bfe23603114a08685aa884e59004c82004e3d0a3204d42a,0x502c0fa49101d097508875bc2094849f6434119284ddfb80135b549424a4e5fb51e84015c13a572102]),(2442888,[0x1088b110c1545484206064c28b0822500aa1150380db7ab4913341345840546539d1824b20ac44a08605ee6d32108480040ad14a,0x922d442550cdf1a36a3a0aa1dfad29a1089084040aea1ca4b12845000ce3a02208ad8ad748462a01414ac4f4263044b0a304a2466a0990939123483406860c06,0x2806b1f001ddf4aa1868804a45a8a50d87908c9c141aa5222494a0da77d19221845395803e73a2a48109da4a0a547b9bad520d0311e284100040c4023c4e452,0x21429518ed7434200dbda9298220d011017697b04c46190b763914a4207915812800ecfd138c04bc346414f2748885d3be1035208d9139940020196b84580a,0x3a051a48540603ea512019e16a25a0b0bb51241a4d941130399b94084222499d4024019d1ec49095df500e]),(2705032,[0x900540e9041a87b092631544698e22664822a024d0253014130650b44228b444e4401d66d8091be6f0033b74c560a09485042dc3bf309248173553a13a,0x134dd988039f3408832d7c08a4ee5304a85010ea25138424b92208ac186006d05c178ec2a48bcc3a0962c0a3082b06c2610600015cb8a905005cadece6,0xa3d914268801afff43644486456c305204a97484c4804205d13ea8a1031f7d2244a40b51db45852b02290984ce61828b085a8a1224389f274a012b321506a,0x44982180842810b94491207a27c85a408890b0488a84f703e6124a0a052250011bba52327e7d3c5a422400c5023daad722c6f31d89461c301c8a74a38e,0x18048204a50a11095a9a375491104a2414860509410c42103c41e10350400b37e41a]),(2967176,[0x4460543f180475f4472a0280a85d1312c3081e90b20210c440ccbdf66008f77c701fe4095ff5023614221028936181148015547404c314612a0a0cc90628b28424f9096,0x4479108993160ca007266505481b0ba2125050c448f998ec268602312267ba36a0141b8cecc730c49002c2b20483d2638c0db6352840089afb04aa8a2c0a,0x1091b088020f7529508566f0018b7910ca01d35ae1800f04721d84089cd4591050a420850a2617509220846761e6c520c77d0121c1991461193c0332765b928d004802e04d0a,0x1444a82266b080fc344c881a07d3a44504443deea588982884c93b344100d05b6722211fe67042449001dcdd4a88a4912200b2afa6a171b2003a6f68c18001997ad301fe,0x4101cd3e8a4a55202809e134e920028f745240a40f0a720a10769f601225088494152]),(3229320,[0x84daba34b050069021e5a9b010c1d865284994140144a212312d89a2348d05420d340d9800450f9a4826d9fd9ce10890339b0258c6340b0092fa40404004a63a4a,0x45e63048627a15a2009b1b68222ee6ce790041cfb08a830902905cc3b34601065f48052c688299120092c01834a020dfd0a228d1186ca039fc6a29888be,0x223acc4d1b485128216ca045126625192282500815a7282b18fd077f2a1402401fb74c6441010c3e90880015175a983533a2d0d3fd4255098890a036,0x5801086d9ac2fc9f0812301087411f3408031230cf7b405aa29858944d600d69920a515294803e11e9d2837e3c441459a801128ac880545d82a612,0x24101c8ed1048a15110881068bd083e869235c2012af9d19135b8900ba21294221648c8102287f481fe]),(3753608,[0xa3a103b84ba55d0c4902308fac0a0a42230b8960aa42e910a0065e1fa1e10892a79400184b90c8842800cb70d1904fae501448093cd290875413f219102877f204452e5a58b6,0x12140a9d2c01fd410255140985050428a09da29a9839fbb253170b490992101345d195120ad0689e4a16a109307530dc831595507947a681a,0x148c23510852419a3d291805d7eec022240d40d647002d9f40c904108decc11006731a226210a01902806421c492e44108c6ff4d2801df0d720814009503529141a,0x222561f7d2a3ecf1421284cd6761085019bddb3da4821ac26b3ad55281086c0c9550540ee068546fd5d128028b3a5aa10958708232148a11f203f540444a08fba1a,0x2872eaba4a60045a650b6240b91d4141000923c206f204b32e6008a3254012afe41da96a09e8ee200b69d84d205564f44482f97506212c031013d9ed00580a31ca041431ae8605e5e41a,0x11600a002a9cd96ca86aa29cc44a5242ce1943d42db3a0091810a1242203f77500888a004cb4113168bc849468207250c408e9a876,0x60db43a75103a073d02a4a292985812])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g852p : ∀ e ∈ g852, valid e = true := G g852
abbrev g858 : List Entry := [(2213512,[0x3e9f75122857201273b86204096b9228387ed7266302b8fda02682063db6c06ca4e2812b0452593a27891520284b840836cd18bf0ead820888ce98d4091422802,0x1005b01a35415dacc2188c89a854650c49529861284610190a09280253e4335a2037f7c8322140a820e7a8b242a0011d1d0812a444a0f5aa9aa5052bbe42ca2739344e,0x2012df942c48302aa0801efc6c021f1804f7d031283e39ff41061244201cf5d864a312101b65fa1494048139dd218a3268068d14085c65fad1401fd2b904c4417f584051d66c00b03cde,0x5060842fa1243b1424026d1e84a019cb988d49d90aea7d89188010f8d84cc48e495298b1a95384094c00dd86a2c9111248a0958b674d6,0x10abfd0b0c42d0205a9545482434a141d10efa8b6608124e634654018c161024aac2b921feec346a88501106ad17a66]),(2475656,[0x9220653f200c48e63a04a20734350490203792fe412551486607d814911240c4ec00810d0a10614422007fc9842d18308012c1ac34a508a818b0c0062fd1b42836aac24390ae0ba02,0x28520050801ecf46e60050a34220e326a9200f07b562851428430012b9e241087520754c6a4821772008405e40b99114b4a0558251ca800518d4a,0x25a95d411604c44c0052ade242b91e8fb931ff3040a0c754222a1a3088420147a1940511216080786d42a54268b1cc4ab0892a07778d412,0x22271e0bb09110420035564275a03a0e3a3a41369943d22884d025494f44407e4ad20c4ac1a448398a692a508388a30820c2031c3ae5207c35f98e1d41a86,0x849946142502a3060c635a34ff7d0664811104839601c43586a407ddd190a2833285184617c80a]),(2737800,[0x15dd808003533ab5a0140b68539200129354c81f1ec5a2801506ab0ce4422dc5a3410145808203f230822a98a40291a7465048114842418885cae412,0x1a01003a2efa688a0942751002c1468c4a84a800adae9642d7fec244234a68101b9f3285a2240f19a168444cc92108f15d41a8710ea10889474867cdd9c4750cfce,0x2007a3ea526430081038e734402481019e7790a1513e8ec0157ba42a2200362f400828005bde40842035edd5888266cce44248c5c4d88008a5a2440d34918c895be2fe8a88850c256,0x11a9eec484250050cf5e9791601c23d72844aa0d87b00220091dd012411491e10010fad9e9400678d8c480b5df082a490152123e730024bf22cb1d07abd4d5a43c89ac10131f216a,0x1138452110894940e83dd90c601b512210b89b298882cba6a6814aa6fa1392ae832]),(2999944,[0x218271bcf9028b02721222a73482476e00550e8152e44208ce00550e94a40c212c30406e4cd2a92889198c583883299800e09a555791745020a240a,0x51062e74405741daa0606f6208801d7bd291010c9c8022007427d0b4c812bb28308925054ba1dc04448911080f0a751e20951fa48848d1eb108620a71d402,0xa200113f50a48c4482ccda695a086284e900083fce1fca01050458fc84434b6d00224308246f9829264a85c908504a82891f2843663d4a5004f834912a8b303a,0x1523284a0f591da054a404e6cd0d07150106bba9d3d9824418028679101048292615a414b2d1a4984f4852d5200045ed214cc493a3fa9152101147a881822412,0x11800907a948dd042d884a3a2288c0695d98891098a2588456e4e582a442]),(3262088,[0x11013ced0ad7dc05f26b12512c808fb9d3568205975a6503a15a04610a4012934081a6285a1b5d1840a064903e7728ebc08286a97a114114524982432,0x509d22ec31153fda3481e63b64a481b6dd1e13472162a42a3a97a04b182010a3c8e65a288a21c429d0f93081aad801fd3409a0200171b2878b2ad29c920071ef98810011b793e,0xa28601cdd8161b17005cde45210bc636c0492d86a0d64c21e25af2212a00c624e8b608d1ee4928a253d2457ef99ddac81442411bb4e4891201741d817d00999ba46,0xae7a83108a828815c5ae0802bce8d98c842024b1d153528a184a80cea8bd9405d64d800db37e7226481c3000201690b111d0ed412,0x12b3ba0ad185189268132680224f0d9450ca4a25440567c8082a103b2ffe20e1c732581fe]),(3786376,[0xc90194c4d4b05abd11139242945a443c289ea1223a04e82333ca0d48a121444932626108921514104ec26a2c4668a192804b92e402209ef9a518a140202a29fdd4112a32,0x10f8b3a90850c5050a4a42584248a05a07724e80ca1390159ee9ec2208719025235aa4314853d185058a48d1114a438d5f9086,0x49d01244827648dcd56993e5744824510629c9014ac3a38e6ce0121d94011234433a29042ee9528a618a50960844a184ccc540604540508dd42,0xc141ded8284284992444872008efb0922280a204019847d86900704ca14621dfd8d222b23424a42e5520948990919da8b5608c461094c74600c56d432,0x1d8790a1a605bb3681d0dd17484542c210c40f13da30c67eadc88c0e88088c9dac890c928456508125141082225b3d2549292c735401184e8024313bb442,0xa2411a82004e05b352902104256c790a1a1163c8e4405203e850844449602c20a0a28221081f2800bcfe862082280928711141b2c14a290858b286a,0x11d39ca10212002e4ec14302144240bd2f211e])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g858p : ∀ e ∈ g858, valid e = true := G g858
abbrev g864 : List Entry := [(2246280,[0x94bd2c2a9112aa50a419e34b06860442849850ac226144456c9112091005c6e428a0c04408608820f24d7a5060107561509f11003256a0442129022,0x2824638418a7cc07120810ac7ec42258e2838579221038bf29020408454b5231e553c2018008a0400878d9e20120b508c403796448124200090fd8ae,0x94528328204a810bf6612a292a4908063d7200802a66950c119505075503323d864801ddcda1c888208530510b0245805502997a02e8204658d02,0x410ac20206952765d604254819539c2141e4bd324a002408ec26082603435574089028840d763b140a0804905aa2afb8418308949e,0xd09014294009201706d2a50aa2a0802020f740fd4a50904002aff42ea61e43c9ca24b0c888952625d2a]),(2508424,[0x2f4ba900894d90803fb67642488a0883707408480b0518ec300132fb46482c19484937fa6254027efa276222166080fb16942668084422484046f20188d0952b6,0x4b044a002c1f518a9410090a6a2423ade0411d42a281feff52102f670829a88fbbac62816e5d115a05eaffa408c5000c11a348719fa0aa0fca20b003edc212e,0x50481248a420e471a291102b0080a4521490c9080facf9cc0dc800a26d3a2117248182c134a1845054628465444a909400a97d826,0x10a5a1118ef08a18cdd86246a9f74e910958e186026159bae900c805f4d84e5088430cf110a803be2d0a3cdfa5148801afba844454163722680a,0x282224c92da12a30d2401bbfaf08462a485c2951424579ca10407f4d524b0010c01766d12]),(2770568,[0x2086d1d10612602a1dc33518e810ef7427281015b9804894a4807c535aa45b240bcbc764300510d1141096a50244228648902ec2ba8550ec05a45549940d3ed3a,0x10a0a8912253930c56101097a4081940c0a8471c2108a61085618dd4b0a81d26127410913c00361681e3101833e428850a88d47003d1f421b7b45802,0x21405a0ea5e8a9428422009a3f3094450422823724a1441bf4ea15942e50865bc968a08821a0cc8528fa22900298681006500271790e082c1a,0x6108458a9bf00cb5ad4217f4212c325a0104eeb1114b120a5d7a5a90ba96a989980290f4d411830a504240823d01528071081fb65822c819d13f992f7e0124de4ce,0x10687e6838c1419845944e004abe81804cdd1329146310a1d13aa0a048091848c962]),(3032712,[0x9288222b80563f20d2522d015c1a64984a7a8489ee986a250a0c282a414a200ce3a05205108440836a002556a1d2552b37986224bc210a,0xa3cc81218400d43e828c457d191e6d80efad453a1ca3a85460cfefa31bcbc872181121d14058efc80a2237d6191ccc20c881cd21400a75a8a64980e50ce,0x28b0820412314295f6485d95c95a8505040a53efa50c214012282a02042142850c4530070e5d21c6cbe995391828e118281a4ea744ab246,0x7c475ca43a4c21802edeb843cba12301e1002810ad3020ebba60c4a0d888001b7bbba488488c493443a0442108d12a0a200cff7d2d6436061a826140a,0x24a2289869403eb13482509480853cc84c5c3a15229b642d2ee6a299238a142c81a]),(3294856,[0x8c2c64abe918908a25012c1021a1b15042d1121d0c0924a86ca08fc25bf920c49d5014dffcc9269c98198aa32373dd2906180c75d132,0xc11401005226e9088c711f7c984092a84d22031e3dfda362445356400042cd1a240f974c304190bd2230440897ebedcb82515dc55449e,0x2003f6d4381053d2b218840a012a126ea150a398afceca4e2020ab5c1f482749242d540d49e88425286640680d790732600907c9d10564bb09020695f082a,0x106eabd09228a716e9d3201fa791c9340892d4a28180c7e47406302242b1913a1022230ca28de5417a7288848a002a53b06e42850c03d22,0x2428463d827515530cd10800316eb1d4848e50a02c218e109d1243228287881fe]),(3819144,[0x28060fb68616090a4c4298c90f56d284141cba2aa84402b46e92c2503133a322852a0c623a11a0488820e95bfe94a444080320850a6a,0x42772ba42c20409251c302252ddea0191205c405ccf4c450821a47d4018a0310cc12400581f508ec5b982a9022534a0069ed12512510497d100a,0x9184801d53a414410900ead911be1a720dc7a06220394b40d8408e9ae63a0c01346f42128614731424524a7d121090024c890bf48cd488601ce9d8448c2118632,0xc58073435910507524481bbfd2aa281a2225090243f51a91163020509e30be10e0200a88297b40c8446e229ee88211a,0x289450c22149110c581431200419ca16e81997e849222884a17b28220128022b34ac4257f6822905c881178e8c8b9880925f40c22083a,0x18a8ca44943104f937ac5040044f9aa5403aeb92092885401517a81256842180418a1344b681020c300fd7ece5202915a2514a4880c96,0x5093645fa855641d2062dd42a5be822806])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g864p : ∀ e ∈ g864, valid e = true := G g864
abbrev g870 : List Entry := [(2279048,[0x122085004450956410c516012002296cd20ebd7529a96d10432154230460999055d9ea50155bf22529608940444a20a013dfa06,0x45432a4a8b021846f1190301036da465301d9798a48238744480efac8502a920ea0c1444fec0a52449530e6494a04b8d442,0x44ac22454dcce8928189cd94e2282c81ff3e854c2282488667638c2e6262800e82b42e10d042516886294114267500605d414141a68172,0x40036adab524a01a99054919c29008f6464001e4b6124900b988e438a6af32510861241089c40120b940a4a0243050828c1c8246c3e4cb2000f15d3a,0x40894ba23068c5b0d8ba8e80073ed422480488ea1508e535018008e1a86500d86348124801b3ba243df3801e6348e504292914084ce218413d2df10108784213701c018d7a7080d5272862,0x55222b9ebf20cc4060476802206f65a8c5300a61dd2d1b21756e90a15b100c8eba012204628799edea9d84c1648a08a42e7a0b500824fa0115416,0x228c10a1a928080307dd8d0a]),(2541192,[0x347f4150236e892132cd33204416cb21404046ade4131a1e48da29ed92002335e521d1c235a535f160ed54151258b508c9416,0x42e37d8a24d054466845800940654a4998896400c1d035d16062c5a30a1a0ef544c1611022f6c32a469003b0f61a400553b50e,0x283d22f46100f5be95230800713d08c5000465e43260a010d472d02a08c007edccd4c2322e85486408ec522481010f49005647254912c7a8437ac850c924e3150d2ad68ac4805066,0x244641dc9aed02492d0d3911586463083119a94485a4c669c23123fdfd056504861fae51005da41592213241cbf0d0a58a81a639ea1d4a08900610b0010a,0x150c5b67001307d2152c2246e01279ed0162f9ae5a911dee761d2831101a8f6a1918e5a007fcdaa4c2069b5ea925c8a098af25d2b280048ed9a8e46e081b8803daf442694d52,0x521481cfb5686ffd608612a409a9a31169e3d5bd393131452097ec68d88c3010c7724009085a20827c0e64a4902084a5a101343d8f4b000c0f1b0ca0018b7a7a,0x450d512d51c8a750c444a9ce]),(2803336,[0x5054042c06081b40a022874110851898804f1d0b86eac802288dc0b24942f4a5a1fb6612218c25035febe92c2757d9c8881d1afea3d90db31a14485027ff632,0x22250b840bcfde908678e84ad04343c832740b44258045b2c0588d9a8801ca974e844c2150008cba06516202114a29720212a501101a211d7a,0x20092ba53180d503e8c840b57a64a04603072880039d68890a10222046f7cc6100640096fd9a8c10b81022b488d53214192974800c41d812c3e699d0d8532f6119472,0x2b0227e53522343d980fe9e4324980901a9dd120d11d3b0c24784018bf214023088c88163a02393fe44a4eca0424109510c064a44682a,0x1805b66a0a084889090289737248b684e37800fc3409410d23c8221807840d2825516bee81123910bf88a00e64bd3222431013a8b51161d27270114b469b57884813a04218a02,0x143104214424814528176dd4725449e0fb680451ac4a00362ea80c9801541a340992213c1435548cde86040c0f530fad4a40887a7bf5099098cd0895846,0x50428631511a4d1dff512a8a6a]),(3065480,[0x11410b810d391c9237609528e0400eb6faa48159122d2801db7c80b891042822b0288894450a52609a02140c5ba531129600a4162,0x282345bc298780158fa94a92301193e909602ac2867a8cb84144528622a0762309138cda96a0012ef44c84535111181034862814eecd13483104082152,0x441c38a721884d5ea29484dec1ed62c10800293f50861400b1ab281299d8ed12a3ca9da36a444ca8c003c65c885428621091807932d13d52d23774487444ff5410a5c8a01e,0x1115a22826c11bb3cd0358304342c220a898e95ab04984a63530c14f20a92308a62902274810412045250b75e8a3b5b4b44f90afc03f3b63a38e221412,0x80c53ec30c58481244790210952144a800a49d282002b9ea1138455509c5edf4c94008a0b282b2c5041e1fd1120521238a12c114c58008952,0x9556ea3894e4491094c495dc8988143f5414a2c140724a394349442a006fee8292891c2118e7e361bc448240a1aa5090018040d50845812260ad42,0x628628840828c1142a]),(3327624,[0x900660f9068689e6225a3e92944a0d2821250c22421a86642120ca23e4f8d0b9133d0204c10028f6ad944c869d000823e581fea2382bd3d40c383c8c424ae612f45447d4a,0x8502208aa7230a004edb40ea2a52541500325610f6462984a84ec4182a22848021e360baa28a9202b12fb0caa31c0ff0890698b008102,0x5422657681fe224a0d210c94a28589bcb8204948e2820879014e852377f4293b3a08f43ca01054400905f219aa10a228c9001affb3081fe,0xa58c33e4024cd24976fca07fa4002166c124804a1580696b109288204119015274a22530144488bd9cd92c91f3d2598b432,0x8a88281000af3a5485929ea35224112884411405360f916c0ff25149803653c8145140adb87414404477ea0127f64001727b82a441cc391b4801fa74038019a6e91c803d6ecb22a036,0x250c8434d1204050144423c9d2c246444088c31400a13a6e401fe081408d03ec44405702e43a984504c220821f1bc8928b001b35d132,0x3128a43abb44a28010248e5056]),(3589768,[0x3293a13083dfc7483d22221c852465a424e75ea24330574e95050412c6b941091f5dd81209de67a43cfbca0c9028426240026acd8641bc5801a3fa0712b3d0590027f74c6,0x1890a4c87a8042030102400a81a841250002a5ec250ba8e9ca2890b50a160c001583a85688f2600537e90a41240eb9a1208eaba550792d143139fa224246c8b64250860a,0x4110ee22f50e4a1552010b410248342142a496a45c2109080883f441280844fa444902451d23a04553172c054892344100a6d5d19c42c280068c763a,0xa281609a6e42254105972872612aa81598dd84a505ec8a294887a447a472907408a0438ca16ca152038b66d02a4783d402a40bc84ea1484808a3d22,0x1892120019235cc94f650ab0a932022a0a42237e84c2811881c817a4143928740a0990a67ac3c8952a61045005e6e503650a418b84a,0x442085025160ca4889124214e350c71c761448880917ec16510993048301250082c38102224402bce988111cec5a6822822990d74a1da9832,0x10a421190ae84a9031803c80a])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g870p : ∀ e ∈ g870, valid e = true := G g870
abbrev g876 : List Entry := [(3851912,[0xa2415342914a24c174a8c845465099280156b0c044a16091977686a861b20fcee986717d989044fd31840671ea1923002f51d30a1035fdb672,0x26830403029e869545054167f4a8c98bf3d8f5e5674468848200c683d18521c44083321f591141c6264b341211486644005e5342c9436,0x609dc4321d2f15c00cfbd35c898d9d52408145c7e86e824a423a9792ba1202a2170d03524817231d0c124484a0124bf30ca03bb74856,0x30452480de59ab44a21a0413a1242e30a10228a340242563ec625ecdc820204488454a6817a372910a505c5fd660ac892ea09c8c029ab9098a47a,0x100a43342a3120cf4672d8213343008e9c844492d6124a1a8202462cad3a21639801fae5023131111020cca0801677d23e549f7134022f461511172,0x224cf5142862d5a806901916f081a903a01ae1f204900b71eb449140a28341c84f3b449367dea382f1b60a5508ca088211802aeba32c0c0821422,0x11094222501046406f9390862e74b6413538202915aa64120104474041be7286342b55d2d0c13064be7699a99ac802b07414810144a0f5122506be8bd442,0x60821886c3523488b53e6b042c0d8a85c04fe723d24bd12413e20095b7a15502f2f2c246029ce46a30b0860d15f615165340831854910021c6944a243a,0x9242b4e336802])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem g876p : ∀ e ∈ g876, valid e = true := G g876
def rows := (((((((g0 ++ g6) ++ (g12 ++ g18)) ++ ((g24 ++ g30) ++ (g36 ++ (g42 ++ g48)))) ++ (((g54 ++ g60) ++ (g66 ++ g72)) ++ ((g78 ++ g84) ++ (g90 ++ (g96 ++ g102))))) ++ ((((g108 ++ g114) ++ (g120 ++ g126)) ++ ((g132 ++ g138) ++ (g144 ++ (g150 ++ g156)))) ++ (((g162 ++ g168) ++ (g174 ++ g180)) ++ ((g186 ++ g192) ++ (g198 ++ (g204 ++ g210)))))) ++ (((((g216 ++ g222) ++ (g228 ++ g234)) ++ ((g240 ++ g246) ++ (g252 ++ (g258 ++ g264)))) ++ (((g270 ++ g276) ++ (g282 ++ g288)) ++ ((g294 ++ g300) ++ (g306 ++ (g312 ++ g318))))) ++ ((((g324 ++ g330) ++ (g336 ++ g342)) ++ ((g348 ++ g354) ++ (g360 ++ (g366 ++ g372)))) ++ (((g378 ++ g384) ++ (g390 ++ (g396 ++ g402))) ++ ((g408 ++ g414) ++ (g420 ++ (g426 ++ g432))))))) ++ ((((((g438 ++ g444) ++ (g450 ++ g456)) ++ ((g462 ++ g468) ++ (g474 ++ (g480 ++ g486)))) ++ (((g492 ++ g498) ++ (g504 ++ g510)) ++ ((g516 ++ g522) ++ (g528 ++ (g534 ++ g540))))) ++ ((((g546 ++ g552) ++ (g558 ++ g564)) ++ ((g570 ++ g576) ++ (g582 ++ (g588 ++ g594)))) ++ (((g600 ++ g606) ++ (g612 ++ (g618 ++ g624))) ++ ((g630 ++ g636) ++ (g642 ++ (g648 ++ g654)))))) ++ (((((g660 ++ g666) ++ (g672 ++ g678)) ++ ((g684 ++ g690) ++ (g696 ++ (g702 ++ g708)))) ++ (((g714 ++ g720) ++ (g726 ++ g732)) ++ ((g738 ++ g744) ++ (g750 ++ (g756 ++ g762))))) ++ ((((g768 ++ g774) ++ (g780 ++ g786)) ++ ((g792 ++ g798) ++ (g804 ++ (g810 ++ g816)))) ++ (((g822 ++ g828) ++ (g834 ++ (g840 ++ g846))) ++ ((g852 ++ g858) ++ (g864 ++ (g870 ++ g876))))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem cover (p : Nat) (hp : IsTerm p) (hl : (Nat.digits 10 p).length=17)
    (h : mode (Nat.digits 10 p).toFinset.card = true) : p ∈ answers :=
  selectedPrefixCoverage (j:=8) (cut:=7) (depth:=2) (width:=8) (by decide) rows (by decide +kernel) (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend g0p g6p) (goodAppend g12p g18p)) (goodAppend (goodAppend g24p g30p) (goodAppend g36p (goodAppend g42p g48p)))) (goodAppend (goodAppend (goodAppend g54p g60p) (goodAppend g66p g72p)) (goodAppend (goodAppend g78p g84p) (goodAppend g90p (goodAppend g96p g102p))))) (goodAppend (goodAppend (goodAppend (goodAppend g108p g114p) (goodAppend g120p g126p)) (goodAppend (goodAppend g132p g138p) (goodAppend g144p (goodAppend g150p g156p)))) (goodAppend (goodAppend (goodAppend g162p g168p) (goodAppend g174p g180p)) (goodAppend (goodAppend g186p g192p) (goodAppend g198p (goodAppend g204p g210p)))))) (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend g216p g222p) (goodAppend g228p g234p)) (goodAppend (goodAppend g240p g246p) (goodAppend g252p (goodAppend g258p g264p)))) (goodAppend (goodAppend (goodAppend g270p g276p) (goodAppend g282p g288p)) (goodAppend (goodAppend g294p g300p) (goodAppend g306p (goodAppend g312p g318p))))) (goodAppend (goodAppend (goodAppend (goodAppend g324p g330p) (goodAppend g336p g342p)) (goodAppend (goodAppend g348p g354p) (goodAppend g360p (goodAppend g366p g372p)))) (goodAppend (goodAppend (goodAppend g378p g384p) (goodAppend g390p (goodAppend g396p g402p))) (goodAppend (goodAppend g408p g414p) (goodAppend g420p (goodAppend g426p g432p))))))) (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend g438p g444p) (goodAppend g450p g456p)) (goodAppend (goodAppend g462p g468p) (goodAppend g474p (goodAppend g480p g486p)))) (goodAppend (goodAppend (goodAppend g492p g498p) (goodAppend g504p g510p)) (goodAppend (goodAppend g516p g522p) (goodAppend g528p (goodAppend g534p g540p))))) (goodAppend (goodAppend (goodAppend (goodAppend g546p g552p) (goodAppend g558p g564p)) (goodAppend (goodAppend g570p g576p) (goodAppend g582p (goodAppend g588p g594p)))) (goodAppend (goodAppend (goodAppend g600p g606p) (goodAppend g612p (goodAppend g618p g624p))) (goodAppend (goodAppend g630p g636p) (goodAppend g642p (goodAppend g648p g654p)))))) (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend g660p g666p) (goodAppend g672p g678p)) (goodAppend (goodAppend g684p g690p) (goodAppend g696p (goodAppend g702p g708p)))) (goodAppend (goodAppend (goodAppend g714p g720p) (goodAppend g726p g732p)) (goodAppend (goodAppend g738p g744p) (goodAppend g750p (goodAppend g756p g762p))))) (goodAppend (goodAppend (goodAppend (goodAppend g768p g774p) (goodAppend g780p g786p)) (goodAppend (goodAppend g792p g798p) (goodAppend g804p (goodAppend g810p g816p)))) (goodAppend (goodAppend (goodAppend g822p g828p) (goodAppend g834p (goodAppend g840p g846p))) (goodAppend (goodAppend g852p g858p) (goodAppend g864p (goodAppend g870p g876p)))))))) hp hl h
theorem exactCase : OMA.R_oeis_a376118_R1_H1_R1.H4 := by
  intro p hp hl
  by_contra! h
  have impossible := cover p hp hl (by simpa [mode] using h)
  simpa [answers] using impossible
end CryptPrime.Packet

theorem OMA.solution : OMA.R_oeis_a376118_R1_H1_R1.H4 := CryptPrime.Packet.exactCase
