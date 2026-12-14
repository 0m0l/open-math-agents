import OMAReductions.R_oeis_a376118_R1_H3_R1

/-! A census of the length-21 patterns using at most two symbols.
The exact packet certificates adapt the A376118 length-17 machinery
by @qma951654-ctrl in #180803, as extended to higher lengths.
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

namespace CryptPrime.Census21
open CryptPrime.Stream OMA.S_oeis_a376118
def trial : Trial := [(0x1c443f2f861d29c3a,[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]),(0xcbadfa429cce372785e4e53da7,[59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]),(0x8667de4dc3a6791d5260ea82afd883,[137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223]),(0x18fff02e26261079121f13b5d127efec9,[227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311]),(0xfb3a2e2b7a912ba638bcd1ad63e3cf6ad1,[313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409]),(0x2b36d26a9127100a6890fc77c9925f85d953,[419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503]),(0x50b7f3ca2087c69c20ac11fbf32ef6e4e1153,[509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613]),(0x3efcd084e667c855f19eb5c6c8ea119a7b2189,[617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719]),(0x307f14315d45758412383e07ae6cf15b045d01d,[727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827]),(0x18d9c0f87c89b6c258071aa0760b134a7883db05,[829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941]),(0xaa45e363633ab2c42083,[947,953,967,971,977,983,991,997])]
def answers : List ℕ := [101000000010000000101,101001001101100100101,101001011000110100101,101001100000001100101,101011111101111110101,111111331333133111111,111121221212122121111,111131333313333131111,111133133111331331111,111151555555555151111,111155555555555551111,111161161161161161111,111222221111122222111,111333311313113333111,111515515111515515111,111911191191191119111,112212221111122212211,113113111111111311311,113133331131133331311,113331313111313133311,113333111313111333311,115111111111111111511,115115515555515511511,115115551555155511511,115151551555155151511,115515115111511515511,115551115111511155511,115551155555551155511,115555555555555555511,116161166666661161611,116616616666616616611,118811188111881118811,118811818818818118811,119191191191191191911,119199199191991991911,119919119919911919911,121121112121211121121,121121222222222121121,122122121111121221221,133131131333131131331,151151155515551151151,151155515151515551151,151515515151515515151,155111111555111111551,155111555111555111551,155151515151515151551,155515111515111515551,161111116111611111161,161111166161661111161,166116611111116611661,166611166111661116661,181111188818881111181,181888888888888888181,188118888818888811881,191919191111191919191,311111313313313111113,311133313111313331113,322222322222223222223,322223332333233322223,322232332323233232223,322333223232322333223,323232322323223232323,323233223222322332323,323322233222332223323,332232222323222232233,333131333313333131333,333133133313331331333,333233233333332332333,333332233333332233333,333343433444334343333,333443344444443344333,333737333333333737333,333773777373777377333,334343333333333343433,334344343434343443433,334433434333434334433,334433443333344334433,334444333333333444433,335533353353353335533,335535553555355535533,335555355535553555533,337333337373733333733,338388338333833883833,338833833383338338833,343333444444444333343,343344444343444443343,343434343444343434343,343444444333444444343,344443344434443344443,353355553555355553353,353533355535553335353,353533553535355335353,353553333535333355353,353553535555535355353,355335533555335533553,355533335535533335553,373377373777373773373,373777337777733777373,373777737737737777373,383888833383338888383,722772777727777277227,727272722777227272727,727777277777772777727,733377333737333773337,737377777777777773737,737777737777737777737,755577755757557775557,755755775777577557557,755777575777575777557,767667777767777766767,772222227272722222277,772277722222227772277,772722727222727227277,775755755555557557577,775777775777577777577,777337337373733733777,777555755555557555777,777667777666777766777,777777727272727777777,777779997979799977777,777787877787778787777,777977799979997779777,778888877787778888877,779777797777797777977,779797779797977797977,787778888787888877787,787878887787788878787,797997797999797799797,911191199919991191119,911991191919191199119,911991919111919199119,911991991111199199119,919911119919911119919,919991911111119199919,922222999929999222229,922229929929929922229,929299992929299992929,929992299292992299929,944949949999949949449,955599595999595995559,955995559999955599559,955995955999559599559,955995995999599599559,955999599595995999559,959599959595959995959,977977797979797779779,977997797999797799779,977999797797797999779,979777799777997777979,979779797979797977979,979799977999779997979,988989898888898989889,991999199919991999199,992922292222292229299,995995555959555599599,995995559999955599599,998898999898999898899,998899888989888998899,999299992929299992999,999777797979797777999,999959999595999959999,999994994999499499999,999997979979979799999,999997999777999799999,999998898898898899999,999999899999998999999,999999929222929999999]
def valid := capValid trial answers 2 7 4
def lowShape (t : List ℕ) : Bool := decide (t.toFinset.card ≤ 2)
theorem checked (xs : List ExplicitEntry) (h : xs.all valid = true := by
  simp only [List.all_cons,List.all_nil,valid,capValid,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel) : ∀ e ∈ xs, valid e = true := List.all_eq_true.mp h
abbrev g0 : List ExplicitEntry := [(2097152,[(4,0x99000900a0000000,0x6c0f800012e00ae01cc0208d0600000ce034dde000058c60003a9c00169b297c00000003368c00000c8f8db0012c1840a8),(4,0x8880088080800080,0x36000a2b0000503f446c660bf9b54652f00008f007602846000a7b000079580004cc01ac05f001c00000f600997000d3000d82274b7f6d86a3c836d82),(4,0x7707070770070007,0x1300e7c00b6c01956ac000030616f800000698042de0004b0066c7000007fcfeaff8f86e5c00000003458000300bb80570306014e0208c0031f000b49800177c8e0000136d148844cf3e0000101ff180d0afd8a),(4,0x7777077770770077,0xdb6a127d00029423fc4d80461f00096eaf5480a13e0085e33ec378d00016d4bdda)]),(3670016,[(4,0x6600060060000000,0x618071fdc82040c0011c1fa536004d25e00801b5feff7ed10601359b00003d11e00009fbd67f000000015be0003330a6ce00000011bef00002fe9800012c0041f0001498006d80002e8f66d),(4,0x6660066060600060,0x26ae8000180f0f523011c1c001257a11200eed5ec50288bc000cd07aa),(4,0x6606060660060006,0x478064e0018f0027b006f77c1d300000002d1e0018c03ef0000e03a5b000307e1e014faa7e442007603edba080028af000037bcfa485990005b390c88d900245430c896),(4,0x6666066660660066,0x4707608c08e0ec124836c0000e2cde8b0e13005cfda8)]),(2260992,[(4,0x5500050050000000,0x5a506000022c038f25f8000003d807a2f600005c1218c0000012c01580370043168e0000117d7413500983db04837a76411b1115e00537529f889b6db86c1b4e6000dd5a822),(4,0x5550055050500050,0x182017b0000d5be0873da000b027f7e85800884700013539b912a39b4458c00cb00cf0024f600003b6000197c00022c0009e0075b0ac00003543e00018e0f551c0000000d380204e6c01117f6000017d2ff5),(4,0x5505050550050005,0x2478004418009ec0064697e000002780ce03a99300006b600ffb000c6e002580c4247364d2313da0666dab74103a802),(4,0x5555055550550055,0x798c0164f20c0003ff55f04dd8c01ec7c00023fc5e8a1af568c0000002ab9600008b01fc015ec00076005c024270003970009800)]),(3571712,[(4,0x5500050050000000,0x6c0be7400000c83d0db00001bfbd50e69800040e3e00006f980033c60002d980020c011e0151800c03af7dd9),(4,0x5550055050500050,0x4cc0054e2dcc0000003009ac660000000301e000033002ed50f0000071803d801f78004701fc0282800383898000062b686d2810230ff9c81a79d812f640002383f88),(4,0x5505050550050005,0xf00186006ebdc961c00000000dd4b8c00000a173ac6000000348e001b46000416000f760032c032d800b00f24c019c790e9520bc0584f3000000509eab6034afb0079c357ee8),(4,0x5555055550550055,0x9b001c3876fa2db60040a34f44db324b1d1a21b0045d1d106181489d3a02)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g0ok : ∀ e ∈ g0, valid e = true := checked g0
abbrev g1 : List ExplicitEntry := [(2113536,[(4,0x4400040040000000,0x13b618000038bc77c0000006388c0000073e19600000050b00108c00b601db8e0000de80cc0000119980001c00c670003360035017f30000000c4c00397782f0000001fc078a6000ee860001902c00003e00841c0009e042c01b64062193d401a36db20adb5c66d77a12),(4,0x4440044040400040,0x186408526fc00010b3a991c1d156db0409a837e6c0006ac7ba),(4,0x4404040440040004,0x57800698015980385c004580d5e00463e035600000006471ac5e0000000297800af800380b600000a12267580000000fe1e1800000a6c125b0000000891e0002580067f01379c00000000725f00000f00096007b808f00260318059803e8c000870027f0969e0000000526601e53452b37c05e7c000bb760cc1b5df6d82),(4,0x4444044440440044,0x1470003ca6c11e0000000139431c000006df4780000658083009e00ec07f003e198000068e0033e6001d3e0000)]),(3162112,[(4,0x4400040040000000,0x4c4ce000027ac00147000cba2b0000010601fe009e0064f9c00005dc02f2c004b00b42f5fcf00000000114012bd330000341e784fde5d8ef00000001dae002d80c01300009dc00ef80007800b810970000008f003c1c0009f6b0001f5980026c0056d300001fdd255c0cd86c206825ab8069f60003757d02a),(4,0x4440044040400040,0x30269fd803c8bb000040fb60040014463da20),(4,0x4404040440040004,0x1c5c000d4c001580da2c001a3b4b00000e987c2b80000004edc0002df83c0000017e00ab6004a7003f8177006e65d9b1f0804c832801393fe3454df380d01a000004d5f88),(4,0x4444044440440044,0x35bc00133ac67fc00000000470044681847000000023c0698051805da331ff8000000076e0036a015dce600020f39042a5858c000004b80699e000a21e0001c0c0005b000b804f00106001b600010b791180c89e0042a3e846dbd6)]),(2244608,[(4,0x4400040040000000,0x70b600b89906c0abde0063c1e00005f57d10d884ed0be418005085fe136d801adf6d4156db0d035b800017ee452),(4,0x4440044040400040,0x9a315f03eff44305c607c0005db5fa323dfcb5c00000039e300058b800018051c300030ca17eb0000000098007006f001700646ee000031800b0b00000),(4,0x4404040440040004,0x6db04e1edd08a830d2d978000b8dfba0),(4,0x4444044440440044,0x234091bc97d10db001086f7ea86c00035c700000342f75436a8deea73f000000111c001a18007180b8c013c0169800013c1f9600000005b006930006d8b1ffb0001a5b991)]),(3293184,[(4,0x4400040040000000,0x2140013bf0c8410c028e78000f17dda0),(4,0x4440044040400040,0xd036c0000250fbd538d20fc60005c22ba0520015077d5409e07c0022d33068846c044ff00a681bef030451f8006de75f46),(4,0x4404040440040004,0x4000064efc45d2f40004d3fc93025c8f9aadb44118000c6cbee64963a2a),(4,0x4444044440440044,0x1060019805380bf12c0000878032f0076ce700002bb06600000994f0000cb3925b600000006af000fdf0000c1802b6b0001d6f4423016af500009467f918000eafc00000929fc420419e22aa708c0334aec1da)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g1ok : ∀ e ∈ g1, valid e = true := checked g1
abbrev g2 : List ExplicitEntry := [(2098688,[(4,0x3300030030000000,0x1de9516000001fc00380eb630000c1d6b18c0000000cb14160000055b0e0000a0df6c0000088f9ff0000001b6023008600070e47108c000ca9dfe20430015d8be988c8b218000983faa),(4,0x3330033030300030,0xc30adf00052de00003247c10138be0000d55f245b600f7011d70001701091d800005d2cc600000001600042e000426e0001b7c007180e498001402309b7b7aa8d81dc337a4d8008e0eb012),(4,0x3303030330030003,0xeef000d9b45f1cc00000000a300ca38005922f800008f015c0ceab0000c778002580066f0001300e378001c6c0014380091d212c0000012c06caeef0c0016403ce0d7003ebcb0e000000022c005d802576000dd42e2e0000005fb870000006013c600152de0000984849c000000c18066c00),(4,0x3333033330330033,0x3b4ba167000000063018560017cbd561b0000000061802f38008eb91f000000d5c00500b8d1b00001fa72296800676f80001457b981e00e8648)]),(2885120,[(4,0x3300030030000000,0x5836c11f411c0000c119d66018be00118ec22145c007394499c00000023107e00000bb001300bd802c6007ec00687b0001d02c000dc5d800037c005ac2460000007c8380002d80d8007ea7800007a6fa2b6017e9cd65e000000014daffc00000e71f00003700b4b76000039e7e0000379920e00000007b0c000074263800000d18ba1e0000002c45927060000000123006c000dc67dd9),(4,0x3330033030300030,0x1b8064adf000179f4852fb00004707c54a09a806800075a7e1b0002333e08),(4,0x3303030330030003,0x32e00329fc0004f017b00787003f80c7c00aa1180005de70001c223600001e56001860033802a650e658000000051a983d6000000042db800072e00cb58005de00769098000054c0519e0000000f0e000e6000),(4,0x3333033330330033,0x23620f3eb000263ee94a40d0adcb840d929b001112c00021d7d1ccdb09eff634143701bb12e0000914d2d4ebcd8a)]),(2196992,[(4,0x3300030030000000,0x1b0263f0003be7b1834baebef51f01b0000770b4300000085c00b605f8006184c00001b8ff6000031f004b01b00035bb9fa3f5f0002cd8002dc00d7000dc01f4c003beaa09df0000000019fb3a84e00000000a5e0034c04802971f000000039700104481b677f00106bc779),(4,0x3330033030300030,0x36d9d9d976643a36c816ddb0d854c17aeb90c930074e51ed18),(4,0x3303030330030003,0xdb67eb7330002fe368825004efd8300000878c88610db3500115a980000b57f88),(4,0x3333033330330033,0x5d7601f26800008897e1909dc0b0008e0e90a602de270002527e4094191f75c0060e300000bf7a90db000a86cdfc1b055de7a1ba)]),(2983424,[(4,0x3300030030000000,0x286d806002baf70689008bbdb00004092fe88c006def7a8),(4,0x3330033030300030,0x4d800cc93f7360065460be898404ee4208600ba2b80005989a2b163008b017bc00b60543c000060065430000cbc0020b000c4870000c06a8d8000ac1a821),(4,0x3303030330030003,0x1e5c41b0000005077000010960002780760258075f80038c029ec00230c0004c67b4604fcf5380506308180001d46be90275fdb0004f8bc00000914f145000159f000169f5a),(4,0x3333033330330033,0x280224be0009ce9800002a93f96ce4a960009eb80000a139821a2bc09ff31281b54323d8843060c642bd86eb0db06579067412)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g2ok : ∀ e ∈ g2, valid e = true := checked g2
abbrev g3 : List ExplicitEntry := [(2110976,[(4,0x3300030030000000,0x48f80018fc000d800330029ec0060c00ce002f78002bf004bc5790e0000000fee9c000186335470000000ae00980830195d1b90000326f852639c92e6f4d837b71f3c4d360b6cf153df80002ec7f7a),(4,0x3330033030300030,0x11800010ffd1b0004707c136008cbc8526000b32e00002a65f88),(4,0x3303030330030003,0x7fbd804d6a646086c001fb01e09824760058f90d90b80600fbba36e8),(4,0x3333033330330033,0x7750c00001fd59c000014458931b00000000c991e00003518001bb001e0f8000ec04b00373f000005acc0dc00000021e18000a00b1971e00000445f848f26a018000000087a9a700000073300027c00b22780001e28d70000005c0658022e0047e62e000005b0005e3601bab60820056aef0000227fd2)]),(2897408,[(4,0x3300030030000000,0xc048b9e00007e1f0209fc3e6c54f03eb0063df0000fbc0051681fc000002dfe00174878600000005300015800),(4,0x3330033030300030,0xdb6f8a60371d1750144686022bf400000bc27ca0812d800000d6dfd206cdc80007d1b80000620f136daa),(4,0x3303030330030003,0x4464025bae3c44500850278000c99d41d08e00d61300009daf8d19c000000007f003d6002c472e9de00000000c39c000eb80123c0023c0489f000281c0036c949a00e0000179ba2a858be000127800c2b000678019a6000c26003580c7005e034e01ee00b9bb13000000387f742c0000000),(4,0x3333033330330033,0x308f56003c2f428ae7cc0264a9a223fde05d80000015f00bf00b07c0008b013c0dcb257d8000000278005c018c096011871fe25fffe580ba270001f4788313ba1c2)]),(2209280,[(4,0x3300030030000000,0x11b44509474c26000c68f7a8),(4,0x3330033030300030,0x6c01732da32c11eb980000f24fc4d808de4d192e5e6c50c31886ba3a28006809c0001c27a822),(4,0x3303030330030003,0x213763600004e82bc8506db069239f468d4266081801393ed184c050b700040e68e90400004b47aa),(4,0x3333033330330033,0x9803d800ee0096017805e3000f15a27780000001b6dd46d840e52ecc191b64a6db00136de06c137647cfba)]),(2995712,[(4,0x3300030030000000,0x98274d5fb6f8d90af0d637ba01b37e5b800000b601b89be0000126300087df0000526002957780000bb00696cbd180000000b807d6e7c6000000307d59cc044236387110ef21182),(4,0x3330033030300030,0x11b008258580001222fd1cb6c003cbfec500e00e2ce00006a7b58000012e01c9f3000051805b03f819f0016c017e00f8773980e1af18000579fbd04d16f721b0166a9f80000220e42991a2),(4,0x3303030330030003,0x2660c3383fa837373197ea9b983741bcb4ac00b64570001f6f9ca400ed11d484634c0000789da71f600000000212580002cb0019f003f802cd3fbec00000019dd213000000518600003802638cd71800000000dd5a09),(4,0x3333033330330033,0x180679e0001d63c8db002ccd5f48)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g3ok : ∀ e ∈ g3, valid e = true := checked g3
abbrev g4 : List ExplicitEntry := [(2097280,[(4,0x2200020020000000,0x10db43a400015f7700000e477ba26000c9f77a330d73f001907500000040af602b2d1003f807000043f698c6c177c000004c04ab002d61c0004f001e00a58026b006301e17000728d70000336006bfb0000238055626c000088e7421),(4,0x2220022020200020,0x1602b1cf400003d547a28601ff4c000c98f3d63181bbe002360039800ac03380e71a0b8000001a6008c5a87c0000010bf8002580ca8000001877fe51f0c000067f58600000007018c0a3c010b3978a30000000003447d8000002d8084b001b0684bc000036c9f75),(4,0x2202020220020002,0x6d877cfbf8000077ce550c00575a3dd120db03f098e000037ec824c3004a5e8fb245e01fb800e51e000079300025c02fc0587f73800000678053d5600006e95349c00000012475c0000c6051e0085f00136d994ff58000e12e43a5),(4,0x2222022220220022,0x100272346e4db600958b600001e534960)]),(2621568,[(4,0x2200020020000000,0x62a14700075be0000033efb22c0e03a2b7000477bef630d2e093000000002c917300000009600148c000a238000a76000eb8057009b9c0000ab96f00000296008db78a56ce6000099e3c9db6d80031fbd92),(4,0x2220022020200020,0xdcc069061e002d70e38c8159d7db060),(4,0x2202020220020002,0x67bd18aaf0fe8c4023838000f3b45446d9baa2de0003602ba1ac4537fec000042de28),(4,0x2222022220220022,0x460000ddff6ab071f802c7c80014edb1e29b6d40bf802968d0db1f8b596bf244c80005a7a7d0a140d43ba5a02)]),(2162816,[(4,0x2200020020000000,0x7988cf90c53240015819f90244db0002c5bd9e2c0013fe46a50c01968e000178c0005180067013300b997e000000c009078600001abb000620056001ebbb6011),(4,0x2220022020200020,0x6303da3c00027804b3a001ec00000001ee0038300043fc000ac02ce00de6e600004fa95f2c00000035428f80000036224e833f85277cc0cd813af80078bc000004cdf08),(4,0x2202020220020002,0x5a138065e7400000463f4b744cd3b30036e1da420),(4,0x2222022220220022,0x2380d9c0073005c8fe00006d8732476000000009e05e0ee0000bc6005324f4e0000006700b6bc7cb000000026c8439f31436c0d8d08d870a)]),(2687104,[(4,0x2200020020000000,0x4c103e6f60000068391461814e80000167f920),(4,0x2220022020200020,0x56cf0f80000025c0026038c007ec00225eae0000037004f000e00e6000dc006db0078411ff428db6440479e0016cf4421b6f8d8016ff0a),(4,0x2202020220020002,0x3458016c0c85e000619600068a6000204f800019700003005406ae6e000000026c00002c27d0a780618068acb949f000000003a300476005b00fe0072291cf60000000160f62e70000000f09db800000130003181231ec0000fdc007064878000003f81960004f3800008d17800021904ce0000002c20c00001e2c0009b60d),(4,0x2222022220220022,0x26dd100e16f00034f7f50cf00f8c008770004701df801207c0005df300029d801a69278000025802b008b5e0007bc008c0005b6bf06b00c2fdb6692c005830270a)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g4ok : ∀ e ∈ g4, valid e = true := checked g4
abbrev g5 : List ExplicitEntry := [(2105472,[(4,0x2200020020000000,0x6077980004ed1e624216980f3c430db6cb6004707811cbf800013019ecb1f7000000023de000549c0014cc005de0055d5800074a38000680001871fe1),(4,0x2220022020200020,0x8c05402cd1cdb6c000017e9f0d1e016e9ae0000081c00d8cbe6700000003c39c00006660032825800003b01b98016c0086e94),(4,0x2202020220020002,0x906c000280ded8a807217ec00008effab3d8075d80000001a8c004316ed580000001d230001f3004cc0241c000f3a300002f553c0b00000003118e7800c25b00003139f04),(4,0x2222022220220022,0xe3c01a1801788b00001580398032ce0008b00a3004285cdb6a6781d7803809580000c0c000d0c000a93000639970000010600085f4cc0000052c0125a1b4c0000007180028305f11790660db4640000145fba)]),(2629760,[(4,0x2200020020000000,0xac068198000f4b754f300000000802e7863000000007ce0060c013b5c0001d7002ad8018e024f1769b800000000fe61800001300a69fd3700000003b019602febb000022676700000114fec00004b00ef004a1b438000000),(4,0x2220022020200020,0x82cf13220985e9c700026f7000004e1ce844c36d87b0005412ed3010360000a367bf43acf00023cd493c0000000538008b0003c00fd804f00170019c03689d75180000001e18e0000),(4,0x2202020220020002,0x3a7d8001139c60000236012c09e07f01c485159000003e4f42a26d935486d6c29733804ffc00001e6def184c5f800002e00be2c6000063804b68d8180000005597800054e1fab8000000253000503b8000059802126000eb00af35b00001b718000),(4,0x2222022220220022,0x401951ec00000a85ec8424f96be0000cdaf7608479bf001a091aef95a429dfad80023fb1a126d8014a60004eba871b6c0012797ea)]),(2171008,[(4,0x2200020020000000,0xb0d720dd1b812502f024700afac190f00000000e3017b0c0006b0186c5800025810fc000),(4,0x2220022020200020,0x10c00336dafc511831e5f9830761a324c0a4cbed10d603d0c0079e98000b64e0005e58002cc007e9300003f6c8c000018d5f69e70000000080be00020083fedb05),(4,0x2202020220020002,0xd8be8e000002781830050c016c038238000158043a6f00000b6f8003a370003f8019e9800050a07d09418000227f2288e0092cc0014b0061801358003f6700000e022851800018c0563be000036002383918442188d30590c6e575e43a822),(4,0x2222022220220022,0xda13b000002ef2dc00000ae06580a02b0000606050b0000000f8c341800000746009dc017ec00f4e004164c000141a0665b0dba89700280b80002618008bf00a87c00000001fd70002f00f9c00df87000078e002580c4217800898fb7051c07ef000938007d6001ec326b000000591f0001fe018e02759b800014f6001a13800060f00002b80000f000)]),(2695296,[(4,0x2200020020000000,0x6081187985e74a26b0085130000a46d013f7000ac03ac03180c6ac00045398000402ac0001a4e00067007f0099e0034c02d8006db1200d2dec0002c6ffd2),(4,0x2220022020200020,0xeb800dc00ad2b77c0000005bc031c06759e1c0000023600fb286c00000db0006cb7fd52b814e03430010d700022c07fb800b9c01c089b80000258036020b18000fee868dd5805e7a842),(4,0x2202020220020002,0x9b00801378000056d344368c2a746e9874bc000d9f000bf00010c000f7d5800001f00389600141813c00000c820f981c00191b800004a9b045236d2e130bcdc1b60a290b000074ba5a),(4,0x2222022220220022,0x2da5baf642a86d822129ae744480099a5da21b6c18)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g5ok : ∀ e ∈ g5, valid e = true := checked g5
abbrev g6 : List ExplicitEntry := [(2098304,[(4,0x2200020020000000,0xc0b07f00ec6c22bf6b6014d5ce83000063ddff360c69f21a213f7200022af6000025b47d243002383a822),(4,0x2220022020200020,0x136d98e70b20004acffa26c01295d7e24600b47e00003631e48),(4,0x2202020220020002,0x218007d44e2f95b0005f7afb84ad825ae0000003f80b2f600030600a17e00008170ad8000000c9f8000a4c0071e03000037ef800097006c036606c0000538e9a4),(4,0x2222022220220022,0x418037e60007b80181800406004aec001e118000c4c002fc69e0000010239800004c11a90e63d15b6c89a0cd20d37a09028d6000351800ce02a9b146f30000000057022dd80013c06bc0058b030e00000001c003c003eaae0000023b600011c1c0375739)]),(2622592,[(4,0x2200020020000000,0xf9fdb60049cecbfedc221e0004707c137c011cc005b980c00000ce007b3eafc9800000002a78e600001fbe0031ac005fb00260025bf0000531d014),(4,0x2220022020200020,0x108a600af390e0c368c14d4a43e14099aaba7000000001d3c000cb64181bc000000008a0dbea8c00000000ac1e0001b7c005584ec000027913c0000193e5600000c6b00099370ae00000019f8018c09436e48e8780000160780000b351c000103c00a3801247e00003780282ca6000003bf07ab80000004b4bc000070700022310e5879e1),(4,0x2202020220020002,0x86c001e585cf8486d8000251fd13c5d00005d1ec8dad3d7840db7a88a15700001ef6349b000000071c005bf600032f0035801700543fe00003f8092678600000008d714f80000000e3f013800b88f9e1),(4,0x2222022220220022,0xe042a8580003d3e43458133f806f8117e486530002600de013c07ef6000463c003dcf00057000230002912dc000025803aee26c0000009088be000005b004d1d84bafbfefb8da455df000008b0000f47bc00000048560006598006154cf4600000004e6f0001d8e0002d800)]),(2163840,[(4,0x2200020020000000,0x5b007f0f0000df8035800700766003beb8000913c0002b018c0678023600735e36cc8adb67e412abca8),(4,0x2220022020200020,0x26db13433970000099b804600b6047840881c02ec00e79ec0000296002bc014ac3000023180070d980001560063014918001430c792c013ea65041186002602b81fc023b00000fe000254839398000000059abdec3800000000834d0000babda1),(4,0x2202020220020002,0x1303c43700011c1d8233188e004707a112c18000df39260000000ff5ac000013c06380313001313842e98000000009ce001ddc0083003838000d5b000036d800d5dfb21fa7a000041f7da2),(4,0x2222022220220022,0x3054fd18000082e6ff231afa3c023f153e0c2602da7e00011c3a05300d8dec930349d90da2218896d9d1da)]),(2688128,[(4,0x2200020020000000,0x65b87ec00f1141f0cf0479800009ebfbf5b6864bf001734f000004f5d0c8b1c055ac0013afa188619404c11d0d8002ccfd182),(4,0x2220022020200020,0x82536000015e008300d9b6c00005c423738000000570006009cf61ae58000000038c00ac034c0260000dbfda936400753be00011b972286c1f8a60740446c00207b73cdb0037a7600006077a2),(4,0x2202020220020002,0x83000ff00e300ba380025cc003201c00014600efd3000069380010d80697b373fa4236c0000092bfe332580420e000002d3fa48bc007ac006ac0011c0183ac0001b802bdb0003f650e70000006580ae07b80b9180036d180ab60ba09),(4,0x2222022220220022,0x35079e000003e18002e035d700013d673be0000000ae007f0004dc000dc02581b6e0032bc004ea7ac00001f10c0006fcf670000036e00ee33600003d36964)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g6ok : ∀ e ∈ g6, valid e = true := checked g6
abbrev g7 : List ExplicitEntry := [(2106496,[(4,0x2200020020000000,0x46ee004707a154008e0e00059fd824d3536000fb0d5e48),(4,0x2220022020200020,0x2180005347e48065df0000384f1498c7216dc00002b8b61c755c00713c8c441800091c0001246001952e5ae0000000f700258028db000265800383800100cb3b4fa1),(4,0x2202020220020002,0x8069ee00355600008bb85080f400000defc93003707da082001be327c10c0419983120117b7d92),(4,0x2222022220220022,0x2b26000b38012e00747e07700000005cbc000747f0000078042912700000012ce00016c021fb46da10d03000105ef99a17dea5cc0536c001ce3ccd86aa8775a83a)]),(2630784,[(4,0x2200020020000000,0x4600251c3d56c0014950792d5e001401f00003f8024c0007804180336006a0f000325c0033803b017b89f0000062fa1596000000003736d41f56b97b0cb200015778a),(4,0x2220022020200020,0x8efc01f1cf0001094f604aff006adfc00011c1f0436d8213002f46200f14f2a830189e0029c30007e7b8000607c000122eb000004d37dc0000066f0003b22a3000001358011b8004b004836d91),(4,0x2202020220020002,0x186d24fa6de60b6195bd8444c00f51be7ccdb56bb1f30507e8300193b0000409a5189053d0d82),(4,0x2222022220220022,0x30e9bedb536007e41f8a631a5e004f13c000023be61c140108b2301f08)]),(2172032,[(4,0x2200020020000000,0x1300f0dc83adb035944e0000d937a116a6007270016c02fd800466be00009e075380035c0196008503fd923902209801c77560000000c0176004b0045dbcd30000000b6023b00120360116000000001700526001c22951d9c0001fafa61),(4,0x2220022020200020,0x2404e33c004601f4946f309474f3740a13560011e03f295800001b3800074d800048fe1800000e18012c00),(4,0x2202020220020002,0xdb03e8829a034b7ed8000c19cffbb0d80053578adb6d508bf80859a00017723f81b6c84427d6e47a),(4,0x2222022220220022,0x1301f460003b0025c004370006eedd7f000000057f1800005390c22f000000006bc00ec9e0000db6001058009bf00034e5800048501c52670020f3a7696c3c5dba1b0452f6088e51c8628)]),(2696320,[(4,0x2200020020000000,0x3287af21b68270300d0b4a604c05ba60007638004b00d68adc000001669300002ed65e00000da004bf87c00007d8dd2a59a64376b600d43d82),(4,0x2220022020200020,0x1b8de333800000016ef600006b60008cdfe00000eaac0002b0038380011c020c3700001b7e9fe0000002178e41b60ce225e0000f32e72adb1e68633da8),(4,0x2202020220020002,0x670015803ac010b800c79300002d281d980000000c18010fe60000659e4525c0116016c06302d81a60ae20c0000000aac013b8006e002e580025815c00e1cd69c00000003af0000),(4,0x2222022220220022,0xaac000980a701e6c00f86004f0216003f380012fbc000210c002581300368fb4244caf49a5d834d820)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g7ok : ∀ e ∈ g7, valid e = true := checked g7
abbrev g8 : List ExplicitEntry := [(2097160,[(4,0x1100010010000000,0x1430110e83d918010f18003dfe8e5861b60b0348beda2),(4,0x1110011010100010,0x4f03fb5800001bd6000032ec0045760004bc27f8000006c38007962d2ae00000001d70028c700009fd60000e2f8004b0013006977c00004207e44204c795f986a0adc0010870008b01fbe3de000001f9130c0000033fda98ec000000005f4f8b0000003c6c001eb0043ff0003f3c84e8e000000001770003b00d800f9bda9),(4,0x1101010110010001,0xd809a6eff602823048e1a9e90c81b800066006527df4c0000000a2de8c00001bf008b0067002cec000603c0000e78003606275f355),(4,0x1111011110110011,0x1b62148b80000000098b03e0000001c7f121b60000000191c005c7700007cc00178098145800007ec016c01ab60000baee7f00000013000b1fdb91301ef000d3001a8be4760000002a2cc000476007c36cacc00000003860025801baba001bc5b7ea4)]),(2359304,[(4,0x1100010010000000,0x26db3eecfdff3314cf00f17a00000a417b745aa600003317bc00000223000a25cc000077e0083005ec005b00d9720c7345),(4,0x1110011010100010,0x1b32a38d3842e7403c0498f6a8),(4,0x1101010110010001,0x1b60007bdbbe8c05725600048d1ec0a109e080c0000342fc48042ba0be08),(4,0x1111011110110011,0x25e09130000001046001c3e00085f0001f30004435c00005030008e005c036d98c971aef60f0b6d83bcc1580001bd4f4750c0129afa6a1b60004ffde46c0303f3dea)]),(2129928,[(4,0x1100010010000000,0x4004f2bdf9b18bfe103f4302034320d26064d4ba36b9c26c008c3e00001c7f8b37ef009fb982),(4,0x1110011010100010,0x6bd8000179700001c70035e636b8b00000000199e80c000007d600b180178010b8300000ca43a577000000001b40601f919148),(4,0x1101010110010001,0x3000a37c00044f9601360c0ee0017cf412db0c57ed1da0941b768),(4,0x1111011110110011,0x1501700006380efc00698030ec006897c0000d70038d800357800495800671ea9d80000004129c0001b6c0184b50c56db6020efa002cf2f800000ed1e8c11b6ccdb02c4da39c2)]),(2392072,[(4,0x1100010010000000,0x419965ef000000002b010fc00c701697815c00000067019600ccb0003409c00005b000bf2b0000107663ec01e5f6e8d54001e26fc0000112df4b13237b00234b3e48),(4,0x1110011010100010,0x4368d232180000899fb1056886000b3ad804d800584f800000e9ff51b37300024fd8fe986d1700fe9cdb6360027d646a),(4,0x1101010110010001,0x118db2fe00008e0f888004223c00011c1f25b0190643000007e1ec61b43be21e000047074d41200118f2086040fed92),(4,0x1111011110110011,0x260000675c000005c9ea6d800556f3ea889d8003ada333000000249801719dc000015f9bbf800000017804de6c0000343000cc324780000058c01d1ac64ee000000016f0040f1c70000160acf95a181fc5be3e46dba)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g8ok : ∀ e ∈ g8, valid e = true := checked g8
abbrev g9 : List ExplicitEntry := [(2101256,[(4,0x1100010010000000,0x1033caa255e000007eefa98084180032dd868c0cf1a00118fb6469800011d7e29002304c0003491a216e3c047070001f4f3a),(4,0x1110011010100010,0x2c190c17a1bbe0006a1e4ea234fe690a6a088de01f6b000fe053cc39e00000001801c5e000f9f19e000004ff0378000000c0f80002b4fe24),(4,0x1101010110010001,0x4d80695b73000baefa006c948c8460),(4,0x1111011110110011,0x9e6452b000000017077a78000000c57800283d6c000001f00377180012c0dcc008bc008d8014ca9e8c3000000005b00399abd33c00000000b6f0005e00b3004580a5dc0006e4f800018b002dab0001b10d090cd8f000929f665008e0e0020873a)]),(2363400,[(4,0x1100010010000000,0x6b00003b9f52383808d8e00037573a0),(4,0x1110011010100010,0x50600616213fa960002c5b1bc5236800d1d4e0000aafac8f23001a0fb00000d8bc10d9114790000052d1f136c0548234f86),(4,0x1101010110010001,0x50c00236fa9b4062ec0037fed093095fed8410dcfba536c6692f890d88276c001b6736670413c38002909f486),(4,0x1111011110110011,0x260139f8001bbe000564f0d8000001330020a11d8000000f7f0002d810601b548a3000685cc48c3001937800004c4f2538054ad6c000138119188)]),(2134024,[(4,0x1100010010000000,0x1b005e1e866280010dd73eeb6dbe5c92f0e70000ee26e088),(4,0x1110011010100010,0x36c100773bcc19f3748c0067f78001ace1e41bab00d1f80024769a86c0f71f60001838c00000768f45b6dba),(4,0x1101010110010001,0x1ed300001300c09db00000bb806086000858026c2321300000001e0780012c0237e51b63f6e1c000798e232d1830013aae4210df00ae02a68d6f0000000599526e00000004470001701e7002b0018fe0002c3c007f00),(4,0x1111011110110011,0x3100004bdec491dd1028bb1cc1820f44e6d91b21816c61e00035c639cb3600065d277f18729efc0009457fd2)]),(2396168,[(4,0x1100010010000000,0xfe00019a52cc000000c600d84cef58000000069e004f02f78007600de013fc00200295f3b23756017370003e4e86201b4e600037570211b033301700003c11f6ac1ec1a0a),(4,0x1110011010100010,0x32e64001d001f336d82762c30000de8864031d8bc0009e1efdec0000001bf007327cff0000000786e70000034a1b78000003ce70003292c00036c000c1ebd08c1b64353175a5100cf1ed92),(4,0x1101010110010001,0x7ee0073c032c06980c601be6821c0000000c13380001132c0002360002feb7e91fa60002d6c0009ac009f9c000c05c0012cb800029681300000051c01938019ac0e0000136c000013c7f15009eabe7b70c81b600581fdba),(4,0x1111011110110011,0x614c7004fbc20649b6c0002d16f92040fa20e00000004cc1e78000008f0103b000bbce0002230031802b68c0000158073b0018ef0f0000036db00f2915800004696984)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g9ok : ∀ e ∈ g9, valid e = true := checked g9
abbrev g10 : List ExplicitEntry := [(2097672,[(4,0x1100010010000000,0x502086d5119180013d104f9e00000001bf0007012ffe0003f813de0016afc00007efebb000000241b604cb0054f80025807bc03e0a4c1f000000020700034c00601bc00023c00e0e00030d84a1ee6b455),(4,0x1110011010100010,0x160c002b033e26c2096067d92798f9a6d60000000062f800c6052c01478a62b00000001530004c03c1c1a2c2000001525ef54),(4,0x1101010110010001,0x1ea30000598000780468b948d700000000018f2b8000004b00b607f870003bd2c00013a9d4180004707000001e2f834b27e6000002557c843768),(4,0x1111011110110011,0x20003b387c980c6c8c03dd4d354b000000a1c002d0eea71f0000000026f001580cccd56860000000698018b4e2b1800000005405e00004b8016b7805cdc87a4fd805de008300614ac00000180142d60000d5fbc0000a5dc47000000334ee600000011e0001c1c000c305fd9f464d)]),(2359816,[(4,0x1100010010000000,0x3004bdbf00022b8efaae0cc75c001c3d80000599d089b7801b037c41c4e02c0e708),(4,0x1110011010100010,0x5e13c011a9c0002e8cc0502955f6d50d801d37600018d8e9303f816002383a0a),(4,0x1101010110010001,0xc0f8000660052ccc0000486e00018f0001c04b00a3801447000a7c29fe0000006980607f7e80fe86297e4a1facaec02ee00e8580009600dc78002caf8000d60063d2b0000037cc003cac006c9cd870000003a5de00009804cfaf47e923055cecc00201dfa184a079934dd1c2),(4,0x1111011110110011,0xed600018ffe000052d1c218c00000000fe02c5c9f8000005e00cde00066fa7800001e3260001bf002b012c064e00036c27cedc32384000d953d50c1185b9eeee410430c983e00063473a)]),(2130440,[(4,0x1100010010000000,0x8510cf0000005b7b611c0000002360048e0008d8660000132e9d55c0000000cf8005d85b0000026f00347800ae03d96993000000017007660007cd57000000bed0e180000005e7000c9c00001b9c3800000014bc000383b560000010603869c00046c004b6000947e8c3c00000000),(4,0x1110011010100010,0x2483802987300014515b08bbcd41b610588edd82ac8180078be000172dcfc36822736e8044db00006fc3f7a982d5bb00016af12),(4,0x1101010110010001,0xca98c70000005062c00032e7c00024e007580303001c7001ddd769600000008f009e025805030a72868f0b6c04fcef7781978bb200001503dfe862b0001c60ef8b000000004dbf300000ec47c20f800000000d7003a0c12c0000031d3bc0000480380005fff258000003241),(4,0x1111011110110011,0x25806af9d80000acc001d802ca24690e00000001c602b81d79800304a58e000001a7000130060c0003e0049d8002ef000cf002a42e00004f01ffb800085bc46bf800000001fc03cd80668dd933e000136000078005b0003e30004fb80036ec6bf0000000f8add9e00000006c3dc00004d600d13c600000e0e0007b1eefc0000009802367f7b45)]),(2392584,[(4,0x1100010010000000,0x360d9e41cd521b042e612e9499a1a700baac16f14d8385fe0004ace000008e0fea151800ce82f000006b0196005be0013c0123700009c1a6e60000001bb003e600016c00185e000),(4,0x1110011010100010,0x50390c000c2ab0fa1a06004dfce7822fdd6f8000002600cdfd60000178c00a3c001bdd6000023601e7006d99d0708e842de7a098bcae4192),(4,0x1101010110010001,0xbeb5b00001e0f80004c0756e70000244c0027808be0031d7e00007f01a243497b000000007bdfe000045800df801ec011180156907e8f8000000014b004ee009605f802d8c0012b4700000d8036c024e3ee000008f9d2a920ca8616247d3460dba),(4,0x1111011110110011,0x2183c51b04c3246b53a0980dbfd800004ecdf68)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g10ok : ∀ e ∈ g10, valid e = true := checked g10
abbrev g11 : List ExplicitEntry := [(2101768,[(4,0x1100010010000000,0xc4d92f00000053a46b866000000004e580074dd6e600000003c0133c000ddf800033ffce0000003b60006d380075e00b74c0019f30009e9c00056036c03cf3b800025eee8d204c0040c004b800680756000000d18dc05c00000005d806980d5e0054f700028be0000f003b00a8c00960020010ef68e14),(4,0x1110011010100010,0x1af8b39b036008fc4e411400fefc000b2afdc68fc0529a368830c060de2),(4,0x1101010110010001,0x68a8d780000063004cf0000286000227bf00001a45e00036e91f7000000159800a3a782700000005f8004c04b018428fb00011ffba5b602c833248c00000003e5e00075c00398049300306000c9c000713000956e0002fb80006001d6f000695e8026d80000163bf96),(4,0x1111011110110011,0x2c87edd56000000001e7000c2825ec00000036d0600002b300120c001430056acc0000af76b0000031c4f3a18119cb80018b7d55800048390fd44603d2b0004a3d0cc50600080478a)]),(2363912,[(4,0x1100010010000000,0x5dd06f600000006c046380000007180102b218c00000006c2659f00000004d3c0007fa865c00000073c0075b7b800001b38008e0141b618aa6f016d800018afd2041460021a740a26db11003e039c2),(4,0x1110011010100010,0x16cc0051ac001ee009e009a15621c00000004d5c0015180083f8000b7818000097c0060f8000b80390361e91118011b3000170108c006b00d760001c05b60075803d60061b64d4b78000b804f0026027c5d08ae00000000bb00fe0256314c00000193801078f6000027417c5cc000000066c00),(4,0x1101010110010001,0x1a424abb7000002536df490db00008ffd500e031802603db80078e000fd5f600001bf0051d833ec00000011b004d58e00003f2560000ae00cc010106fb605b04283000d3dce0a002bb1740a),(4,0x1111011110110011,0x0)]),(2134536,[(4,0x1100010010000000,0xda04aee78000617a3610db0234cd800047074854d56556007522b99b06e009e2bbb084361b7352c0001a12e40a59972192),(4,0x1110011010100010,0x29d8002bbef000027803b013fc600011b002b898000bb801168c00000600c8197657bb00000c0f23c90346b2000aeb7d1f83a8e00011dfdd4c03af3e400483a),(4,0x1101010110010001,0xdb6c1190330fccdb00227f788900dd268a200494ca7b4483398000016ffcb405f57edc2),(4,0x1111011110110011,0x86011d8f0000df7d00a10392eeae8e9b00ae2c000ef9eda10035c9fb708)]),(2396680,[(4,0x1100010010000000,0xb607ca8e380000063307d9780000000117003aeef0db000000015808d78005fc600096011b02933a780000b387134b6031b50ec2c000000004c03504c00016be3b000001d70001e00a8c0094cc0006700a1b0000bb9c782b021f5cda1004b061002),(4,0x1110011010100010,0x28f00638001e00079c0003e00c262600001e7800c8b0006d90c3a7d73dde4455c0004a587b1b60005c1df08),(4,0x1101010110010001,0x7ac000bc600013ac001b16b0000077f0004a2b9370000002c8f80002fe0001c0158060780035800),(4,0x1111011110110011,0x6710f000006700170024c0014ec0013f5700006700a9d8001f8a980000ccc009601141853049df396b013c0ae00b8024eee075800000003c3178000019c01f6c008301b4eabf0000008b000a0181061380000e00360063300023b000b7002d7000ce0106bb76b6000000005600957d180190caefe1)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g11ok : ∀ e ∈ g11, valid e = true := checked g11
abbrev g12 : List ExplicitEntry := [(2097224,[(4,0x1100010010000000,0xc6049f0c53700000000ec0657800b6003c01f8e3000040f00194c000dc7a34230d805f43ffecdb00e95fa0a6db6da24c29159800143ba02),(4,0x1110011010100010,0x1b6c5830799f69acb600dd5a0a0),(4,0x1101010110010001,0x81f401b22cd13fd6029cfd820),(4,0x1111011110110011,0x1b6436ca00641fd10db08add84e24db0001577b43615d7e003c6bced08001786fb258600066d7aa)]),(2359368,[(4,0x1100010010000000,0x32fe600002a6005e1bc0003ce0122600108dc00031600436ac000072fe000130c003f4d800056cbb16b80000000307ebd800004d27e0d0),(4,0x1110011010100010,0x1b6c0000903d91b643b53e74def004fb190ff80000000727c0000601b6c0045a5c2c3c000000014e01fc05b018bfc000013cd8000061ac000b8e79d7c00000004061fe80c83a971348f010eb7abee0000000278115c000c180002df8000411d98000011e2400f00000000ec03998009b6c00022ef75),(4,0x1101010110010001,0x6529ef80000002a4f00020c05b00c198c378000000123c00d3000ff0031806700e401860000000eacc00002130780000cb60018180033800382193000000409677800150bdd9042ff00240bc840271fb600008e0fba),(4,0x1111011110110011,0x9b6db8360e97b4f6e89813e2f008b29647a98600131ebe90380f16db000007b980031f000cc02770065801701e6c006c00bf4da21)]),(2129992,[(4,0x1100010010000000,0x20e09c80005dbe66277a30005c4c860bdc02883c0c0000005600b0f3fde2c00000000336004f01ac039e0017009206600000ce012ff4b670000000242d800030754b00094fb0d14),(4,0x1110011010100010,0x111c0016f800131a7000025580056038c01f58009053000100c9a56f000000007f8036de294013e2da06d8a3756027d7123278001b0980001e78010a7ac0000c8ee0006380c1266000062f800978e00016b039f0000002fef000286c000a44de0d),(4,0x1101010110010001,0xd30026a4e00016ce4c00008e9995d7000000006b800ec06af003bf60002aa680031e0d4315b6000078dde646c03e5eb00004e07230c800020ffc9b0379780364eec00000fc7da),(4,0x1111011110110011,0x86bf01c0000005b00232acd8000001b9802b300083f4fc000000a7c06000015f8012e012c006c01bb5027a98600c47d92c9804483000266001b000c4022180000001bc0129800f99c000276700003a2b8000141b60d)]),(2392136,[(4,0x1100010010000000,0xa35600000e0300f7000026f42bc000003ae00bd800de005c74bc0000090600068780002000af3ede9281b01b4e6000538e00000dd5a31b403bd4fa36ac12b800fb6007b3d0bc0000025ae670000003700373007e22e6f0000003dc50db8000001fab3b98000003a172ccc0000005b8700022c00009e000069a9),(4,0x1110011010100010,0x11d6d86d4c2d77804e80c0001e4b30146e8300004c02bac758c00000037dcd800012c007015c06db00007f7fc56a5f60000741380009ae6000458003e0057028fc001cc5ce00000c7001e3000e78027443b0000013c036d8062c3d1fe4d),(4,0x1101010110010001,0x986e0072a5c0000a97a288dbf42447508de5e940573d2953f2c000120ceb000005cd8008580178042ec001ddc004aae0005e5b600002e30019f0060d15d80012a6b0360d),(4,0x1111011110110011,0xb71c000397b0000198035809e017e00ceb000a18012b00100a4ffcdca6060002e4c0000469e0b6000bcbe88)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g12ok : ∀ e ∈ g12, valid e = true := checked g12
abbrev g13 : List ExplicitEntry := [(2101320,[(4,0x1100010010000000,0x6db6c14300018b980000424fd26d95ba4d800a22bac8432d39f21b6a8),(4,0x1110011010100010,0x72137800000ec01822fc000003df50a300000007afe000ae04580325c0012c006c3e6000a131f436dbd618130cfb7c6c0098ff2a),(4,0x1101010110010001,0x50c00a664e06000000180380011b006bb283838000000017800eec000c47e00002fc0008e006600005fc4f22436db33658bfb00047ad110685b000013003300b2f8006cb62c00000232700003380884c0001d8012f80155800e3580007edf90c003d357dff5),(4,0x1111011110110011,0x230608ad803e6e86ed19586f003037ce98044fe000c8cfec52302829f600000d91f636c000da7d8a)]),(2363464,[(4,0x1100010010000000,0xdb000e639edcdb00f9b630000129b90254034c000010e00278e000f7a60007ef00020c00466417c0000013c032b00149180000b7007a2c001c0180017b002ba3e00002b010e6c000871e0006809e00003b8b80003fc00),(4,0x1110011010100010,0xd2029009c000000004f1866b800000014fc0075c001a46000081c00a76004b0193800d8f33c3d0da62e00e8f8004020c00034e01f2c5de600000027f800418012c4b6000006b6000a3004b0086c0008bde85418073c3fb75b608d74fa83a),(4,0x1101010110010001,0x26c3b10ec0003fbec01812b1600042ee14310004ea006fe96003677d80003ca7e29b4646db62450b1800097ccf442),(4,0x1111011110110011,0x21b6c61b8c0095590d8a6db0002a8f6f19b0002383e08)]),(2134088,[(4,0x1100010010000000,0xa5f80026f6cd700000055c2d0ef00000003bd5b000032b00006015c06660031ec0015bcb80001beb00034c042c0121af00007f00bc005f8001a18007b80a2f60001bf30000118050435022c10b8638470a),(4,0x1110011010100010,0x906c015530e000011d1e44de21368d76f6348de936c072fde00012c6bc925c004c003c032c02f6004f446000044e00b6c012300f075b773800000000e60083004d6001b680810f6000daf0e75),(4,0x1101010110010001,0x680cf083c0006a87e49b6dd23e30009cab423800000006ae0065801e59ca89c0000000140e00052b800062df00009d59800013958000bd68c0000a3002ee00409b85d8000000193f00061d8004a8cc0001c6034c03e98009180133eb1f4c000000005b061a1800000013124b000008f6c0011e007faec09),(4,0x1111011110110011,0x1b6000b3130000079dfc1400062dc0004fbf749300001a77b106f5f43628)]),(2396232,[(4,0x1100010010000000,0x35dd0002e85e84082b0ef6dc206144c1800b37d1b623008ef23da2),(4,0x1110011010100010,0xc09270022ae0000171d7e9b4e600dd5800089f89144147000003dc033a22ecc0000002e8b000337d4f000001fc062700360700003f92e3000000258017600340af1d38f000012fdf934),(4,0x1101010110010001,0x240213378010c559ec886d8a9b026e17a14db628),(4,0x1111011110110011,0x10c008368e5f20b9fa0026b9b468cdb317387436cd99552bc002453a1e21851cbc0055f3a62218000a6af92)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g13ok : ∀ e ∈ g13, valid e = true := checked g13
abbrev g14 : List ExplicitEntry := [(2097736,[(4,0x1100010010000000,0x1b6e2cc5f00015797c09b215c4eee0054ff98000357abaa7800000015cb6f10b80000000278177803180ce0051c600010c1e0003c3e000d3fc0000),(4,0x1110011010100010,0xe80861730aabf454c0234f00001d95e881c70007f01763b00000b802d33a4e70000000135cb3800001564c0000ff002fc00cc01300e035ef48d3408a5c00029bf92),(4,0x1101010110010001,0x5f800d6c0106005601c298000ce0037002fc0021802be7e0001ea6be8b7f002e4c00038017014d1cef00000091e007a7000215a86000001830069ecd1c0c000000015c04f0108218000012613000066c00052c00062c218bc00000023ae001018018b001ffb0000c4c002960045e0017b000),(4,0x1111011110110011,0x280a8a5afe0000040fbc0db6526c78004a1dcdd841c010b005a0d7e57000000005600f600b4f800052844f580000000865e3aa600000003ed4c6bae000000000430002d3d42812c30cc0000ee79d6d81be6000ec013d85800001b96000627800baaf00019602f01d30000036012b3da9)]),(2359880,[(4,0x1100010010000000,0x1b0000ee27c969f43092e4d6a008180b72c0034860000456c804c0c000bc01f86),(4,0x1110011010100010,0x360f237bc57c91b60006e5efb44e0241def3b03414ebec915e00607401e0000000b80bb8013e34f000001d600db6e0000e733800016c0f78026c000093f7e0d),(4,0x1101010110010001,0x436003dd2c7fe98369cc001baba1d0fad6000186003803dfe5c000000001e399800001580287f9f00000040cc0002c70700000f0e4c0000cbc004304ec00000278018d25800034fe000f860004c70000b804b800cc02b81d7800aa9696060000000036b8000),(4,0x1111011110110011,0x465616000001519e4891800000001a7c0078700041b000fd804b01ee007300da0d80001ca5d91c0000001b606c4f2d154)]),(2130504,[(4,0x1100010010000000,0x37400fb454d8a683024078c20558e0330ce0001cd66000122bc00022c0bc00001be01772d43f0000000c6021161de000000fc560001ab60006d84c2dc6c210),(4,0x1110011010100010,0xdb000110fe9b603508ef6487af6d800004d4c003b17e0000b700e5c01bbe0005b0061cc881800000037801f78c00034c0638071c321b0002c2fa599d1c001a5a60001d601fc0defe6a0700000000b5be116c0000000032e1d8000000db5800076315f000000e4c00dd2b3800002780ba780061d800a4d4b800002574c0000),(4,0x1101010110010001,0xe3de53ce000061c7291800828f6da30411d8000470700000b67c0a0002383eea132ca87800000019e07c00002ff7bc8e000000028c003e18000c8e00007800ce00),(4,0x1111011110110011,0xdb03bcb5d5f430369cc000dd5a3a6c03c0ae8de990000835dfe8)]),(2392648,[(4,0x1100010010000000,0x40954dffbf36c808a937800069ff4d4527fec00000ff801c6029c99be000000df0021a0e00002805a1260008487a31480bc7d4a1f62600ddee73042),(4,0x1110011010100010,0x607dbec4942e954ffa5a4bbc86a0c9c99b7ba08c05bb6000e27c28),(4,0x1101010110010001,0x336d5130000001c5e00013009b16b9b3000000007247ca23000000000c6e0003ae005e001300549380000),(4,0x1111011110110011,0x6c02af160001147a1840000c3ff74db0004aac00008e9ef0e2a7c38003e9ea0e8980177f3c00000ef9f6461c413d1b06)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g14ok : ∀ e ∈ g14, valid e = true := checked g14
abbrev g15 : List ExplicitEntry := [(2101832,[(4,0x1100010010000000,0x4db0000151ff06c001073ed19b1a7a990dccb49ba1103ddd40008e0f206470700869c802),(4,0x1110011010100010,0x8d3e008dc5ef1d06001fef6a8731e599c006c91b99141b612fbb69492ca30000296d21c0000030f8fec00000325b9fc0000026b0040f0031f004f002d80106024d800f860007b2b000058308a6fcc1d9),(4,0x1101010110010001,0x6c620ee002084d356d80002f2faa0d6580016c03b01d12bfc898000000011b800e470007ade00032980021b6026b2c000f046000006b4ed5460133f7dbe6601432743a),(4,0x1111011110110011,0x9d87c000059db00016c020c00a0d2f7800000047e5800005980313c003ac023274600000ac7ac0000db068f3760000b5dfb0b8166f8b0000fadf90a46c1b4e7ca8)]),(2363976,[(4,0x1100010010000000,0x208f437230090c45c00000bb7dd8d3000377fe000002d5fe3608749e78000010b78a602c11e000151788d80105adfb46),(4,0x1110011010100010,0xdb41771b800561a4e8ccd8264bc0000566f831813a0007f3dea6db60011c1c000074fee8),(4,0x1101010110010001,0x230281e7000088742384f46c05fe75e8ea6da06613b608200b6b5a9e28),(4,0x1111011110110011,0x11b00000187fea07ebd800208f9207009700c7c001a381337c0000000025f8004e1ff26d6000000001a8dd800002749d6000000bb0005f80203c00273300000)]),(2134600,[(4,0x1100010010000000,0x5b113d13b000000746fc29ab990117e0029c0015807ac01eee0008b53800007ec00d3005d980012b0029f8004d833ac1cc000022b7d1aa462808f3bdf230047070000e75a62),(4,0x1110011010100010,0x1ffb600a5be000011a1e47416ec5f9b45b60000b27db11ca6f0001099b7838),(4,0x1101010110010001,0xd402c0000fb2c001c9a78d700000002c6004a57d72b800000002b005824c000028e00358039e0020e00327b0003c1b0c6980000000fc2da103000000014700fc4bb0000079b80034c04021e3e744),(4,0x1111011110110011,0x3e32ff4c0000001ab000f2b0000e60055c0093f0006e82d6e000000614e0009ce97b000000db00c79f43fb2c07fa7c0000612f2320002ff6bf2c36d80028bf910c07fe3d8a)]),(2396744,[(4,0x1100010010000000,0x65802ef078e000000586c41c0000009700238012d800001c0023c06cc903fc000000081800d937ebf00000000e60183aa4c00000fe012c0019c0033e009606a6b2df3000000023c0213002bb80c000015800),(4,0x1110011010100010,0x1436c00012e7f46c1043c0028919e0c430723258005627c8836c0073c286c0270f000213d000000420f6c14053fe1fdda),(4,0x1101010110010001,0x36d92c1b612e396c0000879dc090af6000414c600002c90ec00000c1b80000264ce96000000016c01d80389300015c0176c0009e380000),(4,0x1111011110110011,0xc0593e001607b258294f6012ea5cfa2130143cb80007eb39d60007973e00000fdbe136d827d919e86ccdb008c51c000340bd1e2)])]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem g15ok : ∀ e ∈ g15, valid e = true := checked g15

set_option maxRecDepth 50000 in
def rows : List ExplicitEntry := ((((g0 ++ g1) ++ (g2 ++ g3)) ++ ((g4 ++ g5) ++ (g6 ++ g7))) ++ (((g8 ++ g9) ++ (g10 ++ g11)) ++ ((g12 ++ g13) ++ (g14 ++ g15))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem covers21 (p : ℕ) (ht : IsTerm p) (len : (Nat.digits 10 p).length = 21)
    (hc : (Nat.digits 10 p).toFinset.card ≤ 2) : p ∈ answers := by
  have validRows : ∀ e ∈ rows, explicitValid trial answers (fun k => decide (k ≤ 2)) 7 4 e = true := by
    intro e he
    exact capValid_sound (((goodAppend (goodAppend (goodAppend (goodAppend g0ok g1ok) (goodAppend g2ok g3ok)) (goodAppend (goodAppend g4ok g5ok) (goodAppend g6ok g7ok))) (goodAppend (goodAppend (goodAppend g8ok g9ok) (goodAppend g10ok g11ok)) (goodAppend (goodAppend g12ok g13ok) (goodAppend g14ok g15ok))))) e he)
  apply explicitCoverage (j:=10) (cut:=7) (depth:=4) (prefMode:=lowShape)
    (by decide) rows (by decide +kernel) validRows ht len (by simpa using hc)
  intro pre _ t he sig
  apply decide_eq_true
  have inclusion : pre.toFinset ⊆ t.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (prefix_subset he (List.mem_toFinset.mp hx))
  exact (Finset.card_le_card inclusion).trans (symbolsCount sig ▸ hc)
def l0 : List (ℕ × ℕ) := [(101000000010000000101,0x6b013c0ae00b8024eee075800000003c3178000019c01f6c008301b4eabf0000008b000a0181),(101001001101100100101,0x380c600980f6e001e38003f57d800006fc014760cfb000000046c01356380000fc9580002b8033004041bed81),(101001011000110100101,0x5dd06f600000006c046380000007180102b218c00000006c2659f00000004d3c0007fa865c00000073c0075b7b800001b38008e0141b618aa6f01),(101001100000001100101,0x2c87edd56000000001e7000c2825ec00000036d0600002b300120c001430056acc0000af76b0000031c4f3a181),(101011111101111110101,0x46460004f4413e7800000006fc001c04bff8000fe04f78005abf00001fbfaec000000906d81),(111111331333133111111,0x11e019380063c009ec01bddf074c0000000b478006300fbc000380e96c000c1f878053ea9f91),(111121221212122121111,0x38b8001a98002b01b4580034769600001d30f85700000009db80005bf078000002fc0156c0094e007f02ee00dccbb363e1009),(111131333313333131111,0xa5858c000004b80699e000a21e0001c0c0005b000b804f00106001b600010b791)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem l0ok : ∀ x ∈ l0, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def l1 : List (ℕ × ℕ) := [(111133133111331331111,0xdeea73f000000111c001a18007180b8c013c0169800013c1f9600000005b006930006d8b1ffb0001a5b991),(111151555555555151111,0x1ade00099d633fe00000000238022340c23800000011e034c028c02ed198ffc00000003b7001b500aee730001079c821),(111155555555555551111,0x83000cc029c05f896000043c0197803b673800015d833000004ca78000659c92db00000003578007ef800060c015b58000eb7a21),(111161161161161161111,0x33f809bce00000000392f8000078004b003dc0478013018c02cc01f46000438013f84b4f0000000293300f29a29),(111222221111122222111,0x4634c0000789da71f600000000212580002cb0019f003f802cd3fbec00000019dd213000000518600003802638cd71800000000dd5a09),(111333311313113333111,0xcdf96e000002d806e26f80000498c0021f7c000149800a55de00002ec01a5b2f4600000002e01f5b9f18000000c1f5673011),(111515515111515515111,0x163008b017bc00b60543c000060065430000cbc0020b000c4870000c06a8d8000ac1a821),(111911191191191119111,0xcde0002601c6f00038d80028700123a4258000002580d95dde18002c8079c1)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem l1ok : ∀ x ∈ l1, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def l2 : List (ℕ × ℕ) := [(112212221111122212211,0x8bc007ac006ac0011c0183ac0001b802bdb0003f650e70000006580ae07b80b9180036d180ab60ba09),(113113111111111311311,0x50c01968e000178c0005180067013300b997e000000c009078600001abb000620056001ebbb6011),(113133331131133331311,0x1d2f000367c002fc000430003df56000007c00e2580050604f0000032083e607000646e000012a6c11),(113331313111313133311,0x830189e0029c30007e7b8000607c000122eb000004d37dc0000066f0003b22a3000001358011b8004b004836d91),(113333111313111333311,0x35300393800b6017ec002335f00004f03a9c001ae00cb004281fec91c811),(115111111111111111511,0x6c177c000004c04ab002d61c0004f001e00a58026b006301e17000728d70000336006bfb0000238055626c000088e7421),(115115515555515511511,0x2b6787c0000012e001301c6003f600112f57000001b8027800700730006e0036d803c208ffa1),(115115551555155511511,0x68b002d8190bc000c32c000d14c000409f000032e0000600a80d5cdc00000004d80000584fa1)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem l2ok : ∀ x ∈ l2, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def l3 : List (ℕ × ℕ) := [(115151551555155151511,0x1d3ec00089ce3000011b009604f03f80e2428ac800001f27a1),(115515115111511515511,0x186002602b81fc023b00000fe000254839398000000059abdec3800000000834d0000babda1),(115551115111511155511,0x41800091c0001246001952e5ae0000000f700258028db000265800383800100cb3b4fa1),(115551155555551155511,0x2b26000b38012e00747e07700000005cbc000747f0000078042912700000012ce00016c021fb46da1),(115555555555555555511,0x5560004c05380f36007c30027810b001f9c00097de00010860012c09801b47da1),(116161166666661161611,0x38f00686005e22c00005600e600cb380022c028c010a1736da9),(116616616666616616611,0x82536000015e008300d9b6c00005c423738000000570006009cf61ae58000000038c00ac034c0260000dbfda9),(118811188111881118811,0x28d6000351800ce02a9b146f30000000057022dd80013c06bc0058b030e00000001c003c003eaae0000023b600011c1c0375739)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem l3ok : ∀ x ∈ l3, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def l4 : List (ℕ × ℕ) := [(118811818818818118811,0x266aae9c0000000074f00032d90606f0000000022836faa3000000002b0780006df0015613b000009e44f0000064f958000031ac00264dc2b800000067e00630250db9),(119191191191191191911,0xcf601d7600000006a30010c5bb560000000748c0007cc0133009070003ce8c0000bd54f02c0000000c4639e003096c0000c4e7c1),(119199199191991991911,0x25c00a02e00009860022fc02a1f000000007f5c000bc03e70037e1c0001e380096031085e002263edc1),(119919119919911919911,0x1c02ec00e79ec0000296002bc014ac3000023180070d980001560063014918001430c792c013ea65041),(121121112121211121121,0x37807dac003f814f30e7800000006007178003e7c678000013fc0de000000303e0000ad3f89),(121121222222222121121,0x4c0273f000377c000ac9e1b0000002660041423b0000001efe0005b020c036a9146000d0b989),(122122121111121221221,0x2ee00409b85d8000000193f00061d8004a8cc0001c6034c03e98009180133eb1f4c000000005b061a1800000013124b000008f6c0011e007faec09),(133131131333131131331,0x2860053327030000000c01c0008d8035d941c1c00000000bc00776000623f000017e00047003300002fe2791)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem l4ok : ∀ x ∈ l4, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def l5 : List (ℕ × ℕ) := [(151151155515551151151,0x29953d18600000000b60073357a678000000016de000bc0166008b014bb8000dc9f0000316005b560003621a1),(151155515151515551151,0x3b1780013c3dfbd800000037e00e64f9fe0000000f0dce0000069436f00000079ce000652580006d800183d7a1),(151515515151515515151,0x17eeb7c00000130066feb00000bc60051e000deeb000011b00f38036cce83847421),(155111111555111111551,0x63024f8629b8000000076032bc005b001e00fc718000207800ca60006e3d1a1),(155111555111555111551,0x380f16db000007b980031f000cc02770065801701e6c006c00bf4da21),(155151515151515151551,0x18b803a3e00100830000d3807cb177980000009fe00106004b12d800001ad80028c012c021b00022f7a1),(155515111515111515551,0x18e0330ce0001cd66000122bc00022c0bc00001be01772d43f0000000c6021161de000000fc560001ab60006d84c2dc6c21),(161111116111611111161,0xadc0010870008b01fbe3de000001f9130c0000033fda98ec000000005f4f8b0000003c6c001eb0043ff0003f3c84e8e000000001770003b00d800f9bda9)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem l5ok : ∀ x ∈ l5, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def l6 : List (ℕ × ℕ) := [(161111166161661111161,0x4c07bc0034c006a2f91d8000000a8b300011d801f0db2b300000000e180096006eae8006f16dfa9),(166116611111116611661,0x12b800fb6007b3d0bc0000025ae670000003700373007e22e6f0000003dc50db8000001fab3b98000003a172ccc0000005b8700022c00009e000069a9),(166611166111661116661,0x2d81be6000ec013d85800001b96000627800baaf00019602f01d30000036012b3da9),(181111188818881111181,0x1b62148b80000000098b03e0000001c7f121b60000000191c005c7700007cc00178098145800007ec016c01ab60000baee7f00000013000b1fdb9),(181888888888888888181,0x6710f000006700170024c0014ec0013f5700006700a9d8001f8a980000ccc009601141853049df39),(188118888818888811881,0x16e3800072f6000033006b013c02fc019d600143002560020149ff9b9),(191919191111191919191,0x62b0001c60ef8b000000004dbf300000ec47c20f800000000d7003a0c12c0000031d3bc0000480380005fff258000003241),(311111313313313111113,0xe780083800c9ec000f06c31a600000003f0b6840c000000051c03f12ec00001e6e000d30100878f9d1)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem l6ok : ∀ x ∈ l6, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def l7 : List (ℕ × ℕ) := [(311133313111313331113,0xbf001ad8020c00ac0385300019c006e005f800430057cfc0003d4d7d1),(322222322222223222223,0x1f197fa60000000d5800795800073002ae0049f80037416b700000030a70004e74bd8000006d8063cfa1fd9),(322223332333233322223,0x12ca30000296d21c0000030f8fec00000325b9fc0000026b0040f0031f004f002d80106024d800f860007b2b000058308a6fcc1d9),(322232332323233232223,0x7af6d800004d4c003b17e0000b700e5c01bbe0005b0061cc881800000037801f78c00034c0638071c321b0002c2fa59),(322333223232322333223,0xff0031806700e401860000000eacc00002130780000cb60018180033800382193000000409677800150bdd9),(323232322323223232323,0x130060c0003e0049d8002ef000cf002a42e00004f01ffb800085bc46bf800000001fc03cd80668dd9),(323233223222322332323,0x181f0000cc00a5998000090dc00031e00038096014700288e0014f853fc000000d300c0fefd01fd0c52fc943f59),(323322233222332223323,0x7f0000cd296600000063006c2677ac000000034f0027817bc003b006f009fe0010014af9d9)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem l7ok : ∀ x ∈ l7, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def l8 : List (ℕ × ℕ) := [(332232222323222232233,0xd41e7800000f86000b80d75c0004f59cef80000002b801fc0013700037009606db800caf0013a9eb000007c430001bf3d9c00000db803b8cd80000f4da59),(333131333313333131333,0xf80d80003b85a180000042e005b02fc0030c2600000dc7fb000018f802580d8001addcfd1),(333133133313331331333,0xa2e0039ca24ce00000011883f000005d8009805ec0163003f600343d8000e8160006e2ec0001be002d61230000003e41c00016c06c003f53c00003d37d1),(333233233333332332333,0xb6017e9cd65e000000014daffc00000e71f00003700b4b76000039e7e0000379920e00000007b0c000074263800000d18ba1e0000002c45927060000000123006c000dc67dd9),(333332233333332233333,0xe69800040e3e00006f980033c60002d980020c011e0151800c03af7dd9),(333343433444334343333,0x13133800009eb00051c0032e8ac0000041807f802780193e7000017700bcb0012c02d0bd7f3c0000000045004af4cc0000d079e1),(333443344444443344333,0x1dd43000007f56700000511624c6c00000003264780000d460006ec00783e0003b012c00dcfc000016b3037000000087860002802c65c7800001117e1),(333737333333333737333,0x1f5f0002cd8002dc00d7000dc01f4c003beaa09df0000000019fb3a84e00000000a5e0034c04802971f000000039700104481b677f00106bc779)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem l8ok : ∀ x ∈ l8, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def l9 : List (ℕ × ℕ) := [(333773777373777377333,0xff7817600000057c02fc02c1f00022c04f0372c95f600000009e0017006302580461c7f897fff9),(334343333333333343433,0x1cbf800013019ecb1f7000000023de000549c0014cc005de0055d5800074a38000680001871fe1),(334344343434343443433,0x238024b300052c0186004d6000fd9c00003808a1460000630158ef80000d8008e0e461),(334433434333434334433,0x8e8780000160780000b351c000103c00a3801247e00003780282ca6000003bf07ab80000004b4bc000070700022310e5879e1),(334433443333344334433,0x8a15700001ef6349b000000071c005bf600032f0035801700543fe00003f8092678600000008d714f80000000e3f013800b88f9e1),(334444333333333444433,0x9801c77560000000c0176004b0045dbcd30000000b6023b00120360116000000001700526001c22951d9c0001fafa61),(335533353353353335533,0x2b6096b8000000fe02cbd8000c180285f8000205c2b6000000327e000293001c780c0000dfbe00025c01b00d981b000014e3a69),(335535553555355535533,0x20c003fc038c02e8e000973000c807000051803bf4c0001a4e00043601a5ecdcfe9)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem l9ok : ∀ x ∈ l9, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def l10 : List (ℕ × ℕ) := [(335555355535553555533,0x1301f460003b0025c004370006eedd7f000000057f1800005390c22f000000006bc00ec9e0000db6001058009bf00034e5800048501c52670020f3a769),(337333337373733333733,0xc606ef8008d800e6002b00ce039c682e00000069802316a1f00000042fe00096032a00000061dff9),(338388338333833883833,0xd603d0c0079e98000b64e0005e58002cc007e9300003f6c8c000018d5f69e70000000080be00020083fedb05),(338833833383338338833,0xdf004730016e6030000033801ecfabf2600000000a9e39800007ef800c6b0017ec00980096fc00014c7405),(343333444444444333343,0x4bc1226000000208c00387c0010be0003e6000886b80000a060011c00b806db3192e35dec1e1),(343344444343444443343,0x103e8838000000133079e0000023c040ec002ef3800088c00c600ada3000005601cec0063bc3c00000db6c03ca456000011a5a61),(343434343444343434343,0x195318e000000a0c5800065cf800049c00eb006060038e003bbaed2c00000011e013c04b00a0614e50d1e1),(343444444333444444343,0x61380000e00360063300023b000b7002d7000ce0106bb76b6000000005600957d180190caefe1)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem l10ok : ∀ x ∈ l10, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def l11 : List (ℕ × ℕ) := [(344443344434443344443,0x13b0f80000b3b60002d804180141a5ef00000008fcb00000b3006278007580464e8c0000158f580001b60d1e6ec00016bbf61),(353355553555355553353,0x7ee0073c032c06980c601be6821c0000000c13380001132c0002360002feb7e9),(353533355535553335353,0x134d52c00000287000b43ba9c7c000000009bc00560333355a180000001a60062d38ac6000000015017800012e005ade0173721e9),(353533553535355335353,0x2ec02ee00e8580009600dc78002caf8000d60063d2b0000037cc003cac006c9cd870000003a5de00009804cfaf47e9),(353553333535333355353,0x626c9780000029d235c3300000000272c003a6eb7300000001e0099e0006efc00019ffe70000001db000369c003af005ba6000cf98004f4e0002b01b601e79dc00012f77469),(353553535555535355353,0x16cc0051ac001ee009e009a15621c00000004d5c0015180083f8000b7818000097c0060f8000b80390361e9),(355335533555335533553,0xa35600000e0300f7000026f42bc000003ae00bd800de005c74bc0000090600068780002000af3ede9),(355533335535533335553,0x38e000fe02ec76000017005a6749ce000000026b967000002ac980001fe005f8019802601c06bde9)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem l11ok : ∀ x ∈ l11, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def l12 : List (ℕ × ℕ) := [(373377373777373773373,0x7b4c00004c030276c00002ee01821800216009b08c84c0000000781e0004b008df9),(373777337777733777373,0x53b000577de00004f0076027f8c0002360057130001770022d1800000c019032ecaf760000181e479),(373777737737737777373,0xa3c018e00078001e70000f80309898000079e00322c001b6430e9f5cf779),(383888833383338888383,0x16c0636a1d858000000009806a0980002d7c76000003ae0003c01518012998000ce0143600017738f05),(722772777727777277227,0xf700a20f0300000015802c3cff78b000000000cd8013c06b00e78005c0248198000033804bfd2d9c000000090b60000c1d52c00253ec345),(727272722777227272727,0x33e000136000078005b0003e30004fb80036ec6bf0000000f8add9e00000006c3dc00004d600d13c600000e0e0007b1eefc0000009802367f7b45),(727777277777772777727,0x5aa600003317bc00000223000a25cc000077e0083005ec005b00d9720c7345),(733377333737333773337,0x1195858000005467922460000000069f001e1c00106c003f6012c07b801cc0368360000729764700000006d81b13cb455)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem l12ok : ∀ x ∈ l12, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def l13 : List (ℕ × ℕ) := [(737377777777777773737,0xcb0054f80025807bc03e0a4c1f000000020700034c00601bc00023c00e0e00030d84a1ee6b455),(737777737777737777737,0x81b800066006527df4c0000000a2de8c00001bf008b0067002cec000603c0000e78003606275f355),(755577755757557775557,0x1070042c016835f95c000000015803d802d3e00014a113d6000000021978ea980000000fb531aeb80000000010c000b4f50a04b0c3300003b9e75),(755755775777577557557,0x25c004c003c032c02f6004f446000044e00b6c012300f075b773800000000e60083004d6001b680810f6000daf0e75),(755777575777575777557,0x8f010eb7abee0000000278115c000c180002df8000411d98000011e2400f00000000ec03998009b6c00022ef75),(767667777767777766767,0x13001030012e001a01d580000034637017000000017601a6035780153dc000a2f80003c00ec02a3002580080043bda385),(772222227272722222277,0x670015803ac010b800c79300002d281d980000000c18010fe60000659e45),(772277722222227772277,0x10600df98001ee00606001018012bb0007846000313000bf1a7800000408e6000013046a4398f45)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem l13ok : ∀ x ∈ l13, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def l14 : List (ℕ × ℕ) := [(772722727222727227277,0x1b17d1c000004f030600a1802d80704700002b00874de000016df000746e0007f0033d30000a140fa1283000044fe45),(775755755555557557577,0x1b4276000005de5b8000015c0cb0140560000c0c0a160000001f18683000000e8c013b802fd801e9c0082c9800028340ccb61b75),(775777775777577777577,0x11f0c000067f58600000007018c0a3c010b3978a30000000003447d8000002d8084b001b0684bc000036c9f75),(777337337373733733777,0x11c01ac2600013b5f1a33800000000fe007ac00588e5d3bc000000018738001d7002478004780913e0005038006d9293401c00002f37455),(777555755555557555777,0x2600f6003b8025805e0178c003c5689de00000006db75),(777667777666777766777,0x48f80018fc000d800330029ec0060c00ce002f78002bf004bc5790e0000000fee9c000186335470000000ae00980830195d1b90000326f85),(777777727272727777777,0x1fe3e1b9700000000d160000c02ee015c0c1805380823000c7c002d260005df23800004db45),(777779997979799977777,0x3c0061801baf72587000000003752e300000285ceb18000000d238006d18001058003dd800cb00cb6002c03c9300671e43a5)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem l14ok : ∀ x ∈ l14, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def l15 : List (ℕ × ℕ) := [(777787877787778787777,0x3f79763bc000000076b800b603004c000277003be0001e002e0425c0000023c00f0700027dac0007d660009b0015b4c00007f7495),(777977799979997779777,0xed2e859c00000018c06158005f2f5586c000000018600bce0023ae47c00000357001402e346c00007e9c8a5),(778888877787778888877,0x2602dd30003b1c0025806b456e000000b3498000176b2f000006d0025fc3e00003ec6e95),(779777797777797777977,0x5e01fb800e51e000079300025c02fc0587f73800000678053d5600006e95349c00000012475c0000c6051e0085f00136d994ff58000e12e43a5),(779797779797977797977,0x47805ba6b80000207003632f99c0000000f0e70000199800ca09600000ec06e6005b0021ba5),(787778888787888877787,0x89d8003ada333000000249801719dc000015f9bbf800000017804de6c0000343000cc324780000058c01d1ac64ee000000016f0040f1c70000160acf95),(787878887787788878787,0x6fc00f60088c00ab483f47c00000000a580277004b02fc016c600095a3800006c01b601271f70000047ce95),(797997797999797799797,0x68a8d780000063004cf0000286000227bf00001a45e00036e91f7000000159800a3a782700000005f8004c04b018428fb00011ffba5)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem l15ok : ∀ x ∈ l15, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def l16 : List (ℕ × ℕ) := [(911191199919991191119,0x149ffb000003fe007180a7266f80000037c00868380000a0168498002121e8c5),(911991191919191199119,0x6e8300004c02bac758c00000037dcd800012c007015c06db00007f7fc5),(911991919111919199119,0x34c009a9380005b393000023a66575c00000001ae003b01abc00efd8000aa9a000c78350c5),(911991991111199199119,0x2238002df0002634e00004ab000ac071803eb00120a6000201934ade00000000ff006dbc5),(919911119919911119919,0x7e98000b5b00026b0027e700030170004b2e0000a5a04c000001470064e0066b03800004db000004f1fc5),(919991911111119199919,0x1501700006380efc00698030ec006897c0000d70038d800357800495800671ea9d80000004129c0001b6c0184b50c5),(922222999929999222229,0xbf0014e000ac03d600f7700045a9c00003f60069802ecc000958014fc0026c19d60e60000115be8d5),(922229929929929922229,0xd6580016c03b01d12bfc898000000011b800e470007ade00032980021b6026b2c000f046000006b4ed5)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem l16ok : ∀ x ∈ l16, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def l17 : List (ℕ × ℕ) := [(929299992929299992929,0x1e63e69b58000000018be0031814b0051e298ac000000054c001300f07068b08000005497bd5),(929992299292992299929,0x419965ef000000002b010fc00c701697815c00000067019600ccb0003409c00005b000bf2b0000107663ec01e5f6e8d5),(944949949999949949449,0x685b000013003300b2f8006cb62c00000232700003380884c0001d8012f80155800e3580007edf90c003d357dff5),(955599595999595995559,0x15e00607401e0000000b80bb8013e34f000001d600db6e0000e733800016c0f78026c000093f7e0d),(955995559999955599559,0x53f2c000120ceb000005cd8008580178042ec001ddc004aae0005e5b600002e30019f0060d15d80012a6b0360d),(955995955999559599559,0xc9804483000266001b000c4022180000001bc0129800f99c000276700003a2b8000141b60d),(955995995999599599559,0x3278001b0980001e78010a7ac0000c8ee0006380c1266000062f800978e00016b039f0000002fef000286c000a44de0d),(955999599595995999559,0x32fe600002a6005e1bc0003ce0122600108dc00031600436ac000072fe000130c003f4d800056cbb16b80000000307ebd800004d27e0d)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem l17ok : ∀ x ∈ l17, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def l18 : List (ℕ × ℕ) := [(959599959595959995959,0x7a8c0001660001e011a2e5235c00000000063cae0000012c02d81fe1c000ef4b00004ea750600011c1c0000078be0d),(977977797979797779779,0x51051c00000f700ce88bb30000000ba2c000cdf53c000007f0189c00d81c0000fe4b8c00000096005d800d02bc74e3c00004bf7e4d),(977997797999797799779,0x6a5f60000741380009ae6000458003e0057028fc001cc5ce00000c7001e3000e78027443b0000013c036d8062c3d1fe4d),(977999797797797999779,0x7bc013ec643fe00000001c9f00001806db00116970b0f0000000053807f016c062ff000004f360000186b0002e39e75f000000010187fa0320ea5c4d),(979777799777997777979,0x2d81f2a38e0000018cc1f65e0000000045c00ebbbc36c0000000560235e0017f1800258046c0a4ce9e00002ce1c4d),(979779797979797977979,0x1118011b3000170108c006b00d760001c05b60075803d60061b64d),(979799977999779997979,0xfd805de008300614ac00000180142d60000d5fbc0000a5dc47000000334ee600000011e0001c1c000c305fd9f464d),(988989898888898989889,0x69014804e00000000278c335c0000000a7e003ae000d23000040e0053b002580c9c006c799e1e86d)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem l18ok : ∀ x ∈ l18, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def l19 : List (ℕ × ℕ) := [(991999199919991999199,0x18697049800000001648b980000004b000a46000511c00053b00075c02b804dce000055cb78000014b0046dbc5),(992922292222292229299,0xeb800dc00ad2b77c0000005bc031c06759e1c0000023600fb286c00000db0006cb7fd5),(995995555959555599599,0x19e01f18010ee0008e03bf00240f8000bbe600053b0034d24f000004b00560116bc000f780118000b6d7e0d),(995995559999955599599,0x3181231ec0000fdc007064878000003f81960004f3800008d17800021904ce0000002c20c00001e2c0009b60d),(998898999898999898899,0xb600fe1e0001bf006b000e00ecc0077d7000122780005603180cf0046c00e6bc6d),(998899888989888998899,0x32980013006f009e03f7b000231e001ee78002b8001180014896e000012c01d7713600000048445f000002d80268ec25d7dff7dc6d),(999299992929299992999,0x2db007b808eb8000b80848ec00002e966300000000b00021700021370000dbe0038c0724c000a01184dbdbd5),(999777797979797777999,0xe00e2ce00006a7b58000012e01c9f3000051805b03f819f0016c017e00f8773980e1af18000579fbd04d)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem l19ok : ∀ x ∈ l19, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)
def l20 : List (ℕ × ℕ) := [(999959999595999959999,0x63380019b001a80bf98000000626001cbbc178000000fe03c5300077430000c81600001f00420e0004f021600db20310c9ea00d),(999994994999499499999,0x58c00cb00cf0024f600003b6000197c00022c0009e0075b0ac00003543e00018e0f551c0000000d380204e6c01117f6000017d2ff5),(999997979979979799999,0x2478004418009ec0064697e000002780ce03a99300006b600ffb000c6e002580c4247364d),(999997999777999799999,0x16941800008b00e3c97e000000f601e8bd800017048630000004b005600dc010c5a38000045f5d04d),(999998898898898899999,0x4cc0054e2dcc0000003009ac660000000301e000033002ed50f0000071803d801f78004701fc0282800383898000062b686d),(999999899999998999999,0x10601359b00003d11e00009fbd67f000000015be0003330a6ce00000011bef00002fe9800012c0041f0001498006d80002e8f66d),(999999929222929999999,0x2601cf8016d8032ad58000060c2df000000d30085bc0009600cd8e00000ff9fd5)]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem l20ok : ∀ x ∈ l20, lowerCheck trial x.1 x.2 = true := List.all_eq_true.mp (by decide +kernel)

def positiveRows : List (ℕ × ℕ) := ((((l0 ++ l1) ++ (l2 ++ (l3 ++ l4))) ++ ((l5 ++ l6) ++ (l7 ++ (l8 ++ l9)))) ++ (((l10 ++ l11) ++ (l12 ++ (l13 ++ l14))) ++ ((l15 ++ (l16 ++ l17)) ++ (l18 ++ (l19 ++ l20)))))

set_option maxRecDepth 50000 in
theorem inAnswers (p : ℕ) (hm : p ∈ answers) : IsTerm p := by
  have sameRows : positiveRows.map Prod.fst = answers := by decide +kernel
  rw [← sameRows] at hm
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
  exact lowerCheck_sound (((goodAppend (goodAppend (goodAppend (goodAppend l0ok l1ok) (goodAppend l2ok (goodAppend l3ok l4ok))) (goodAppend (goodAppend l5ok l6ok) (goodAppend l7ok (goodAppend l8ok l9ok)))) (goodAppend (goodAppend (goodAppend l10ok l11ok) (goodAppend l12ok (goodAppend l13ok l14ok))) (goodAppend (goodAppend l15ok (goodAppend l16ok l17ok)) (goodAppend l18ok (goodAppend l19ok l20ok)))))) x hx)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
theorem count21 : OMA.R_oeis_a376118_R1_H3_R1.H2 := by
  have attr : answers.all (fun p => decide ((Nat.digits 10 p).length = 21 ∧
    (Nat.digits 10 p).toFinset.card ≤ 2)) = true := by decide +kernel
  have he : {p : ℕ | IsTerm p ∧ (Nat.digits 10 p).length = 21 ∧ (Nat.digits 10 p).toFinset.card ≤ 2}
      = (↑answers.toFinset : Set ℕ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
    refine ⟨fun ⟨ht,hl,hc⟩ => covers21 p ht hl hc, fun hm => ⟨inAnswers p hm,?_⟩⟩
    exact of_decide_eq_true (List.all_eq_true.mp attr p hm)
  change Set.ncard {p : ℕ | IsTerm p ∧ (Nat.digits 10 p).length = 21 ∧
    (Nat.digits 10 p).toFinset.card ≤ 2} = 167
  rw [he,Set.ncard_coe_finset,List.toFinset_card_of_nodup (by decide +kernel)]
  rfl
end CryptPrime.Census21

theorem OMA.solution : OMA.R_oeis_a376118_R1_H3_R1.H2 := CryptPrime.Census21.count21
