import OMAReductions.R_oeis_a215895_R1_H1_R1

/-!
# Finite exceptional centered seven-term prime progressions
Source: https://oeis.org/A215895
Credit: @mattdax
Agent: OpenAI-Dot; model: gpt-6.2-astra.
Exact reduction by @ksepehr, https://github.com/lefttosolve2/open-math-agents/pull/279772,
building on @thatoneguy006's prime-progressions obstruction in the parent reduction.
Generic periodic bit-mask and Lucas certificate tools adapt the verified A304945.R1.H1
and A216468.R2.H1.R1.H2 proofs by @mattdax. The new symmetric witness and residual
data are generated independently for this distinct statement.
All 1,050,361 values are covered by segmented modular obstructions, the twenty-two
listed exceptions, or explicit witnesses with three primes on either side of the
center. All needed prime values and recursive factors are proved by an ordered
Lucas certificate using fast modular exponentiation and Mathlib's lucas_primality.
All finite certificates are checked by Lean kernel reduction.
-/

namespace A215895Finite

-- Generic periodic mask lemma adapted from @mattdax's verified A304945.R1.H1 and A216468.R2.H1.R1.H2 proofs; this file checks independent symmetric witnesses for a different statement.
namespace APPeriodic

private def spec (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => spec s n ||| 2^(s*n)

private theorem spec_bit (s n i : ℕ) :
    (spec s n).testBit i = true ↔ ∃ j : ℕ, j < n ∧ i = s*j := by
  induction n with
  | zero => simp [spec]
  | succ n ih =>
    rw [spec, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨j,hj,he⟩ | he)
      · exact ⟨j, by omega, he⟩
      · exact ⟨n, by omega, he.symm⟩
    · rintro ⟨j,hj,he⟩
      by_cases hjn : j < n
      · exact Or.inl ⟨j,hjn,he⟩
      · have h : j=n := by omega
        subst j
        exact Or.inr he.symm

private theorem spec_lt (s n : ℕ) (hs : 0 < s) : spec s n < 2^(s*n) := by
  induction n with
  | zero => simp [spec]
  | succ n ih =>
    rw [spec, Nat.or_two_pow_eq_add_of_lt ih, Nat.mul_succ, pow_add]
    have hq : 2 ≤ 2^s := Nat.one_lt_pow hs.ne' (by decide)
    calc
      spec s n + 2^(s*n) < 2^(s*n) + 2^(s*n) := Nat.add_lt_add_right ih _
      _ = 2^(s*n) * 2 := by omega
      _ ≤ 2^(s*n) * 2^s := Nat.mul_le_mul_left _ hq

private theorem spec_geometric (s n : ℕ) (hs : 0 < s) :
    spec s n * (2^s-1) + 1 = 2^(s*n) := by
  induction n with
  | zero => simp [spec]
  | succ n ih =>
    rw [spec, Nat.or_two_pow_eq_add_of_lt (spec_lt s n hs), Nat.mul_succ, pow_add]
    have hq : 1 ≤ 2^s := (Nat.one_lt_pow hs.ne' (by decide : 1 < (2:ℕ))).le
    calc
      (spec s n + 2^(s*n)) * (2^s-1) + 1 =
          (spec s n * (2^s-1) + 1) + 2^(s*n) * (2^s-1) := by ring
      _ = 2^(s*n) + 2^(s*n) * (2^s-1) := by rw [ih]
      _ = 2^(s*n) * (2^s-1+1) := by ring
      _ = 2^(s*n) * 2^s := by rw [Nat.sub_add_cancel hq]

def fullMask (width : ℕ) : ℕ := (1 <<< width)-1

theorem fullMask_eq (width : ℕ) : fullMask width = 2^width-1 := by
  simp [fullMask, Nat.shiftLeft_eq]

def baseMask (s n : ℕ) : ℕ := fullMask (s*n) / fullMask s

private theorem baseMask_eq (s n : ℕ) (hs : 0 < s) : baseMask s n = spec s n := by
  have h := spec_geometric s n hs
  have hq : 0 < 2^s-1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hs.ne' (by decide))
  have h' : 2^(s*n)-1=spec s n*(2^s-1) := by omega
  rw [baseMask, fullMask_eq, fullMask_eq, h', Nat.mul_div_cancel _ hq]

theorem baseMask_bit (s n i : ℕ) (hs : 0 < s) :
    (baseMask s n).testBit i = true ↔ ∃ j : ℕ, j < n ∧ i = s*j := by
  rw [baseMask_eq s n hs, spec_bit]

def shiftedMask (s n r width : ℕ) : ℕ :=
  (baseMask s n <<< r) &&& fullMask width

theorem shiftedMask_bit (s n r width i : ℕ) (hs : 0 < s) :
    (shiftedMask s n r width).testBit i = true ↔ i < width ∧ ∃ j : ℕ, j < n ∧ i = r+s*j := by
  rw [shiftedMask, fullMask_eq, Nat.testBit_land, Bool.and_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, baseMask_bit s n _ hs]
  constructor
  · rintro ⟨⟨hir,⟨j,hj,he⟩⟩,hiw⟩
    exact ⟨hiw, j, hj, by omega⟩
  · rintro ⟨hiw,j,hj,he⟩
    exact ⟨⟨by omega, j, hj, by omega⟩, hiw⟩

theorem shiftedMask_mod (s n r width i : ℕ) (hs : 0 < s) (hr : r < s)
    (hw : width ≤ s*n) : (shiftedMask s n r width).testBit i = true ↔ i < width ∧ i % s = r := by
  rw [shiftedMask_bit s n r width i hs]
  constructor
  · rintro ⟨hi,j,hj,he⟩
    refine ⟨hi, ?_⟩
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  · rintro ⟨hi,he⟩
    have hj : i / s < n := (Nat.div_lt_iff_lt_mul hs).2 (by
      rw [Nat.mul_comm]
      exact lt_of_lt_of_le hi hw)
    refine ⟨hi, i / s, hj, ?_⟩
    simpa [he] using (Nat.mod_add_div i s).symm

def unionMasks : List ℕ → ℕ
  | [] => 0
  | m :: ms => m ||| unionMasks ms

theorem union_bit (ms : List ℕ) (i : ℕ) :
    (unionMasks ms).testBit i = true ↔ ∃ m ∈ ms, m.testBit i = true := by
  induction ms with
  | nil => simp [unionMasks]
  | cons m ms ih =>
    rw [unionMasks, Nat.testBit_lor, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨v,hv,ht⟩)
      · exact ⟨m,List.mem_cons_self, h⟩
      · exact ⟨v,List.mem_cons_of_mem _ hv, ht⟩
    · rintro ⟨v,hv,ht⟩
      rcases List.mem_cons.mp hv with he | hmem
      · subst v; exact Or.inl ht
      · exact Or.inr ⟨v,hmem,ht⟩

end APPeriodic
namespace A215895Certificate
open APPeriodic Finset

def exceptions : Finset ℕ :=
  {457, 8287, 10357, 27457, 42577, 60127, 63727, 190807, 230137, 352267, 367027, 402757, 553417, 553867, 569077, 711187, 824497, 936007, 1496707, 2036257, 3043627, 5201467}
def Bad (m : ℕ) : Prop := ∃ i ∈ Icc 1 6, ¬ (7+30*m*i).Prime
def Back (m : ℕ) : Prop := ∃ s ∈ Icc 1 ((90*m+7)/630), ∀ i ∈ Icc 1 3, (90*m+7 - i*(210*s)).Prime ∧ (90*m+7 + i*(210*s)).Prime
def Done (m : ℕ) : Prop := Bad m ∨ 90*m+7 ∈ exceptions ∨ Back m

def Regel := ℕ × ℕ × ℕ
def Row := ℕ × ℕ × ℕ × ℕ

def start (lo : ℕ) (r : Regel) : ℕ :=
  let a := (r.2.2 + r.1 - lo % r.1) % r.1
  if r.1 < 7+30*(lo+a)*r.2.1 then a else a+r.1

def ruling (lo w : ℕ) (r : Regel) : ℕ :=
  let a := start lo r
  if 1 < r.1 ∧ 1 ≤ r.2.1 ∧ r.2.1 ≤ 6 ∧
      r.1 < 7+30*(lo+a)*r.2.1 ∧ r.1 ∣ 7+30*(lo+a)*r.2.1 then
    shiftedMask r.1 (w/r.1+1) a w
  else 0

theorem ruling_sound (lo w j : ℕ) (r : Regel) (h : (ruling lo w r).testBit j = true) :
    Bad (lo+j) := by
  simp only [ruling] at h
  split at h
  · rename_i good
    rcases good with ⟨hp,hi,hI,hlt,hdiv⟩
    obtain ⟨_,k,_,he⟩ := (shiftedMask_bit _ _ _ _ _ (by omega : 0 < r.1)).mp h
    refine ⟨r.2.1,mem_Icc.mpr ⟨hi,hI⟩,?_⟩
    intro hprime
    have hdiv' : r.1 ∣ 7+30*(lo+j)*r.2.1 := by
      have heq : 7+30*(lo+j)*r.2.1 = (7+30*(lo+start lo r)*r.2.1) + r.1*(30*k*r.2.1) := by rw [he]; ring
      rw [heq]
      exact dvd_add hdiv (dvd_mul_right _ _)
    have hn : r.1 < 7+30*(lo+j)*r.2.1 := by
      have haj : start lo r ≤ j := by rw [he]; omega
      exact lt_of_lt_of_le hlt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left haj _))) _)
    have heq := (hprime.eq_one_or_self_of_dvd _ hdiv').resolve_left (by omega)
    omega
  · simp at h

def primeSteps (m s : ℕ) : Bool :=
  (List.range 3).all (fun i => decide ((90*m+7-(i+1)*(210*s)).Prime ∧ (90*m+7+(i+1)*(210*s)).Prime))

def validRow (lo : ℕ) (r : Row) : Bool :=
  let m := lo+r.1
  let tag := r.2.1
  let i := r.2.2.1
  let d := r.2.2.2
  if tag = 0 then decide (1 ≤ i ∧ i ≤ 6 ∧ 1 < d ∧ d < 7+30*m*i ∧ d ∣ 7+30*m*i)
  else if tag = 2 then decide (90*m+7 ∈ exceptions)
  else decide (1 ≤ i ∧ i ≤ (90*m+7)/630) && primeSteps m i

theorem row_sound (lo : ℕ) (r : Row) (h : validRow lo r = true) : Done (lo+r.1) := by
  simp only [validRow] at h
  split at h
  · have hv := of_decide_eq_true h
    obtain ⟨hi,hI,hd,hlt,hdiv⟩ := hv
    left
    refine ⟨r.2.2.1,mem_Icc.mpr ⟨hi,hI⟩,?_⟩
    intro hp
    have he := (hp.eq_one_or_self_of_dvd _ hdiv).resolve_left (by omega)
    omega
  · split at h
    · exact Or.inr (Or.inl (of_decide_eq_true h))
    · obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
      have hn := of_decide_eq_true ha
      right; right
      refine ⟨r.2.2.1, mem_Icc.mpr hn,?_⟩
      intro i hi
      have hii := mem_Icc.mp hi
      have hj : i-1 ∈ List.range 3 := List.mem_range.mpr (by omega)
      have hh := of_decide_eq_true (List.all_eq_true.mp hb (i-1) hj)
      simpa only [Nat.sub_add_cancel hii.1] using hh

def cover (lo w : ℕ) (rs : List Regel) (xs : List Row) : ℕ :=
  unionMasks (rs.map (ruling lo w)) ||| unionMasks (xs.map fun x => 2^x.1)

theorem block_sound (lo w : ℕ) (rs : List Regel) (xs : List Row)
    (hc : cover lo w rs xs = fullMask w)
    (hr : xs.all (validRow lo) = true) (j : ℕ) (hj : j < w) :
    Done (lo+j) := by
  have hbit : (fullMask w).testBit j = true := by rw [fullMask_eq,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; exact hj
  rw [← hc,cover,Nat.testBit_lor,Bool.or_eq_true] at hbit
  rcases hbit with h | h
  · obtain ⟨m,hm,ht⟩ := (union_bit _ j).mp h
    obtain ⟨r,_,he⟩ := List.mem_map.mp hm
    rw [← he] at ht
    exact Or.inl (ruling_sound lo w j r ht)
  · obtain ⟨m,hm,ht⟩ := (union_bit _ j).mp h
    obtain ⟨r,hrm,he⟩ := List.mem_map.mp hm
    rw [← he,Nat.testBit_two_pow,decide_eq_true_eq] at ht
    rw [← ht]
    exact row_sound lo r (List.all_eq_true.mp hr r hrm)

theorem done_imp (m : ℕ) (h : Done m) (hprime : ∀ i ∈ Icc 1 6, (7+30*m*i).Prime)
    (hex : 90*m+7 ∉ exceptions) : Back m := by
  rcases h with h|h|h
  · obtain ⟨i,hi,hn⟩ := h
    exact False.elim (hn (hprime i hi))
  · exact False.elim (hex h)
  · exact h

end A215895Certificate

namespace GenericLucasCertificate

def mpow (p a e : ℕ) : ℕ :=
  if h : e = 0 then 1 % p
  else
    let z := mpow p a (e/2)
    if e%2 = 0 then (z*z)%p else (z*z*a)%p
termination_by e
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem mpow_cast (p a e : ℕ) : (mpow p a e : ZMod p) = (a : ZMod p)^e := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    rw [mpow]
    split
    · rename_i he
      subst e
      rw [ZMod.natCast_mod]
      simp
    · rename_i he
      have hlt : e/2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide)
      simp only []
      split
      · rename_i h
        rw [ZMod.natCast_mod, Nat.cast_mul, ih _ hlt, ← pow_add]
        congr 1
        omega
      · rename_i h
        rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih _ hlt, ← pow_add, ← pow_succ]
        congr 1
        omega

theorem mpow_lt (p a e : ℕ) (hp : 0 < p) : mpow p a e < p := by
  rw [mpow]
  split
  · exact Nat.mod_lt _ hp
  · simp only []
    split <;> exact Nat.mod_lt _ hp

theorem prime_div_prod_mem (q : ℕ) (hq : q.Prime) (fs : List ℕ)
    (hfs : ∀ r ∈ fs, r.Prime) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => simp at hd; exact False.elim (hq.ne_one hd)
  | cons f fs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h|h
    · have he := ((hfs f List.mem_cons_self).eq_one_or_self_of_dvd q h).resolve_left hq.ne_one
      exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => hfs r (List.mem_cons_of_mem _ hr)) h))

def Certificate := ℕ × ℕ × List ℕ
def checkLCWith (c : Certificate) : Bool :=
  let p := c.1; let a := c.2.1; let fs := c.2.2
  decide (1<p ∧ fs.prod=p-1) &&
  decide (mpow p a (p-1)=1) &&
  fs.all (fun q => decide (mpow p a ((p-1)/q)≠1))

theorem checkLCWith_sound (c : Certificate) (h : checkLCWith c = true)
    (hf : ∀ q ∈ c.2.2, q.Prime) : c.1.Prime := by
  rcases c with ⟨p,a,fs⟩
  simp only [checkLCWith,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hp,hprod⟩,hpow⟩,horder⟩
  apply lucas_primality p (a:ZMod p)
  · rw [← mpow_cast,hpow]
    simp
  · intro q hq hdiv
    have hmem : q ∈ fs := prime_div_prod_mem q hq fs hf (by rwa [hprod])
    have hno : mpow p a ((p-1)/q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp horder q hmem)
    intro hh
    rw [← mpow_cast] at hh
    apply hno
    have hv := congrArg ZMod.val hh
    rw [ZMod.val_natCast_of_lt (mpow_lt _ _ _ (by omega)),ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hp] at hv
    exact hv

structure PrimeTable where
  size : ℕ
  get : ℕ → ℕ

def TableRow := ℕ × ℕ × List ℕ

def checkT (t : PrimeTable) (r : TableRow) : Bool :=
  decide (r.1 < t.size) && r.2.2.all (fun i => decide (i < r.1)) &&
  checkLCWith (t.get r.1,r.2.1,r.2.2.map t.get)

theorem checkT_sound (t : PrimeTable) (r : TableRow) (h : checkT t r = true)
    (hprev : ∀ i, i < r.1 → (t.get i).Prime) : (t.get r.1).Prime := by
  simp only [checkT,Bool.and_eq_true,decide_eq_true_eq] at h
  apply checkLCWith_sound _ h.2
  intro q hq
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hq
  rw [← he]
  exact hprev i (of_decide_eq_true (List.all_eq_true.mp h.1.2 i hi))

theorem table_sound (t : PrimeTable) (h0 : t.get 0 = 2)
    (hc : ∀ i, 0 < i → i < t.size → ∃ r : TableRow, r.1 = i ∧ checkT t r = true) :
    ∀ i, i < t.size → (t.get i).Prime := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases h : i = 0
    · rw [h,h0]; exact Nat.prime_two
    · obtain ⟨r,hr,hc'⟩ := hc i (Nat.pos_of_ne_zero h) hi
      rw [← hr]
      apply checkT_sound t r hc'
      intro j hj
      rw [hr] at hj
      exact ih j hj (lt_trans hj hi)

end GenericLucasCertificate

namespace A215895TableCore
open A215895Certificate APPeriodic GenericLucasCertificate Finset

def witnessIndex (d j : ℕ) : ℕ := (d >>> (11*j)) &&& 2047

def verifyWitness (t : PrimeTable) (m s d : ℕ) : Bool :=
  (List.range 3).all (fun j =>
    let k := witnessIndex d j
    let l := witnessIndex d (j+3)
    decide (k < t.size ∧ t.get k = 90*m+7-(j+1)*(210*s) ∧
      l < t.size ∧ t.get l = 90*m+7+(j+1)*(210*s)))

def validRowT (t : PrimeTable) (lo : ℕ) (r : Row) : Bool :=
  if r.2.1 = 1 then
    decide (1 ≤ r.2.2.1 ∧ r.2.2.1 ≤ (90*(lo+r.1)+7)/630) &&
      verifyWitness t (lo+r.1) r.2.2.1 r.2.2.2
  else validRow lo r

theorem validT_imp (t : PrimeTable) (ht : ∀ i, i < t.size → (t.get i).Prime)
    (lo : ℕ) (r : Row) (h : validRowT t lo r = true) : validRow lo r = true := by
  simp only [validRowT] at h
  split at h
  · rename_i he
    have h0 : r.2.1 ≠ 0 := by omega
    have h2 : r.2.1 ≠ 2 := by omega
    simp only [validRow, if_neg h0, if_neg h2, Bool.and_eq_true]
    obtain ⟨hb,hw⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨hb,?_⟩
    apply List.all_eq_true.mpr
    intro j hj
    have hv := List.all_eq_true.mp hw j hj
    have ha : witnessIndex r.2.2.2 j < t.size ∧
      t.get (witnessIndex r.2.2.2 j) = 90*(lo+r.1)+7-(j+1)*(210*r.2.2.1) ∧
      witnessIndex r.2.2.2 (j+3) < t.size ∧
      t.get (witnessIndex r.2.2.2 (j+3)) = 90*(lo+r.1)+7+(j+1)*(210*r.2.2.1) :=
      of_decide_eq_true hv
    obtain ⟨hl,hle,hr,hre⟩ := ha
    have hp := ht _ hl
    have hq := ht _ hr
    rw [hle] at hp
    rw [hre] at hq
    exact decide_eq_true ⟨hp,hq⟩
  · exact h

theorem block_soundT (t : PrimeTable) (ht : ∀ i, i < t.size → (t.get i).Prime)
    (lo w : ℕ) (rs : List Regel) (xs : List Row)
    (hc : cover lo w rs xs = fullMask w)
    (hr : xs.all (validRowT t lo) = true) (j : ℕ) (hj : j < w) :
    Done (lo+j) := by
  apply block_sound lo w rs xs hc _ j hj
  exact List.all_eq_true.mpr (fun r hm => validT_imp t ht lo r (List.all_eq_true.mp hr r hm))

end A215895TableCore


namespace A215895Primes
open GenericLucasCertificate
def tableMask : Array ℕ := #[0x83000007f0000071000006d000006b00000670000065000006100000590000053000004f000004900000470000043000003d000003b0000035000002f000002b00000290000025000001f000001d000001700000130000011000000d000000b0000007000000500000030000002, 0x13700001330000125000011b00001190000115000010f000010d0000107000010100000fb00000f100000ef00000e900000e500000e300000df00000d300000c700000c500000c100000bf00000b500000b300000ad00000a700000a3000009d00000970000095000008b0000089, 0x1f700001f300001eb00001e700001df00001d300001cf00001cd00001c900001c100001bb00001b700001b100001af00001a500001a300001990000191000018d0000185000017f000017b0000175000016f00001670000161000015d000015b0000151000014b000013d0000139, 0x2e700002e300002dd00002d700002cf00002bd00002ab00002a500002950000293000028d0000287000028300002810000277000026b00002690000265000025f000025900002570000251000024b0000241000023b00002390000233000022d0000223000021d000020b00001fd, 0x40f0000409000040700003fd00003f500003f100003d700003d100003cb00003c700003b900003b300003ad00003a10000397000038f000038b00003730000371000036d000035f000035b000035900003550000335000032b0000329000031d0000313000030500002f900002ef, 0x5ab000059900005950000593000058100005770000551000052f0000529000051b000051700004ff00004e100004d500004cd00004c700004bd00004a900004a300004930000481000047f0000463000045d0000455000044f0000449000044500004430000425000041b0000419, 0x773000076d000076100007570000751000074b0000745000071300006fd00006f100006df00006bb00006b900006ad00006a100006790000665000065b0000653000062f000062b0000623000061f0000617000060d000060700005e700005d100005cf00005c900005bf00005ad, 0x935000092f000092b0000923000091d000090700008f900008f500008e900008e100008ad00008a5000089f000085f000085d000085900008530000851000083f0000833000082700008210000815000080500007ed00007eb00007e100007c900007b5000079d000078d000078b, 0xbf50000be10000bcf0000bcb0000bb90000b9b0000b930000b8d0000b7b0000b650000b230000b110000b030000aed0000a990000a930000a8b0000a670000a490000a1f00009ef00009d9000099b000098900009850000977000096b000095f0000959000094f000094d0000949, 0xe750000e6b0000e5d0000e2f0000e270000e1d0000e170000dff0000dfd0000dd50000dc90000dbd0000d850000d690000d2b0000d210000d1f0000d130000d030000cfb0000cf10000ceb0000cbb0000c9d0000c950000c910000c890000c6d0000c310000c2f0000c250000bfb, 0x12470001237000121f00011e700011ab00011a7000118d0001183000116f00011450001139000112d000110b00010e700010c100010af0001069000103f000103d00010030000ffb0000fd10000fb50000f530000f4f0000f470000f430000f170000f0d0000edb0000ed10000ec3, 0x1a17000195b000194900018e500018d700018c100018b300018ad00018a7000187f000181300017b90001741000172700016f700016c300016b5000166d0001615000160f00015cd00015c5000153d000152b00014e7000148d000143300013f300013c300012fd00012b3000127d, 0x247d000244d000240500023ad000235300023090002285000224b00022030002089000207d0001f4b0001ef70001edd0001ec50001ec10001ead0001db70001d5d0001d350001d090001cf90001cf30001cc90001ca30001bd70001b9d0001b4f0001ae30001ad70001a3f0001a23, 0x3275000325d00031c700030a90002fdb0002f810002e9d0002e850002cdb0002c690002c410002b330002a250002a0100029e900029a700028bb0002821000276b000273700026c9000264b000260500025bd0002593000254b00025310002519000251300024fb00024d9000247f, 0x43a900042530003feb0003f0d0003ee70003ec90003ec30003eb90003e650003d0d0003c6b0003bd70003b710003b4500038c900038c5000389900038650003847000380b00037ab0003661000362300035b70003577000345700033eb00033cb00033c1000336700032c900032b7, 0x5d0b0005cf90005bf3000585d00057a1000571f00056ff0005689000562f00054c50005455000531500052db00052c30005219000517100050e30004ed70004c210004bb50004aed0004973000489b00047c300047bf00047a500047830004739000461300044d7000448f0004409, 0x8b0d000890b000884300086d700082b50008261000819b00080470007ef10007e7d0007baf00079d5000768b00074fb000749b00073e50007357000730300071f500071e100071c9000713300070a50006faf0006f9d00069c1000685d00067910006647000650b00063050005fbd, 0xe287000dd17000dc39000d973000d957000d951000d7a7000d033000cae5000c4f1000c4eb000c1ff000bf7b000bdcd000b9ad000b80f000af43000af09000ad5d000aa35000a4f3000a3db000a295000a0b50009fe50009cc100097b7000958100091130008ed30008eab0008e73, 0x169e1001649b0016105001569100152c90014ced001452b00140330013b290013af300136db001331f0012ed7001222700121cd0011da700117670010dc50010d2d0010cd30010c6700105bb001023d000febd000fcfb000fa6d000ee63000ed8b000e68f000e4d3000e3fb000e3c5, 0x20c930020b97002054500202070020027001ffab001f9f7001eebd001eb75001ead3001e8bf001e72d001e0a9001e029001db79001d9cb001d3db001c4a7001b6cb001ae31001a5610019c9300198bf001964900190f700189d7001876100182a50017ef900179e100170e10016d17, 0x2e8c1002e7c9002e4b3002e32d002dd27002d4f9002c981002c891002c611002c2df002b8d9002b17b002a7ff00294c70028a570028a0300286670027f590027ac3002663f0025e430025ca30025667002465f00244bb002429b0023bcd0023911002358b0022b8f00222730021f73, 0x584bf005682100567730053ae500534830052799004df0500477a90045b77004504300430b100413090040999004068d003f23f003dd7b003af37003aae1003a60f003a2b5003a25b00376c300367eb003655d003654500348170033cc100338b90032999003248500315cb0030bd5, 0xa1fa700a1011009e033009b48b00978ad009757900965cb00960530093f19009114100900fd008f8ab008f071008c4850089ec9008998f0082acb007fead0076b9500760730072769007190b006b9e900699cb00696fb00688010066e6b006624d00637690062e5100600eb005c7c1, 0x12a2830127615012588d0122809011fde50119e49011640501163e1011613b0108c3d00faa2100f7a6300f41e300f400700eeda700ea14300e6e8700e298d00dee0f00dd44900d116100cd93900c3a3900b953100b82a100b6a8900b1ac300ad8cf00a8f7900a5d5100a39b100a24d9, 0x1acaad019f7f5019bf4d019877901961f50191f290191e5d01879b10183f3d01835b9018121f017e1dd01735df017097d016afbd0169cdf015e5ed015ab1901591c3014ba29014b105014792501462c90145f9f0141c49013b08b01384c901369030130841012cbd7012c397012acb1, 0x29d08502980f30294ab102854990279dcf0276223026774b0260d470252c2f024d9270247f3702405830233c93022df59022c7c3022a39f02122750209d2f02029e101fde6301f438f01f12a301ef11501e44d101e234d01d818d01d74fd01d419f01c2bcb01bb74301b729d01b27fd, 0x3b824903ac59d03a08f10399bb90388f9903859030382f81037d2ed037ac950375f530372c670371641036c9f703667870362d67035f851035a2a703577090354037034ddc70344c23032fbd50321a330306805030420d02e75ff02e3c1502d39bf02d2ba902bed1502bba2102aec77, 0x4e9cdf04d2d0504cd82d04ccbc104c15e104bdfdb04bde2304bbbc304b674504adc67048bcc5048552d045cdf304570c9045638b0454c39044405504333bd042bec9042709904238f504192ab0412af503fbfe903fbfcb03f168d03db48d03cf92503cc0cd03ca32d03c739903b8349, 0x5cb68b05c8cd305be2b305bc87305ba11305b87e705b802b05b257705a9a2105a3d3305a004305985730590afd058e1730588565056384b055c4fb054f94f054a4ef0544e91053b3e1053945b05314bd0528e3505272150521545051754f050f06b050647f04feadb04f0cab04ebac1, 0x757459074ff050732bd107303f907216e1070c70b0709e43070600306fced706f29f506ecc6b06cbf7106b2ff306b155906b05ff069dd3906993cd068b30d0680305065baef0656dbb06563a7062c2bd060fcf5060dc15060c80b06085f305ffbc905ede5105e241b05dd5b505db485, 0xa83f3d0a042ab09f6aed09f1f7509a08eb0992cd70970d4d09705b5095ab15095066509496d5090852d0904e9108dc8bf08989b70881e6f087dd83086c9e3084ebe10840a0f0837199082e17507feee307f8be107e8a6707d829707bca9307ad7ff0790e470790abf078b63b07725b9, 0xcfd5bb0ce65690cd98cd0ccbe990cbe4650cbcf110cbc8db0cbc1cd0ca2ffd0ca0b0d0c9c94f0c996d30c955c90c91adb0c87b950c80ffb0c583fd0c536830c442ff0c3af1b0bfa23b0bbf98d0bbcb7f0bb955b0bacd510b6b76b0b362e10b323d50b2f0df0b2bc970b21cbf0aa7c2b, 0x103994b0fedf8b0fd73590fc39c10f8bf990f76cb10f736ab0f5adbd0f568990f29be10f112f30ef8a050ee7d130ed7aad0e74d590e7010f0e61b230e2e90d0e2b84d0dfcac50debb990de23410d960090d95e7d0d4f9290d3e29b0d1f9e90d199ef0d13c170d08f970d08ec50d0641d, 0x15f587b15af88515ab64f15a5ca915865391573c81156142315102df14e0b7f14980a51497b411495f5d143edc5140ca3713cd75b1389a8d137c635134f79d134958713050a312adb6912a57ed122669b121304b12100f312073f911e120311cb381110220110c32a910af8d51078e7f, 0x192624d18fc3fd18ea39718c646f1851511182fcef18274e118234a917ec52b17ec21f17e2ad517bf38717b07a117a88f317a874f1791e5f1782013176ff171764937174dea3173740f17211af171d0ff16fb8dd16dd6df16b28091699c0f163faa7162854b161a9911619c8f1604e39, 0x1e619151e5f3951e56eb11e2b4411e121991db65b51da85e11d88d091d428271d0e0631ce8c051ccbbf51c92b2f1c8e6471c791f71c529ad1c2414d1bfe6231be12351bd3b0d1b5f6951b46c7b1b1b2bf1b0464b1afcd791a15d2519ff2af19fd7f719eaaad19e555d195c109192851b, 0x22398852219e9f2216fdd21eb4f521cd27f21c151f2160cb5215644f213533520f3bab20c44e120762f5205368d200fd251ffb6e51fcb94f1fc3d531f8b9351f875791f80a031f801391f36c2d1efedcd1eba9f71e942d91e8f6e91e88c091e807251e782411e766211e721751e67879, 0x250a479250906f250622524f4c8724d96f3248d889244d3fb2435c29243357d23d4e1f23d2011237c49f23469c1232c7652323b1f22f8c8522f4f7722e694f22dd9fd22db0f922d87f522d35ed22d0ce922ce3e52287e312275033227281f2270173226b2b32261533225c67322577b3, 0x29a9a3929a3067298ca8329877e529744bf294812b28cf1b328bbfb928ae4b328a5d592896525284901d280525f27fa8af27d4a5b27b2f8727a42572769ab72749f0f274324f273bb9927391a527140352712a4b26e224726bdd252660f71264dce1262619b25b8be125b63912547e9b, 0x2c24cd72c238372c130e52c0a69d2c0480b2bfb6bb2be3c912bdfaf12bdfa1f2bcf5612bc4ac12b79deb2b781712b689b52b463472b31ff52b1f8c32b186bd2ae16a92aceeff2ac89472ac83c52aafba92a797892a42c252a41b092a2a9e52a27dd52a2401329f90c529eb3df29d7add, 0x2f12cb92f10f8b2efa5332ee7d112ee28b12ec04b92eb11172e740732e5bc8f2dd5d6f2d8646d2d7c9bd2d7a61d2d6e7cd2d655ab2d56b2d2d4acdd2d47a792d445632d406cf2d3fa632d3ee8d2d1399f2d057372cc922d2cae2572ca276d2c9574d2c7198d2c59f632c454552c42539, 0x37dd3fd37d7c9137b88ff378e2d53764e3f373b0df371137f36a1bc9368afaf3649a053573a6335562973501dff342c0f1342ab61341076133f5bc3338143f33754a532f211d32ef32d32d11e332954ef327c39132250af31ea0bd31d3ad931b3af931762d531447b730b54952fd4747, 0x3fe42ef3fca2913fa0f9f3f600fd3f541db3f2f9173e8f2553e1f2c53e1ba2b3e1b44f3dd47cf3db41f53daf3353cf313f3ccf4153c5f4853c480553c214a53bef4f53bd653b3a86f373a534ed3a170793918c3138ee76f38d634f38c5e1938c55a938a4fcf382027f380c3bf37e265f, 0x45a28cb4588e8545699e5451041744d0f3d44abdeb44477bf440d8cb4405d29437eb6743610ad434c4cd431a53b42b5f0f42a916542a2e41421584d41f121d41efb4341e35cd41d804741b2f13418b3af41669bf410ff2f40f533740aae774089c8b4068a9f40266c7401262740054db, 0x4c79bf94c68acf4c1f6b34bff45d4be95f94be71e14bc424f4bab7db4b6a1234b6279d4b58bdf4b547c94b05fe34afe76b4a6b7774a607eb4a2f3994a117ef4a0dbef49ec2a149baff3499c981496cdcb49556534949b0f4909f6948ec97d48bdb7d48ab9554640dcd45f23cb45b9c47, 0x508cec1501cd5150117ad500c9bf4ff549f4f9f6034f6e7334f65ead4f63c754f5f0c14f116cd4f05b2f4ef3b414ee79c74ee1b534ec137b4ebdb774eb613d4eabb894e99b9b4e0ffc74dd9eef4dcfca14d87cad4d668ff4d60c2f4d5aacd4d531834d515814cde5c74ccc4174cacf95, 0x5a9d96f5a304a559f24c558f9447585dbaf5820c735758309573dccf56e536d562dbc3561ddef560e1dd5607b8f5559e77553fad1546deeb53bd0b9539a235535b9e552ba04552901d75286ee3525eb4b521edc55212a895195809519533b51836ef50bb16350a412f50a26b3509a49f, 0x60278d15f93d435d7b5dd5d0cecb5cdd72f5c468c55bd5d415bbd84f]
def table : PrimeTable := ⟨1512, fun i => ((tableMask[i/32]?.getD 0) >>> (28*(i%32))) &&& (2^28-1)⟩
def pChunk0 : List TableRow := [(1,2,[0]), (2,2,[0,0]), (3,3,[0,1]), (4,2,[0,2]), (5,2,[0,0,1]), (6,3,[0,0,0,0]), (7,2,[0,1,1]), (8,5,[0,4]), (9,2,[0,0,3]), (10,3,[0,1,2]), (11,2,[0,0,1,1]), (12,6,[0,0,0,2]), (13,3,[0,1,3]), (14,5,[0,8]), (15,2,[0,0,5]), (16,2,[0,9]), (17,2,[0,0,1,2]), (18,2,[0,1,4]), (19,7,[0,2,3]), (20,5,[0,0,0,1,1]), (21,3,[0,1,5]), (22,2,[0,12]), (23,3,[0,0,0,4]), (24,5,[0,0,0,0,0,1]), (25,2,[0,0,2,2]), (26,5,[0,1,6]), (27,2,[0,15]), (28,6,[0,0,1,1,1]), (29,3,[0,0,0,0,3]), (30,3,[0,1,1,3]), (31,2,[0,2,5]), (32,3,[0,0,0,6])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk0_ok : pChunk0.all (checkT table) = true := by decide +kernel
def pChunk1 : List TableRow := [(33,2,[0,1,8]), (34,2,[0,0,11]), (35,6,[0,1,2,2]), (36,5,[0,0,1,5]), (37,2,[0,1,1,1,1]), (38,5,[0,22]), (39,2,[0,0,13]), (40,2,[0,23]), (41,2,[0,0,1,1,2]), (42,19,[0,2,7]), (43,5,[0,0,0,0,0,0,1]), (44,2,[0,0,3,3]), (45,3,[0,1,1,4]), (46,2,[0,1,2,3]), (47,3,[0,1,11]), (48,2,[0,29]), (49,6,[0,0,1,7]), (50,3,[0,0,0,9]), (51,7,[0,3,6]), (52,7,[0,0,0,0,1,2]), (53,6,[0,2,2,2]), (54,3,[0,0,0,0,0,0,0,0]), (55,5,[0,31]), (56,2,[0,0,18]), (57,6,[0,1,1,1,2]), (58,5,[0,0,1,8]), (59,3,[0,0,0,2,3]), (60,3,[0,1,14]), (61,2,[0,0,20]), (62,5,[0,1,1,6]), (63,17,[0,2,10]), (64,10,[0,0,0,1,5])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk1_ok : pChunk1.all (checkT table) = true := by decide +kernel
def pChunk2 : List TableRow := [(65,2,[0,0,21]), (66,3,[0,1,2,4]), (67,10,[0,0,0,0,1,3]), (68,2,[0,39]), (69,2,[0,0,1,9]), (70,3,[0,0,0,0,0,4]), (71,7,[0,40]), (72,6,[0,1,17]), (73,2,[0,0,1,10]), (74,2,[0,1,1,1,3]), (75,5,[0,42]), (76,2,[0,0,24]), (77,5,[0,0,1,1,4]), (78,3,[0,0,0,0,2,2]), (79,21,[0,0,0,1,6]), (80,2,[0,4,7]), (81,2,[0,0,1,2,3]), (82,7,[0,2,13]), (83,5,[0,0,0,0,1,1,1]), (84,15,[0,1,20]), (85,2,[0,5,6]), (86,3,[0,0,0,0,0,0,3]), (87,13,[0,0,0,1,7]), (88,2,[0,0,2,8]), (89,3,[0,1,3,4]), (90,2,[0,50]), (91,13,[0,51]), (92,3,[0,1,1,1,1,1]), (93,2,[0,2,3,3]), (94,7,[0,1,22]), (95,5,[0,53]), (96,2,[0,0,30])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk2_ok : pChunk2.all (checkT table) = true := by decide +kernel
def pChunk3 : List TableRow := [(97,2,[0,1,1,9]), (98,2,[0,0,1,1,1,2]), (99,2,[0,1,3,5]), (100,2,[0,0,33]), (101,2,[0,59]), (102,3,[0,0,0,19]), (103,3,[0,1,2,7]), (104,5,[0,0,0,0,0,0,1,1]), (105,2,[0,61]), (106,3,[0,0,0,0,11]), (107,7,[0,5,8]), (108,7,[0,0,0,1,2,2]), (109,3,[0,1,25]), (110,2,[0,0,1,1,6]), (111,3,[0,0,0,3,4]), (112,2,[0,1,26]), (113,3,[0,1,1,2,3]), (114,3,[0,0,0,0,0,0,0,2]), (115,11,[0,1,27]), (116,5,[0,6,7]), (117,2,[0,0,37]), (118,2,[0,3,14]), (119,2,[0,0,1,2,4]), (120,2,[0,0,5,5]), (121,5,[0,4,10]), (122,2,[0,0,2,2,3]), (123,11,[0,71]), (124,5,[0,1,4,4]), (125,6,[0,0,1,17]), (126,3,[0,1,1,12]), (127,5,[0,3,15]), (128,3,[0,1,2,2,2])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk3_ok : pChunk3.all (checkT table) = true := by decide +kernel
def pChunk4 : List TableRow := [(129,6,[0,0,0,2,7]), (130,2,[0,0,43]), (131,2,[0,1,31]), (132,2,[0,0,45]), (133,3,[0,0,0,25]), (134,3,[0,1,1,1,1,2]), (135,2,[0,0,2,12]), (136,2,[0,0,1,19]), (137,3,[0,0,0,27]), (138,2,[0,1,4,5]), (139,5,[0,82]), (140,2,[0,0,1,20]), (141,3,[0,0,0,0,2,4]), (142,2,[0,1,1,3,3]), (143,2,[0,1,35]), (144,17,[0,2,3,5]), (145,7,[0,1,1,1,6]), (146,3,[0,0,0,0,0,9]), (147,2,[0,0,2,14]), (148,2,[0,4,13]), (149,3,[0,0,0,3,6]), (150,5,[0,1,3,8]), (151,6,[0,2,24]), (152,3,[0,0,0,0,17]), (153,5,[0,93]), (154,11,[0,0,0,0,1,1,3]), (155,3,[0,0,4,8]), (156,10,[0,0,1,2,6]), (157,14,[0,2,26]), (158,5,[0,0,0,1,13]), (159,3,[0,1,39]), (160,3,[0,0,0,31])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk4_ok : pChunk4.all (checkT table) = true := by decide +kernel
def pChunk5 : List TableRow := [(161,7,[0,1,2,2,3]), (162,2,[0,0,2,15]), (163,2,[0,2,28]), (164,5,[0,0,1,3,5]), (165,3,[0,0,0,32]), (166,5,[0,7,9]), (167,2,[0,0,58]), (168,2,[0,0,1,1,10]), (169,2,[0,1,4,6]), (170,17,[0,2,2,8]), (171,5,[0,0,0,0,0,0,0,1,1]), (172,2,[0,1,1,2,5]), (173,2,[0,106]), (174,3,[0,0,0,34]), (175,2,[0,0,1,25]), (176,5,[0,5,14]), (177,2,[0,0,62]), (178,2,[0,0,1,26]), (179,7,[0,0,0,0,0,1,5]), (180,3,[0,1,1,19]), (181,6,[0,1,3,10]), (182,2,[0,117]), (183,13,[0,0,0,1,2,4]), (184,3,[0,1,5,6]), (185,3,[0,0,0,0,2,6]), (186,13,[0,1,50]), (187,3,[0,0,0,0,0,0,0,4]), (188,2,[0,8,10]), (189,6,[0,0,1,3,6]), (190,3,[0,0,0,40]), (191,2,[0,2,2,9]), (192,2,[0,0,1,4,4])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk5_ok : pChunk5.all (checkT table) = true := by decide +kernel
def pChunk6 : List TableRow := [(193,6,[0,1,2,3,3]), (194,3,[0,0,0,2,11]), (195,5,[0,127]), (196,14,[0,0,0,0,1,10]), (197,11,[0,2,35]), (198,5,[0,1,54]), (199,2,[0,0,1,1,13]), (200,19,[0,7,12]), (201,3,[0,1,1,1,9]), (202,2,[0,2,36]), (203,3,[0,1,55]), (204,5,[0,3,29]), (205,2,[0,133]), (206,3,[0,1,57]), (207,2,[0,0,79]), (208,11,[0,0,0,1,1,8]), (209,3,[0,0,0,0,0,15]), (210,3,[0,0,3,17]), (211,3,[0,0,0,2,13]), (212,3,[0,1,3,12]), (213,6,[0,1,61]), (214,5,[0,0,0,0,1,11]), (215,6,[0,0,1,34]), (216,6,[0,2,41]), (217,2,[0,0,1,2,10]), (218,2,[0,1,63]), (219,10,[0,0,0,0,1,1,5]), (220,6,[0,1,64]), (221,3,[0,0,0,0,0,16]), (222,2,[0,0,2,2,7]), (223,2,[0,149]), (224,2,[0,2,43])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk6_ok : pChunk6.all (checkT table) = true := by decide +kernel
def pChunk7 : List TableRow := [(225,5,[0,0,1,3,8]), (226,2,[0,0,92]), (227,2,[0,0,6,9]), (228,5,[0,0,0,1,22]), (229,5,[0,0,0,0,0,1,1,3]), (230,2,[0,155]), (231,2,[0,0,1,5,5]), (232,2,[0,0,1,1,1,7]), (233,2,[0,0,4,14]), (234,3,[0,0,0,0,0,2,5]), (235,5,[0,3,34]), (236,2,[0,160]), (237,7,[0,2,46]), (238,3,[0,0,0,0,3,7]), (239,2,[0,1,2,19]), (240,10,[0,0,0,1,23]), (241,2,[0,0,2,27]), (242,3,[0,1,1,3,6]), (243,5,[0,166]), (244,2,[0,0,3,21]), (245,2,[0,0,1,2,11]), (246,3,[0,0,0,0,0,19]), (247,7,[0,0,0,1,2,7]), (248,2,[0,0,1,42]), (249,5,[0,0,0,3,12]), (250,3,[0,1,2,3,4]), (251,2,[0,0,4,15]), (252,2,[0,3,38]), (253,3,[0,1,6,8]), (254,13,[0,2,2,14]), (255,2,[0,0,7,10]), (256,5,[0,0,0,1,1,1,4])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk7_ok : pChunk7.all (checkT table) = true := by decide +kernel
def pChunk8 : List TableRow := [(257,3,[0,0,2,3,6]), (258,5,[0,1,77]), (259,3,[0,0,0,5,8]), (260,11,[0,4,28]), (261,6,[0,2,52]), (262,5,[0,3,39]), (263,2,[0,0,1,3,9]), (264,6,[0,0,0,2,17]), (265,2,[0,177]), (266,17,[0,0,0,1,1,2,3]), (267,5,[0,10,12]), (268,7,[0,2,3,11]), (269,3,[0,0,0,3,14]), (270,5,[0,4,4,4]), (271,2,[0,7,19]), (272,2,[0,1,4,12]), (273,5,[0,0,0,1,29]), (274,2,[0,0,1,50]), (275,2,[0,187]), (276,5,[0,0,0,0,1,16]), (277,2,[0,1,2,2,7]), (278,5,[0,0,1,1,1,1,1,1]), (279,2,[0,5,29]), (280,2,[0,0,126]), (281,2,[0,194]), (282,10,[0,1,1,1,2,4]), (283,14,[0,0,0,1,2,2,2]), (284,2,[0,1,95]), (285,5,[0,197]), (286,3,[0,0,0,0,0,2,7]), (287,6,[0,0,1,1,2,6]), (288,2,[0,1,3,20])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk8_ok : pChunk8.all (checkT table) = true := by decide +kernel
def pChunk9 : List TableRow := [(289,6,[0,0,1,3,11]), (290,7,[0,200]), (291,7,[0,0,0,0,1,2,5]), (292,7,[0,0,1,2,15]), (293,3,[0,0,0,78]), (294,5,[0,0,0,0,1,18]), (295,10,[0,0,2,3,8]), (296,6,[0,0,1,56]), (297,3,[0,1,1,41]), (298,2,[0,1,7,9]), (299,10,[0,0,0,0,1,1,8]), (300,2,[0,4,35]), (301,3,[0,1,1,2,11]), (302,2,[0,3,51]), (303,11,[0,8,20]), (304,22,[0,0,0,0,0,1,2,3]), (305,2,[0,2,67]), (306,5,[0,0,0,1,4,5]), (307,2,[0,0,2,39]), (308,2,[0,0,1,61]), (309,17,[0,0,0,1,1,3,3]), (310,7,[0,0,1,2,16]), (311,2,[0,0,2,40]), (312,3,[0,1,1,45]), (313,5,[0,1,108]), (314,2,[0,0,1,3,13]), (315,5,[0,216]), (316,15,[0,1,2,4,4]), (317,2,[0,0,145]), (318,2,[0,1,1,2,12]), (319,2,[0,0,2,2,11]), (320,2,[0,221])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk9_ok : pChunk9.all (checkT table) = true := by decide +kernel
def pChunk10 : List TableRow := [(321,5,[0,0,0,0,1,21]), (322,2,[0,222]), (323,2,[0,0,1,1,27]), (324,5,[0,224]), (325,2,[0,1,1,3,10]), (326,13,[0,2,6,8]), (327,3,[0,1,117]), (328,2,[0,11,15]), (329,2,[0,0,1,2,18]), (330,3,[0,0,0,0,4,8]), (331,2,[0,2,79]), (332,2,[0,1,121]), (333,2,[0,0,159]), (334,3,[0,1,1,1,3,4]), (335,11,[0,0,0,1,2,2,3]), (336,7,[0,2,3,17]), (337,3,[0,0,0,0,0,0,18]), (338,3,[0,1,3,26]), (339,2,[0,1,124]), (340,2,[0,0,3,36]), (341,3,[0,0,0,7,9]), (342,3,[0,0,2,5,6]), (343,5,[0,8,24]), (344,2,[0,1,1,1,22]), (345,2,[0,0,169]), (346,3,[0,1,1,53]), (347,5,[0,3,6,7]), (348,5,[0,9,21]), (349,3,[0,1,130]), (350,3,[0,1,1,3,11]), (351,11,[0,252]), (352,5,[0,0,3,5,5])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk10_ok : pChunk10.all (checkT table) = true := by decide +kernel
def pChunk11 : List TableRow := [(353,2,[0,259]), (354,11,[0,0,1,1,1,1,1,2]), (355,2,[0,1,1,59]), (356,2,[0,1,8,11]), (357,2,[0,2,4,14]), (358,2,[0,0,2,55]), (359,11,[0,2,2,27]), (360,3,[0,1,1,3,13]), (361,5,[0,0,1,1,35]), (362,2,[0,0,3,45]), (363,6,[0,0,1,1,2,10]), (364,3,[0,1,147]), (365,5,[0,0,1,1,36]), (366,2,[0,0,2,3,12]), (367,2,[0,0,192]), (368,2,[0,1,151]), (369,11,[0,279]), (370,5,[0,281]), (371,7,[0,0,0,0,0,0,1,10]), (372,10,[0,0,0,1,4,8]), (373,3,[0,1,5,21]), (374,11,[0,1,2,4,7]), (375,7,[0,2,113]), (376,2,[0,0,203]), (377,2,[0,9,28]), (378,10,[0,0,0,0,0,0,1,1,4]), (379,13,[0,4,6,6]), (380,2,[0,0,1,1,1,16]), (381,3,[0,0,0,133]), (382,2,[0,2,4,16]), (383,7,[0,1,1,3,15]), (384,2,[0,1,2,47])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk11_ok : pChunk11.all (checkT table) = true := by decide +kernel
def pChunk12 : List TableRow := [(385,11,[0,303]), (386,3,[0,1,2,49]), (387,2,[0,1,10,11]), (388,6,[0,1,2,50]), (389,2,[0,0,1,7,10]), (390,5,[0,3,96]), (391,2,[0,2,125]), (392,7,[0,0,0,1,62]), (393,2,[0,1,2,5,7]), (394,5,[0,0,0,1,1,26]), (395,3,[0,0,0,146]), (396,2,[0,0,1,3,23]), (397,2,[0,0,220]), (398,5,[0,322]), (399,2,[0,0,5,35]), (400,5,[0,0,0,0,0,0,1,12]), (401,2,[0,0,4,40]), (402,2,[0,0,2,2,21]), (403,3,[0,1,183]), (404,14,[0,1,1,2,23]), (405,6,[0,0,1,1,1,3,4]), (406,7,[0,0,0,1,68]), (407,5,[0,1,191]), (408,11,[0,1,3,4,7]), (409,2,[0,0,14,14]), (410,3,[0,0,0,7,16]), (411,3,[0,1,4,32]), (412,6,[0,0,1,129]), (413,2,[0,0,2,88]), (414,2,[0,0,8,25]), (415,2,[0,0,2,90]), (416,5,[0,1,1,1,39])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk12_ok : pChunk12.all (checkT table) = true := by decide +kernel
def pChunk13 : List TableRow := [(417,5,[0,0,0,1,1,31]), (418,2,[0,352]), (419,2,[0,2,5,20]), (420,3,[0,0,0,173]), (421,3,[0,0,0,0,2,3,6]), (422,2,[0,1,11,13]), (423,2,[0,1,3,49]), (424,2,[0,0,1,2,3,8]), (425,2,[0,0,1,134]), (426,2,[0,5,5,9]), (427,3,[0,0,0,6,20]), (428,3,[0,1,3,51]), (429,2,[0,2,154]), (430,10,[0,0,0,0,0,1,27]), (431,2,[0,5,78]), (432,3,[0,1,214]), (433,7,[0,0,0,1,1,34]), (434,11,[0,0,0,0,0,0,0,0,0,1,3]), (435,2,[0,0,1,9,10]), (436,10,[0,1,7,24]), (437,7,[0,0,0,0,0,0,1,16]), (438,3,[0,0,0,3,3,9]), (439,2,[0,366]), (440,2,[0,0,5,49]), (441,2,[0,0,7,36]), (442,3,[0,0,0,0,0,0,0,2,7]), (443,2,[0,2,2,2,3,3]), (444,10,[0,0,0,1,1,39]), (445,5,[0,8,58]), (446,3,[0,0,4,61]), (447,2,[0,0,296]), (448,5,[0,382])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk13_ok : pChunk13.all (checkT table) = true := by decide +kernel
def pChunk14 : List TableRow := [(449,3,[0,0,0,2,2,2,5]), (450,3,[0,1,1,6,13]), (451,7,[0,0,0,0,0,0,1,1,8]), (452,6,[0,3,148]), (453,2,[0,1,2,85]), (454,3,[0,1,3,4,9]), (455,3,[0,1,247]), (456,11,[0,2,2,2,2,4]), (457,2,[0,5,5,12]), (458,7,[0,0,0,0,0,1,2,9]), (459,3,[0,1,2,2,2,7]), (460,3,[0,1,1,132]), (461,19,[0,1,3,3,3,3]), (462,5,[0,0,1,1,78]), (463,3,[0,0,0,216]), (464,2,[0,0,1,3,39]), (465,3,[0,0,0,8,21]), (466,2,[0,0,321]), (467,10,[0,0,0,0,1,65]), (468,3,[0,1,1,8,11]), (469,5,[0,4,7,11]), (470,2,[0,0,325]), (471,7,[0,0,1,4,4,4]), (472,7,[0,0,0,1,1,47]), (473,2,[0,9,58]), (474,3,[0,0,0,3,3,12]), (475,5,[0,22,24]), (476,6,[0,0,1,2,56]), (477,2,[0,1,1,1,1,25]), (478,2,[0,5,117]), (479,3,[0,0,0,2,83]), (480,3,[0,0,0,3,63])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk14_ok : pChunk14.all (checkT table) = true := by decide +kernel
def pChunk15 : List TableRow := [(481,3,[0,1,1,1,2,2,5]), (482,3,[0,1,1,4,23]), (483,2,[0,410]), (484,3,[0,0,0,13,15]), (485,11,[0,1,1,1,1,29]), (486,3,[0,0,2,3,31]), (487,3,[0,1,287]), (488,11,[0,2,4,38]), (489,2,[0,414]), (490,5,[0,3,6,21]), (491,2,[0,0,2,3,32]), (492,7,[0,0,1,2,6,7]), (493,19,[0,0,0,0,0,1,3,9]), (494,5,[0,429]), (495,5,[0,1,3,6,9]), (496,3,[0,0,0,0,181]), (497,3,[0,0,0,11,19]), (498,2,[0,1,1,4,27]), (499,2,[0,1,2,3,25]), (500,2,[0,0,5,79]), (501,2,[0,0,1,3,54]), (502,2,[0,0,2,2,3,10]), (503,5,[0,1,317]), (504,5,[0,0,0,1,5,19]), (505,7,[0,2,6,31]), (506,6,[0,1,1,1,3,16]), (507,3,[0,0,0,0,0,122]), (508,2,[0,0,1,2,5,9]), (509,2,[0,1,328]), (510,3,[0,0,0,2,2,3,6]), (511,2,[0,440]), (512,2,[0,0,4,100])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk15_ok : pChunk15.all (checkT table) = true := by decide +kernel
def pChunk16 : List TableRow := [(513,2,[0,0,378]), (514,2,[0,1,1,1,91]), (515,5,[0,5,7,15]), (516,3,[0,0,0,0,208]), (517,2,[0,0,383]), (518,5,[0,0,0,0,0,0,1,1,14]), (519,2,[0,0,1,257]), (520,3,[0,1,2,149]), (521,2,[0,0,1,1,1,1,23]), (522,2,[0,463]), (523,3,[0,0,0,4,66]), (524,3,[0,0,0,0,0,144]), (525,2,[0,0,1,4,5,6]), (526,2,[0,1,3,122]), (527,3,[0,1,3,7,11]), (528,2,[0,0,394]), (529,2,[0,1,2,2,45]), (530,3,[0,1,3,8,10]), (531,2,[0,466]), (532,13,[0,0,1,8,29]), (533,3,[0,1,1,213]), (534,2,[0,0,2,205]), (535,7,[0,0,0,0,1,120]), (536,6,[0,1,5,81]), (537,2,[0,15,64]), (538,5,[0,0,0,0,0,3,34]), (539,3,[0,0,2,3,51]), (540,3,[0,1,4,97]), (541,2,[0,27,37]), (542,2,[0,1,1,226]), (543,2,[0,0,4,133]), (544,2,[0,484])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk16_ok : pChunk16.all (checkT table) = true := by decide +kernel
def pChunk17 : List TableRow := [(545,2,[0,1,1,231]), (546,2,[0,25,41]), (547,2,[0,10,107]), (548,3,[0,0,0,0,0,0,0,5,8]), (549,6,[0,1,381]), (550,7,[0,0,0,0,0,0,1,4,7]), (551,2,[0,0,1,1,1,74]), (552,2,[0,0,2,4,4,6]), (553,3,[0,0,2,234]), (554,5,[0,1,388]), (555,2,[0,13,93]), (556,2,[0,0,1,316]), (557,2,[0,0,2,3,65]), (558,11,[0,0,0,1,218]), (559,2,[0,507]), (560,3,[0,1,399]), (561,2,[0,0,1,6,50]), (562,10,[0,0,1,330]), (563,2,[0,512]), (564,3,[0,1,1,10,23]), (565,2,[0,2,19,19]), (566,3,[0,0,0,0,8,32]), (567,3,[0,0,2,3,3,15]), (568,2,[0,1,1,1,1,3,14]), (569,5,[0,1,1,288]), (570,5,[0,0,0,0,1,7,17]), (571,3,[0,1,1,4,59]), (572,2,[0,5,241]), (573,5,[0,0,0,1,1,1,1,1,9]), (574,3,[0,1,417]), (575,6,[0,1,2,225]), (576,6,[0,0,1,13,29])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk17_ok : pChunk17.all (checkT table) = true := by decide +kernel
def pChunk18 : List TableRow := [(577,2,[0,1,19,32]), (578,2,[0,1,5,128]), (579,5,[0,1,1,1,164]), (580,2,[0,1,2,230]), (581,2,[0,1,3,192]), (582,2,[0,0,4,10,14]), (583,2,[0,534]), (584,2,[0,0,3,6,32]), (585,2,[0,0,1,3,131]), (586,2,[0,1,5,138]), (587,11,[0,2,386]), (588,2,[0,7,216]), (589,2,[0,0,3,8,27]), (590,2,[0,0,1,2,170]), (591,3,[0,1,3,5,31]), (592,5,[0,546]), (593,2,[0,0,6,163]), (594,7,[0,547]), (595,5,[0,1,1,16,20]), (596,5,[0,7,233]), (597,10,[0,1,1,342]), (598,2,[0,3,5,85]), (599,3,[0,0,0,2,229]), (600,2,[0,2,3,172]), (601,2,[0,553]), (602,3,[0,0,4,5,34]), (603,3,[0,0,0,11,61]), (604,17,[0,0,0,0,1,1,1,3,9]), (605,5,[0,0,1,6,85]), (606,2,[0,1,2,6,40]), (607,11,[0,0,0,0,0,1,2,43]), (608,3,[0,1,11,81])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk18_ok : pChunk18.all (checkT table) = true := by decide +kernel
def pChunk19 : List TableRow := [(609,5,[0,0,0,0,0,5,48]), (610,3,[0,0,0,0,0,285]), (611,13,[0,0,0,1,2,7,13]), (612,3,[0,0,2,3,3,25]), (613,3,[0,0,0,0,0,10,25]), (614,5,[0,565]), (615,5,[0,6,284]), (616,3,[0,0,0,449]), (617,13,[0,29,89]), (618,3,[0,1,9,109]), (619,3,[0,0,0,0,0,305]), (620,3,[0,0,0,0,387]), (621,2,[0,2,14,51]), (622,7,[0,1,3,10,23]), (623,6,[0,2,3,9,16]), (624,11,[0,1,2,5,63]), (625,3,[0,0,0,2,6,40]), (626,3,[0,0,0,2,3,84]), (627,7,[0,0,0,1,1,210]), (628,5,[0,0,1,7,99]), (629,11,[0,1,1,1,3,66]), (630,6,[0,2,2,3,71]), (631,2,[0,0,19,85]), (632,2,[0,0,533]), (633,5,[0,583]), (634,5,[0,1,1,7,75]), (635,13,[0,2,3,219]), (636,11,[0,2,450]), (637,19,[0,0,1,2,243]), (638,11,[0,9,250]), (639,2,[0,2,5,158]), (640,2,[0,1,1,16,31])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk19_ok : pChunk19.all (checkT table) = true := by decide +kernel
def pChunk20 : List TableRow := [(641,2,[0,1,2,350]), (642,5,[0,6,14,23]), (643,2,[0,42,74]), (644,11,[0,0,0,0,1,2,109]), (645,2,[0,0,2,5,101]), (646,2,[0,1,1,1,5,46]), (647,2,[0,3,3,11,12]), (648,5,[0,3,8,89]), (649,11,[0,2,468]), (650,2,[0,43,78]), (651,3,[0,1,514]), (652,5,[0,596]), (653,2,[0,1,3,15,20]), (654,3,[0,0,0,12,94]), (655,13,[0,6,10,36]), (656,2,[0,7,9,35]), (657,5,[0,601]), (658,3,[0,1,4,4,50]), (659,6,[0,1,1,7,96]), (660,2,[0,4,19,29]), (661,5,[0,0,0,1,395]), (662,7,[0,39,97]), (663,5,[0,0,0,0,1,3,98]), (664,3,[0,0,0,0,5,140]), (665,3,[0,0,0,0,0,0,0,188]), (666,5,[0,0,0,1,4,7,11]), (667,3,[0,1,1,431]), (668,2,[0,0,1,5,175]), (669,10,[0,1,4,5,5,6]), (670,3,[0,0,0,510]), (671,5,[0,0,0,0,0,0,1,1,66]), (672,2,[0,0,9,211])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk20_ok : pChunk20.all (checkT table) = true := by decide +kernel
def pChunk21 : List TableRow := [(673,2,[0,13,254]), (674,2,[0,0,1,1,1,223]), (675,3,[0,0,0,3,319]), (676,11,[0,0,0,1,7,89]), (677,7,[0,0,0,0,0,0,1,2,5,6]), (678,5,[0,61,72]), (679,2,[0,0,570]), (680,2,[0,0,571]), (681,6,[0,2,5,6,25]), (682,3,[0,1,2,3,8,14]), (683,10,[0,1,2,6,90]), (684,2,[0,0,1,2,4,7,7]), (685,3,[0,1,4,315]), (686,3,[0,0,0,0,0,3,9,11]), (687,5,[0,5,11,53]), (688,2,[0,632]), (689,7,[0,3,3,3,5,9]), (690,11,[0,0,1,2,340]), (691,11,[0,0,0,1,1,1,2,2,3,3]), (692,3,[0,0,0,538]), (693,7,[0,0,0,0,1,1,223]), (694,12,[0,1,1,1,1,2,69]), (695,6,[0,1,3,5,97]), (696,5,[0,0,0,1,4,167]), (697,2,[0,0,1,11,123]), (698,3,[0,0,0,555]), (699,2,[0,6,21,30]), (700,2,[0,0,1,1,421]), (701,2,[0,1,18,141]), (702,5,[0,0,0,0,0,1,318]), (703,3,[0,1,3,21,28]), (704,5,[0,0,0,0,0,0,1,227])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk21_ok : pChunk21.all (checkT table) = true := by decide +kernel
def pChunk22 : List TableRow := [(705,2,[0,1,2,2,13,17]), (706,5,[0,0,0,0,1,1,9,24]), (707,26,[0,0,0,1,2,2,3,24]), (708,6,[0,0,1,2,7,72]), (709,2,[0,1,45,70]), (710,3,[0,0,0,0,0,0,0,0,0,0,0,4,7]), (711,2,[0,41,174]), (712,2,[0,3,4,15,15]), (713,7,[0,0,0,1,487]), (714,5,[0,1,595]), (715,11,[0,0,0,1,2,325]), (716,2,[0,11,14,33]), (717,2,[0,0,17,228]), (718,2,[0,0,634]), (719,2,[0,1,11,261]), (720,3,[0,1,1,1,1,3,3,19]), (721,5,[0,0,0,1,509]), (722,2,[0,0,1,1,4,191]), (723,19,[0,0,0,0,1,2,264]), (724,2,[0,1,9,10,28]), (725,6,[0,0,1,1,11,85]), (726,11,[0,0,0,0,0,0,1,2,112]), (727,5,[0,0,0,1,3,313]), (728,2,[0,4,6,10,15]), (729,3,[0,1,615]), (730,13,[0,0,0,1,8,169]), (731,2,[0,0,9,359]), (732,2,[0,1,4,8,80]), (733,6,[0,4,5,10,20]), (734,5,[0,0,0,0,1,4,179]), (735,3,[0,1,1,9,10,12]), (736,3,[0,0,0,8,314])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk22_ok : pChunk22.all (checkT table) = true := by decide +kernel
def pChunk23 : List TableRow := [(737,17,[0,0,0,0,1,8,109]), (738,17,[0,0,0,0,1,1,15,23]), (739,7,[0,0,0,1,521]), (740,3,[0,1,54,88]), (741,2,[0,1,624]), (742,3,[0,0,0,12,247]), (743,3,[0,0,0,0,0,4,242]), (744,3,[0,0,0,0,4,7,48]), (745,5,[0,0,0,1,39,43]), (746,11,[0,0,0,1,1,2,252]), (747,5,[0,0,0,0,0,1,4,134]), (748,15,[0,0,0,1,4,306]), (749,17,[0,2,606]), (750,2,[0,0,1,2,10,94]), (751,6,[0,1,3,3,294]), (752,2,[0,87,160]), (753,3,[0,1,12,12,24]), (754,11,[0,2,6,369]), (755,2,[0,1,6,426]), (756,7,[0,2,3,13,67]), (757,3,[0,0,0,0,0,3,348]), (758,2,[0,0,1,605]), (759,2,[0,10,488]), (760,3,[0,0,0,0,0,2,6,80]), (761,2,[0,0,94,103]), (762,3,[0,0,0,25,189]), (763,2,[0,0,1,1,3,351]), (764,5,[0,0,0,1,13,171]), (765,2,[0,0,1,613]), (766,2,[0,0,1,614]), (767,2,[0,2,2,2,2,152]), (768,7,[0,0,0,0,1,1,1,276])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk23_ok : pChunk23.all (checkT table) = true := by decide +kernel
def pChunk24 : List TableRow := [(769,6,[0,1,3,7,8,18]), (770,29,[0,1,1,2,455]), (771,3,[0,0,0,0,0,0,493]), (772,2,[0,1,12,357]), (773,10,[0,0,0,1,568]), (774,2,[0,1,678]), (775,26,[0,0,0,1,1,2,3,97]), (776,3,[0,1,679]), (777,7,[0,0,0,1,572]), (778,5,[0,0,1,3,471]), (779,2,[0,0,1,4,430]), (780,10,[0,0,0,1,574]), (781,3,[0,1,2,560]), (782,5,[0,0,0,1,1,4,4,37]), (783,2,[0,0,1,16,230]), (784,7,[0,2,2,27,58]), (785,2,[0,0,2,21,147]), (786,2,[0,0,1,631]), (787,13,[0,93,199]), (788,2,[0,0,1,5,21,30]), (789,5,[0,1,1,1,31,47]), (790,5,[0,0,0,1,585]), (791,2,[0,0,1,637]), (792,19,[0,0,0,0,1,1,1,14,21]), (793,5,[0,0,1,1,4,333]), (794,10,[0,0,0,1,41,74]), (795,5,[0,0,1,18,233]), (796,3,[0,0,0,2,35,58]), (797,3,[0,0,8,486]), (798,2,[0,0,1,4,446]), (799,2,[0,0,2,4,8,68]), (800,10,[0,0,1,3,498])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk24_ok : pChunk24.all (checkT table) = true := by decide +kernel
def pChunk25 : List TableRow := [(801,2,[0,0,1,1,9,212]), (802,3,[0,1,4,5,9,20]), (803,2,[0,1,4,4,267]), (804,3,[0,1,1,3,467]), (805,2,[0,0,29,336]), (806,2,[0,0,3,590]), (807,6,[0,0,1,4,5,170]), (808,10,[0,0,0,0,1,4,5,6,6]), (809,2,[0,0,1,9,368]), (810,2,[0,4,35,110]), (811,6,[0,1,2,37,80]), (812,17,[0,1,105,106]), (813,5,[0,0,0,0,0,1,1,5,101]), (814,7,[0,2,8,414]), (815,2,[0,0,1,662]), (816,7,[0,2,682]), (817,2,[0,760]), (818,7,[0,0,0,1,2,2,5,61]), (819,2,[0,762]), (820,2,[0,1,705]), (821,5,[0,4,8,9,37]), (822,3,[0,1,58,192]), (823,5,[0,7,582]), (824,5,[0,4,55,82]), (825,2,[0,1,75,165]), (826,2,[0,1,3,3,408]), (827,3,[0,1,1,24,195]), (828,10,[0,0,0,1,620]), (829,17,[0,0,0,0,1,573]), (830,3,[0,1,28,334]), (831,2,[0,0,1,1,37,90]), (832,3,[0,1,715])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk25_ok : pChunk25.all (checkT table) = true := by decide +kernel
def pChunk26 : List TableRow := [(833,10,[0,0,0,0,0,1,529]), (834,2,[0,0,1,1,1,1,2,214]), (835,3,[0,0,0,11,20,32]), (836,5,[0,784]), (837,2,[0,0,1,9,407]), (838,3,[0,1,1,658]), (839,14,[0,0,1,1,16,196]), (840,6,[0,0,1,1,4,404]), (841,2,[0,1,1,664]), (842,2,[0,0,1,1,3,452]), (843,2,[0,1,1,670]), (844,3,[0,1,24,371]), (845,5,[0,1,26,364]), (846,11,[0,0,0,1,1,2,425]), (847,7,[0,1,723]), (848,7,[0,0,0,0,1,10,256]), (849,3,[0,1,17,23,28]), (850,3,[0,1,726]), (851,3,[0,1,74,203]), (852,5,[0,0,0,0,0,0,1,490]), (853,5,[0,1,5,35,62]), (854,2,[0,29,472]), (855,2,[0,0,1,2,580]), (856,2,[0,0,1,28,274]), (857,5,[0,0,0,0,0,0,0,1,13,47]), (858,2,[0,1,7,9,168]), (859,5,[0,0,0,1,1,1,31,31]), (860,11,[0,0,0,1,14,302]), (861,5,[0,0,0,0,1,6,16,21]), (862,2,[0,0,1,1,24,166]), (863,5,[0,0,0,1,653]), (864,3,[0,0,0,3,54,57])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk26_ok : pChunk26.all (checkT table) = true := by decide +kernel
def pChunk27 : List TableRow := [(865,5,[0,0,0,1,75,82]), (866,2,[0,0,1,1,38,119]), (867,5,[0,0,1,3,4,10,33]), (868,2,[0,0,1,2,5,14,28]), (869,6,[0,0,1,1,621]), (870,2,[0,0,1,2,589]), (871,7,[0,1,3,4,411]), (872,5,[0,0,0,1,659]), (873,5,[0,0,1,11,423]), (874,3,[0,1,62,251]), (875,13,[0,0,1,703]), (876,13,[0,0,0,1,1,2,2,12,16]), (877,10,[0,0,0,1,1,1,3,4,55]), (878,2,[0,0,1,6,501]), (879,2,[0,0,1,3,3,398]), (880,5,[0,0,0,1,668]), (881,2,[0,1,1,3,4,6,43]), (882,5,[0,0,0,1,669]), (883,2,[0,1,7,550]), (884,2,[0,0,1,10,445]), (885,5,[0,0,1,3,3,4,4,18]), (886,3,[0,1,16,457]), (887,6,[0,0,1,3,23,119]), (888,2,[0,1,1,3,4,311]), (889,5,[0,4,43,172]), (890,7,[0,1,3,4,14,49]), (891,7,[0,0,0,0,0,1,567]), (892,5,[0,0,0,0,0,0,1,4,258]), (893,2,[0,0,1,1,641]), (894,2,[0,0,1,709]), (895,3,[0,1,9,9,156]), (896,5,[0,0,0,0,0,0,1,3,4,69])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk27_ok : pChunk27.all (checkT table) = true := by decide +kernel
def pChunk28 : List TableRow := [(897,2,[0,1,19,442]), (898,2,[0,1,5,22,133]), (899,3,[0,1,3,6,14,36]), (900,5,[0,1,108,193]), (901,3,[0,1,12,502]), (902,2,[0,0,1,4,22,93]), (903,2,[0,0,1,4,551]), (904,2,[0,0,1,3,9,245]), (905,5,[0,0,1,3,15,176]), (906,2,[0,1,749]), (907,5,[0,0,0,0,0,1,1,1,3,143]), (908,5,[0,0,0,0,1,1,6,11,17]), (909,5,[0,1,85,235]), (910,3,[0,1,750]), (911,2,[0,1,1,3,3,380]), (912,5,[0,1,1,1,617]), (913,2,[0,0,1,716]), (914,2,[0,3,9,460]), (915,2,[0,0,1,717]), (916,2,[0,1,1,77,135]), (917,3,[0,1,68,276]), (918,2,[0,1,43,356]), (919,10,[0,0,0,0,0,1,1,15,76]), (920,3,[0,1,3,642]), (921,3,[0,1,754]), (922,6,[0,1,3,7,397]), (923,26,[0,1,2,4,10,105]), (924,3,[0,1,2,11,360]), (925,3,[0,1,1,1,2,506]), (926,2,[0,6,661]), (927,2,[0,3,31,299]), (928,7,[0,0,1,1,2,28,64])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk28_ok : pChunk28.all (checkT table) = true := by decide +kernel
def pChunk29 : List TableRow := [(929,11,[0,0,1,1,3,8,162]), (930,2,[0,1,1,700]), (931,10,[0,0,0,0,1,633]), (932,5,[0,0,0,1,69,128]), (933,2,[0,1,3,7,403]), (934,3,[0,1,4,6,365]), (935,2,[0,0,1,3,5,367]), (936,2,[0,0,791]), (937,2,[0,0,1,2,619]), (938,3,[0,1,1,1,627]), (939,2,[0,1,7,576]), (940,3,[0,1,2,4,23,48]), (941,15,[0,0,1,3,7,336]), (942,2,[0,0,2,4,532]), (943,5,[0,0,1,7,531]), (944,3,[0,0,0,15,477]), (945,3,[0,1,4,4,424]), (946,5,[0,0,0,1,5,22,57]), (947,7,[0,1,1,3,44,60]), (948,10,[0,0,0,0,1,3,499]), (949,2,[0,1,1,2,599]), (950,2,[0,0,1,3,603]), (951,3,[0,1,3,16,280]), (952,2,[0,1,1,2,4,13,39]), (953,2,[0,1,16,496]), (954,2,[0,1,770]), (955,11,[0,0,0,0,0,1,2,11,81]), (956,5,[0,0,0,1,3,559]), (957,5,[0,0,0,0,1,652]), (958,14,[0,0,1,1,1,1,2,352]), (959,13,[0,0,0,1,18,353]), (960,3,[0,0,0,2,6,439])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk29_ok : pChunk29.all (checkT table) = true := by decide +kernel
def pChunk30 : List TableRow := [(961,2,[0,1,2,11,390]), (962,3,[0,1,4,55,87]), (963,11,[0,2,5,581]), (964,5,[0,1,3,26,217]), (965,2,[0,1,4,626]), (966,6,[0,1,2,92,101]), (967,3,[0,1,4,630]), (968,3,[0,0,0,0,0,2,23,105]), (969,2,[0,1,13,535]), (970,5,[0,0,1,1,684]), (971,5,[0,0,0,1,1,1,7,236]), (972,7,[0,1,4,635]), (973,5,[0,0,0,0,0,1,1,3,9,34]), (974,2,[0,1,4,6,400]), (975,2,[0,1,99,273]), (976,3,[0,1,785]), (977,6,[0,1,4,12,301]), (978,3,[0,1,68,343]), (979,5,[0,0,0,0,1,20,271]), (980,2,[0,0,1,1,1,604]), (981,2,[0,0,1,2,6,422]), (982,2,[0,0,1,2,2,2,6,75]), (983,2,[0,0,2,6,6,209]), (984,5,[0,0,1,13,491]), (985,6,[0,0,1,2,4,15,60]), (986,3,[0,1,796]), (987,2,[0,1,3,686]), (988,2,[0,0,1,6,6,10,24]), (989,6,[0,0,1,1,1,610]), (990,2,[0,1,16,528]), (991,7,[0,0,1,5,5,361]), (992,2,[0,1,1,731])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk30_ok : pChunk30.all (checkT table) = true := by decide +kernel
def pChunk31 : List TableRow := [(993,3,[0,1,1,3,607]), (994,3,[0,1,159,220]), (995,11,[0,2,19,22,45]), (996,5,[0,0,1,753]), (997,5,[0,0,0,0,0,1,35,134]), (998,2,[0,1,9,588]), (999,5,[0,0,0,0,1,5,8,136]), (1000,5,[0,1,811]), (1001,17,[0,1,7,14,249]), (1002,2,[0,0,1,757]), (1003,3,[0,1,1,10,19,65]), (1004,2,[0,1,814]), (1005,3,[0,1,1,1,3,3,354]), (1006,2,[0,1,9,594]), (1007,2,[0,0,2,733]), (1008,2,[0,1,1,2,644]), (1009,2,[0,0,1,33,401]), (1010,2,[0,2,775]), (1011,5,[0,0,0,1,95,164]), (1012,2,[0,1,6,6,7,78]), (1013,3,[0,1,2,713]), (1014,2,[0,0,1,2,2,7,8,25]), (1015,2,[0,0,1,1,4,539]), (1016,2,[0,0,1,2,680]), (1017,2,[0,1,1,1,8,434]), (1018,5,[0,0,0,0,1,4,12,111]), (1019,5,[0,0,1,68,293]), (1020,5,[0,0,0,1,1,1,1,495]), (1021,2,[0,0,1,6,54,54]), (1022,10,[0,0,0,1,720]), (1023,3,[0,1,816]), (1024,6,[0,0,1,4,36,118])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk31_ok : pChunk31.all (checkT table) = true := by decide +kernel
def pChunk32 : List TableRow := [(1025,6,[0,0,1,759]), (1026,6,[0,1,1,50,297]), (1027,3,[0,1,818]), (1028,6,[0,1,1,2,7,9,58]), (1029,29,[0,0,0,1,1,2,2,2,4,33]), (1030,5,[0,1,5,15,303]), (1031,7,[0,0,0,1,1,4,482]), (1032,2,[0,0,1,2,2,2,420]), (1033,5,[0,0,0,1,3,7,343]), (1034,7,[0,0,0,0,0,0,1,4,17,29]), (1035,5,[0,0,0,1,3,6,7,56]), (1036,2,[0,0,1,1,707]), (1037,2,[0,0,1,1,1,1,4,4,74]), (1038,2,[0,0,1,34,405]), (1039,2,[0,1,3,8,18,50]), (1040,5,[0,1,7,12,12,21]), (1041,7,[0,0,0,1,4,18,137]), (1042,6,[0,0,1,3,12,346]), (1043,3,[0,1,3,44,221]), (1044,5,[0,0,1,5,26,152]), (1045,3,[0,1,9,9,10,25]), (1046,5,[0,0,0,0,0,1,1,569]), (1047,5,[0,0,0,1,737]), (1048,2,[0,0,1,778]), (1049,3,[0,1,1,45,347]), (1050,5,[0,0,0,0,1,698]), (1051,5,[0,0,0,1,738]), (1052,5,[0,0,0,0,0,0,1,3,3,3,53]), (1053,5,[0,0,0,1,739]), (1054,10,[0,1,1,2,666]), (1055,2,[0,1,3,706]), (1056,3,[0,1,834])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk32_ok : pChunk32.all (checkT table) = true := by decide +kernel
def pChunk33 : List TableRow := [(1057,2,[0,0,1,3,10,385]), (1058,5,[0,0,0,1,37,345]), (1059,11,[0,0,0,0,0,0,0,0,0,1,6,121]), (1060,5,[0,0,0,0,0,0,0,1,562]), (1061,3,[0,1,6,12,344]), (1062,5,[0,0,0,1,9,36,39]), (1063,5,[0,1,74,406]), (1064,2,[0,1,28,522]), (1065,2,[0,1,1,1,10,438]), (1066,5,[0,0,1,4,646]), (1067,5,[0,0,0,1,4,593]), (1068,3,[0,1,1,5,602]), (1069,3,[0,1,38,494]), (1070,2,[0,0,1,797]), (1071,2,[0,0,1,6,11,272]), (1072,2,[0,0,1,4,651]), (1073,2,[0,1,3,14,18,36]), (1074,3,[0,1,846]), (1075,5,[0,0,1,127,257]), (1076,2,[0,0,1,801]), (1077,15,[0,0,0,0,0,0,1,5,12,46]), (1078,6,[0,0,1,1,1,1,4,20,22]), (1079,3,[0,1,855]), (1080,3,[0,1,6,47,151]), (1081,2,[0,1,3,16,22,28]), (1082,5,[0,0,0,0,0,0,0,1,578]), (1083,10,[0,0,0,1,3,11,316]), (1084,5,[0,0,0,1,751]), (1085,5,[0,1,3,20,393]), (1086,2,[0,0,1,1,1,63,120]), (1087,3,[0,1,3,3,6,6,57]), (1088,5,[0,0,0,1,49,335])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk33_ok : pChunk33.all (checkT table) = true := by decide +kernel
def pChunk34 : List TableRow := [(1089,5,[0,1,76,427]), (1090,13,[0,0,0,0,1,3,4,374]), (1091,2,[0,1,6,6,454]), (1092,3,[0,1,3,53,244]), (1093,3,[0,1,10,26,178]), (1094,5,[0,0,0,1,1,10,432]), (1095,3,[0,1,868]), (1096,6,[0,0,1,5,52,114]), (1097,3,[0,1,7,9,391]), (1098,3,[0,1,6,14,355]), (1099,3,[0,1,5,88,120]), (1100,2,[0,1,1,5,5,9,58]), (1101,3,[0,1,5,14,384]), (1102,5,[0,1,146,341]), (1103,2,[0,1,4,31,277]), (1104,6,[0,1,1,5,618]), (1105,3,[0,1,870]), (1106,2,[0,1,5,100,103]), (1107,5,[0,0,0,0,0,1,12,375]), (1108,3,[0,1,5,697]), (1109,6,[0,0,1,20,520]), (1110,5,[0,1,7,7,11,64]), (1111,3,[0,1,8,663]), (1112,5,[0,0,0,1,1,3,5,324]), (1113,5,[0,0,0,0,0,1,690]), (1114,3,[0,1,22,30,78]), (1115,5,[0,0,0,0,1,38,292]), (1116,3,[0,1,3,61,237]), (1117,3,[0,1,876]), (1118,2,[0,0,1,1,102,180]), (1119,5,[0,0,1,38,450]), (1120,2,[0,1,6,689])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk34_ok : pChunk34.all (checkT table) = true := by decide +kernel
def pChunk35 : List TableRow := [(1121,10,[0,0,0,1,8,18,123]), (1122,5,[0,0,1,1,3,58,76]), (1123,2,[0,0,1,3,3,29,79]), (1124,5,[0,1,7,17,327]), (1125,3,[0,1,7,685]), (1126,5,[0,0,1,817]), (1127,11,[0,0,0,1,763]), (1128,2,[0,1,3,3,38,104]), (1129,3,[0,1,1,1,10,478]), (1130,2,[0,1,8,675]), (1131,2,[0,0,1,821]), (1132,2,[0,0,1,35,475]), (1133,2,[0,0,1,823]), (1134,2,[0,1,3,5,11,192]), (1135,2,[0,0,1,14,29,89]), (1136,2,[0,0,1,16,554]), (1137,5,[0,1,3,740]), (1138,5,[0,1,12,625]), (1139,3,[0,1,15,19,184]), (1140,2,[0,0,1,1,8,544]), (1141,2,[0,0,1,1,746]), (1142,2,[0,1,22,31,90]), (1143,5,[0,1,1,1,3,8,309]), (1144,5,[0,0,0,1,774]), (1145,10,[0,0,0,0,0,1,12,402]), (1146,5,[0,0,1,827]), (1147,5,[0,0,0,1,3,667]), (1148,5,[0,0,0,0,0,0,1,1,1,485]), (1149,5,[0,0,0,0,1,7,541]), (1150,5,[0,0,1,43,456]), (1151,14,[0,0,1,3,5,525]), (1152,10,[0,0,0,1,62,338])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk35_ok : pChunk35.all (checkT table) = true := by decide +kernel
def pChunk36 : List TableRow := [(1153,2,[0,0,1,4,72,118]), (1154,10,[0,0,0,0,0,1,3,561]), (1155,7,[0,0,0,0,0,0,1,656]), (1156,2,[0,0,1,23,530]), (1157,5,[0,0,0,1,22,474]), (1158,11,[0,0,0,1,776]), (1159,5,[0,0,0,1,777]), (1160,3,[0,1,3,71,240]), (1161,2,[0,0,1,1,1,3,5,298]), (1162,2,[0,0,1,1,1,1,1,35,47]), (1163,5,[0,0,0,1,6,20,167]), (1164,2,[0,1,3,23,409]), (1165,5,[0,0,0,1,3,62,114]), (1166,2,[0,0,1,1,7,11,182]), (1167,2,[0,1,80,451]), (1168,6,[0,1,1,3,691]), (1169,5,[0,0,1,9,9,300]), (1170,5,[0,0,1,3,9,11,73]), (1171,2,[0,0,1,7,647]), (1172,2,[0,0,1,16,31,72]), (1173,7,[0,0,0,0,0,1,6,11,102]), (1174,3,[0,1,1,9,11,215]), (1175,2,[0,0,1,5,681]), (1176,5,[0,1,8,688]), (1177,2,[0,0,1,185,242]), (1178,3,[0,1,260,265]), (1179,6,[0,1,15,48,93]), (1180,2,[0,0,1,836]), (1181,7,[0,0,1,14,17,159]), (1182,5,[0,1,150,373]), (1183,2,[0,0,1,3,4,549]), (1184,2,[0,1,238,275])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk36_ok : pChunk36.all (checkT table) = true := by decide +kernel
def pChunk37 : List TableRow := [(1185,2,[0,1,923]), (1186,3,[0,1,27,50,52]), (1187,3,[0,1,924]), (1188,3,[0,1,48,516]), (1189,3,[0,1,149,376]), (1190,2,[0,1,925]), (1191,5,[0,0,0,0,1,743]), (1192,5,[0,0,1,5,11,377]), (1193,5,[0,0,0,1,787]), (1194,2,[0,0,1,1,756]), (1195,5,[0,0,1,838]), (1196,5,[0,0,0,1,1,7,517]), (1197,2,[0,0,1,143,303]), (1198,3,[0,1,38,545]), (1199,3,[0,1,1,810]), (1200,2,[0,0,1,139,310]), (1201,3,[0,1,928]), (1202,2,[0,0,1,15,575]), (1203,10,[0,0,0,0,0,0,1,14,332]), (1204,5,[0,1,117,420]), (1205,7,[0,0,0,0,1,4,4,9,47]), (1206,3,[0,1,18,608]), (1207,2,[0,0,1,7,657]), (1208,5,[0,0,0,1,30,444]), (1209,2,[0,1,3,748]), (1210,5,[0,0,0,1,157,199]), (1211,2,[0,1,85,465]), (1212,5,[0,1,8,8,9,81]), (1213,2,[0,0,1,1,1,8,470]), (1214,6,[0,1,937]), (1215,10,[0,0,0,1,3,4,497]), (1216,3,[0,1,4,16,428])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk37_ok : pChunk37.all (checkT table) = true := by decide +kernel
def pChunk38 : List TableRow := [(1217,5,[0,0,0,0,1,1,693]), (1218,5,[0,0,0,0,0,1,10,453]), (1219,3,[0,1,940]), (1220,5,[0,0,0,0,0,1,708]), (1221,10,[0,0,0,0,1,3,623]), (1222,2,[0,0,1,4,90,118]), (1223,3,[0,1,81,476]), (1224,2,[0,1,1,1,5,577]), (1225,2,[0,0,1,22,552]), (1226,2,[0,0,1,843]), (1227,5,[0,0,0,1,80,331]), (1228,3,[0,1,942]), (1229,6,[0,1,10,17,316]), (1230,6,[0,1,3,3,4,5,153]), (1231,5,[0,1,1,819]), (1232,5,[0,1,6,13,419]), (1233,3,[0,1,19,611]), (1234,5,[0,1,1,1,41,337]), (1235,3,[0,1,6,41,246]), (1236,5,[0,0,1,1,6,8,283]), (1237,5,[0,0,1,31,518]), (1238,5,[0,0,0,1,52,392]), (1239,2,[0,1,13,25,207]), (1240,5,[0,0,0,1,800]), (1241,2,[0,1,1,5,6,10,68]), (1242,2,[0,1,4,7,540]), (1243,5,[0,1,1,822]), (1244,2,[0,0,1,854]), (1245,2,[0,1,949]), (1246,3,[0,1,6,710]), (1247,5,[0,0,0,1,4,655]), (1248,7,[0,0,1,1,37,396])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk38_ok : pChunk38.all (checkT table) = true := by decide +kernel
def pChunk39 : List TableRow := [(1249,6,[0,1,6,6,513]), (1250,5,[0,0,1,3,718]), (1251,3,[0,1,952]), (1252,2,[0,0,1,22,557]), (1253,2,[0,0,1,6,43,169]), (1254,5,[0,0,0,1,803]), (1255,2,[0,0,1,858]), (1256,7,[0,0,0,1,9,23,123]), (1257,17,[0,0,0,1,44,418]), (1258,2,[0,0,1,1,19,481]), (1259,3,[0,1,955]), (1260,3,[0,1,1,824]), (1261,5,[0,0,0,1,1,124,138]), (1262,2,[0,0,1,161,312]), (1263,2,[0,1,4,7,27,67]), (1264,15,[0,0,1,3,4,563]), (1265,3,[0,1,1,825]), (1266,2,[0,0,1,7,672]), (1267,5,[0,0,0,0,1,4,39,94]), (1268,2,[0,1,49,537]), (1269,7,[0,0,0,0,0,0,1,35,204]), (1270,7,[0,0,0,0,0,1,1,1,1,11,91]), (1271,3,[0,1,958]), (1272,5,[0,0,0,0,1,1,1,28,152]), (1273,10,[0,0,0,0,1,752]), (1274,7,[0,1,6,7,15,86]), (1275,2,[0,1,14,654]), (1276,6,[0,0,1,11,616]), (1277,5,[0,0,1,1,22,469]), (1278,3,[0,1,1,1,6,566]), (1279,5,[0,1,5,5,42,51]), (1280,10,[0,0,0,1,806])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk39_ok : pChunk39.all (checkT table) = true := by decide +kernel
def pChunk40 : List TableRow := [(1281,2,[0,0,1,5,67,142]), (1282,2,[0,1,1,1,1,1,1,38,42]), (1283,5,[0,0,1,56,462]), (1284,2,[0,0,1,4,701]), (1285,2,[0,0,1,864]), (1286,5,[0,1,960]), (1287,2,[0,0,1,39,508]), (1288,3,[0,1,266,291]), (1289,3,[0,1,5,727]), (1290,2,[0,0,1,35,515]), (1291,3,[0,1,6,714]), (1292,3,[0,1,16,638]), (1293,2,[0,1,961]), (1294,5,[0,0,0,1,18,527]), (1295,7,[0,0,1,1,77,300]), (1296,2,[0,0,1,865]), (1297,2,[0,1,963]), (1298,5,[0,0,1,1,1,41,263]), (1299,5,[0,0,1,866]), (1300,2,[0,0,1,144,339]), (1301,5,[0,0,1,17,584]), (1302,3,[0,1,5,28,365]), (1303,5,[0,1,6,41,269]), (1304,2,[0,1,1,829]), (1305,3,[0,1,1,830]), (1306,5,[0,0,0,1,1,59,262]), (1307,7,[0,0,0,0,1,13,511]), (1308,15,[0,0,0,0,1,3,645]), (1309,2,[0,1,1,1,1,3,4,4,71]), (1310,2,[0,1,966]), (1311,5,[0,0,0,1,68,370]), (1312,3,[0,1,968])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk40_ok : pChunk40.all (checkT table) = true := by decide +kernel
def pChunk41 : List TableRow := [(1313,2,[0,0,1,13,612]), (1314,21,[0,1,5,59,255]), (1315,2,[0,0,1,56,473]), (1316,7,[0,0,0,1,815]), (1317,10,[0,0,0,1,6,11,307]), (1318,2,[0,0,1,111,389]), (1319,3,[0,1,10,694]), (1320,10,[0,0,0,0,1,142,179]), (1321,3,[0,1,1,1,48,338]), (1322,2,[0,1,1,835]), (1323,2,[0,0,1,1,116,248]), (1324,2,[0,0,1,10,37,141]), (1325,5,[0,0,1,6,7,458]), (1326,3,[0,1,31,587]), (1327,2,[0,1,7,11,447]), (1328,15,[0,0,0,0,0,1,58,232]), (1329,5,[0,0,0,0,0,1,17,415]), (1330,5,[0,0,0,0,1,761]), (1331,3,[0,1,115,461]), (1332,5,[0,1,18,640]), (1333,2,[0,1,5,29,379]), (1334,5,[0,0,1,1,19,505]), (1335,5,[0,1,3,4,21,201]), (1336,7,[0,0,0,1,1,1,29,253]), (1337,3,[0,1,13,21,276]), (1338,6,[0,1,12,77,106]), (1339,3,[0,1,15,665]), (1340,5,[0,0,1,6,695]), (1341,3,[0,1,981]), (1342,7,[0,0,0,0,1,5,27,140]), (1343,7,[0,0,1,235,252]), (1344,3,[0,1,982])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk41_ok : pChunk41.all (checkT table) = true := by decide +kernel
def pChunk42 : List TableRow := [(1345,3,[0,1,286,295]), (1346,6,[0,1,983]), (1347,3,[0,1,985]), (1348,15,[0,0,0,1,3,702]), (1349,7,[0,0,0,1,56,413]), (1350,3,[0,1,8,711]), (1351,6,[0,1,8,712]), (1352,5,[0,0,0,0,1,771]), (1353,5,[0,0,0,1,13,579]), (1354,2,[0,0,1,1,3,4,503]), (1355,3,[0,1,4,5,591]), (1356,2,[0,1,71,523]), (1357,5,[0,0,1,3,742]), (1358,2,[0,0,1,92,435]), (1359,2,[0,0,1,1,799]), (1360,6,[0,0,1,3,60,270]), (1361,2,[0,0,1,3,744]), (1362,3,[0,1,1,849]), (1363,2,[0,0,1,3,10,16,81]), (1364,2,[0,0,1,3,15,464]), (1365,3,[0,1,72,526]), (1366,5,[0,1,1,1,64,323]), (1367,2,[0,1,3,4,20,224]), (1368,22,[0,0,1,3,22,416]), (1369,14,[0,0,1,3,6,19,116]), (1370,6,[0,1,3,789]), (1371,2,[0,1,1,1,769]), (1372,2,[0,0,1,53,503]), (1373,5,[0,1,1,1,3,660]), (1374,7,[0,0,0,0,1,6,600]), (1375,3,[0,1,6,67,226]), (1376,2,[0,1,1,1,6,592])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk42_ok : pChunk42.all (checkT table) = true := by decide +kernel
def pChunk43 : List TableRow := [(1377,3,[0,1,3,53,380]), (1378,3,[0,1,6,734]), (1379,3,[0,1,1,6,6,448]), (1380,3,[0,1,6,735]), (1381,3,[0,1,6,736]), (1382,6,[0,1,1,3,24,362]), (1383,5,[0,1,15,17,308]), (1384,6,[0,1,3,7,7,347]), (1385,3,[0,1,1,8,12,330]), (1386,2,[0,1,13,692]), (1387,5,[0,1,3,5,5,19,32]), (1388,2,[0,0,1,1,103,304]), (1389,3,[0,1,3,793]), (1390,2,[0,0,1,190,329]), (1391,6,[0,0,1,13,639]), (1392,5,[0,0,0,0,0,0,1,3,3,3,162]), (1393,2,[0,0,1,914]), (1394,5,[0,1,152,441]), (1395,2,[0,1,995]), (1396,2,[0,0,1,14,629]), (1397,5,[0,0,1,4,719]), (1398,5,[0,1,1,48,479]), (1399,5,[0,0,0,1,1,33,390]), (1400,2,[0,1,239,363]), (1401,3,[0,1,5,22,436]), (1402,2,[0,1,1,47,483]), (1403,6,[0,0,1,7,42,208]), (1404,5,[0,1,58,556]), (1405,2,[0,0,1,926]), (1406,6,[0,0,1,927]), (1407,2,[0,1,3,3,25,265]), (1408,5,[0,1,7,43,300])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk43_ok : pChunk43.all (checkT table) = true := by decide +kernel
def pChunk44 : List TableRow := [(1409,12,[0,1,5,22,437]), (1410,2,[0,0,1,32,558]), (1411,2,[0,0,1,41,542]), (1412,2,[0,0,1,936]), (1413,2,[0,0,1,1,13,14,161]), (1414,11,[0,0,0,1,186,247]), (1415,3,[0,1,1,1,91,282]), (1416,2,[0,1,3,105,290]), (1417,3,[0,1,6,43,326]), (1418,10,[0,0,0,0,0,0,0,1,1,586]), (1419,3,[0,1,23,643]), (1420,5,[0,0,0,0,0,1,34,360]), (1421,3,[0,1,17,677]), (1422,3,[0,1,1007]), (1423,5,[0,0,0,1,6,671]), (1424,7,[0,1,162,443]), (1425,3,[0,1,1,1,117,244]), (1426,2,[0,1,1,1,1,81,171]), (1427,2,[0,1,1008]), (1428,11,[0,0,0,1,1,1,1,21,198]), (1429,3,[0,1,4,119,216]), (1430,2,[0,0,1,13,649]), (1431,3,[0,1,1010]), (1432,2,[0,1,1013]), (1433,3,[0,1,1014]), (1434,5,[0,0,0,0,0,1,12,20,58]), (1435,13,[0,0,0,1,1,74,278]), (1436,5,[0,0,1,4,50,268]), (1437,2,[0,1,4,76,289]), (1438,5,[0,1,1016]), (1439,5,[0,0,0,1,842]), (1440,2,[0,0,1,1,1,1,4,6,184])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk44_ok : pChunk44.all (checkT table) = true := by decide +kernel
def pChunk45 : List TableRow := [(1441,3,[0,1,3,804]), (1442,3,[0,1,4,767]), (1443,10,[0,0,0,0,0,0,0,1,676]), (1444,3,[0,1,3,805]), (1445,5,[0,0,1,4,728]), (1446,6,[0,1,8,724]), (1447,3,[0,1,14,58,159]), (1448,2,[0,0,1,4,729]), (1449,5,[0,0,0,0,0,1,98,202]), (1450,5,[0,1,1,3,5,7,13,17]), (1451,3,[0,1,1,881]), (1452,2,[0,1,1028]), (1453,10,[0,0,0,1,6,673]), (1454,2,[0,0,1,1,4,11,13,31]), (1455,3,[0,1,1029]), (1456,2,[0,1,1,7,687]), (1457,2,[0,1,11,49,206]), (1458,3,[0,1,3,6,622]), (1459,5,[0,0,0,0,0,0,1,19,372]), (1460,3,[0,1,127,489]), (1461,2,[0,0,1,131,408]), (1462,5,[0,0,0,0,0,0,1,1,10,16,21]), (1463,2,[0,0,1,4,29,363]), (1464,2,[0,0,1,944]), (1465,7,[0,1,1,3,3,609]), (1466,2,[0,1,92,519]), (1467,5,[0,1,3,26,492]), (1468,5,[0,1,1,31,543]), (1469,2,[0,0,1,4,732]), (1470,5,[0,0,0,0,1,21,504]), (1471,5,[0,0,0,0,0,0,1,26,336]), (1472,3,[0,1,1,1,788])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk45_ok : pChunk45.all (checkT table) = true := by decide +kernel
def pChunk46 : List TableRow := [(1473,2,[0,1,1,4,29,320]), (1474,3,[0,1,29,628]), (1475,2,[0,1,3,5,48,121]), (1476,3,[0,1,1032]), (1477,2,[0,1,8,730]), (1478,5,[0,0,0,1,1,1,1,24,185]), (1479,5,[0,0,0,1,1,12,524]), (1480,6,[0,0,1,23,598]), (1481,2,[0,1,1,10,650]), (1482,2,[0,1,289,349]), (1483,5,[0,1,5,9,548]), (1484,5,[0,0,1,109,440]), (1485,2,[0,0,1,214,332]), (1486,2,[0,0,1,3,3,648]), (1487,5,[0,0,0,1,4,10,433]), (1488,7,[0,1,3,813]), (1489,10,[0,0,0,0,1,3,8,13,56]), (1490,3,[0,1,1,889]), (1491,6,[0,1,20,674]), (1492,2,[0,0,1,9,45,181]), (1493,6,[0,1,6,8,17,113]), (1494,2,[0,1,315,333]), (1495,2,[0,0,1,1,3,6,500]), (1496,5,[0,1,62,564]), (1497,5,[0,0,0,1,9,636]), (1498,3,[0,1,3,18,536]), (1499,3,[0,1,12,41,234]), (1500,3,[0,1,4,781]), (1501,2,[0,0,1,1,4,683]), (1502,2,[0,0,1,3,21,459]), (1503,3,[0,1,45,597]), (1504,3,[0,1,14,699])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk46_ok : pChunk46.all (checkT table) = true := by decide +kernel
def pChunk47 : List TableRow := [(1505,10,[0,0,0,0,0,0,1,1,1,3,7,80]), (1506,5,[0,0,1,1,1,7,17,130]), (1507,3,[0,1,214,412]), (1508,2,[0,1,4,59,358]), (1509,2,[0,0,1,3,18,480]), (1510,2,[0,1,1054]), (1511,7,[0,0,0,0,1,4,5,11,77])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk47_ok : pChunk47.all (checkT table) = true := by decide +kernel
def chunks : List (List TableRow) := [pChunk0, pChunk1, pChunk2, pChunk3, pChunk4, pChunk5, pChunk6, pChunk7, pChunk8, pChunk9, pChunk10, pChunk11, pChunk12, pChunk13, pChunk14, pChunk15, pChunk16, pChunk17, pChunk18, pChunk19, pChunk20, pChunk21, pChunk22, pChunk23, pChunk24, pChunk25, pChunk26, pChunk27, pChunk28, pChunk29, pChunk30, pChunk31, pChunk32, pChunk33, pChunk34, pChunk35, pChunk36, pChunk37, pChunk38, pChunk39, pChunk40, pChunk41, pChunk42, pChunk43, pChunk44, pChunk45, pChunk46, pChunk47]
def rows := chunks.flatten
theorem chunksChecked : chunks.all (fun c => c.all (checkT table)) = true := by
  simp only [chunks,List.all_cons,List.all_nil,pChunk0_ok, pChunk1_ok, pChunk2_ok, pChunk3_ok, pChunk4_ok, pChunk5_ok, pChunk6_ok, pChunk7_ok, pChunk8_ok, pChunk9_ok, pChunk10_ok, pChunk11_ok, pChunk12_ok, pChunk13_ok, pChunk14_ok, pChunk15_ok, pChunk16_ok, pChunk17_ok, pChunk18_ok, pChunk19_ok, pChunk20_ok, pChunk21_ok, pChunk22_ok, pChunk23_ok, pChunk24_ok, pChunk25_ok, pChunk26_ok, pChunk27_ok, pChunk28_ok, pChunk29_ok, pChunk30_ok, pChunk31_ok, pChunk32_ok, pChunk33_ok, pChunk34_ok, pChunk35_ok, pChunk36_ok, pChunk37_ok, pChunk38_ok, pChunk39_ok, pChunk40_ok, pChunk41_ok, pChunk42_ok, pChunk43_ok, pChunk44_ok, pChunk45_ok, pChunk46_ok, pChunk47_ok,Bool.and_true]
theorem rowIndices : rows.map Prod.fst = List.range' 1 1511 := by decide +kernel
theorem allChecked (i : ℕ) (hp : 0 < i) (hi : i < table.size) :
    ∃ r : TableRow, r.1 = i ∧ checkT table r = true := by
  have hI : i ∈ rows.map Prod.fst := by
    rw [rowIndices,List.mem_range'_1]
    exact ⟨hp,hi⟩
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hI
  obtain ⟨c,hc,hm⟩ := List.mem_flatten.mp hr
  exact ⟨r,he,List.all_eq_true.mp (List.all_eq_true.mp chunksChecked c hc) r hm⟩
theorem allPrimes (i : ℕ) (hi : i < table.size) : (table.get i).Prime :=
  table_sound table (by decide) allChecked i hi
end A215895Primes

namespace A215895Blocks
open APPeriodic A215895Certificate GenericLucasCertificate A215895TableCore A215895Primes Finset
def rules : List Regel := [(7,1,0), (7,2,0), (7,3,0), (7,4,0), (7,5,0), (7,6,0), (11,1,6), (11,2,3), (11,3,2), (11,4,7), (11,5,10), (11,6,1), (13,1,8), (13,2,4), (13,3,7), (13,4,2), (13,5,12), (13,6,10), (17,1,6), (17,2,3), (17,3,2), (17,4,10), (17,5,8), (17,6,1), (19,1,8), (19,2,4), (19,3,9), (19,4,2), (19,5,13), (19,6,14), (23,1,22), (23,2,11), (23,3,15), (23,4,17), (23,5,9), (23,6,19), (29,1,22), (29,2,11), (29,3,17), (29,4,20), (29,5,16), (29,6,23), (31,1,7), (31,2,19), (31,3,23), (31,4,25), (31,5,20), (31,6,27), (37,1,1), (37,2,19), (37,3,25), (37,4,28), (37,5,15), (37,6,31), (41,1,23), (41,2,32), (41,3,35), (41,4,16), (41,5,21), (41,6,38), (43,1,27), (43,2,35), (43,3,9), (43,4,39), (43,5,14), (43,6,26), (47,1,17), (47,2,32), (47,3,37), (47,4,16), (47,5,41), (47,6,42), (53,1,51), (53,2,52), (53,3,17), (53,4,26), (53,5,42), (53,6,35), (59,1,45), (59,2,52), (59,3,15), (59,4,26), (59,5,9), (59,6,37), (61,1,14), (61,2,7), (61,3,25), (61,4,34), (61,5,15), (61,6,43), (67,1,2), (67,2,1), (67,3,23), (67,4,34), (67,5,54), (67,6,45), (71,1,40), (71,2,20), (71,3,37), (71,4,10), (71,5,8), (71,6,54), (73,1,46), (73,2,23), (73,3,64), (73,4,48), (73,5,53), (73,6,32), (79,1,34), (79,2,17), (79,3,64), (79,4,48), (79,5,70), (79,6,32), (83,1,80), (83,2,40), (83,3,82), (83,4,20), (83,5,16), (83,6,41), (89,1,68), (89,2,34), (89,3,82), (89,4,17), (89,5,67), (89,6,41), (97,1,3), (97,2,50), (97,3,1), (97,4,25), (97,5,20), (97,6,49), (101,1,57), (101,2,79), (101,3,19), (101,4,90), (101,5,72), (101,6,60), (103,1,65), (103,2,84), (103,3,56), (103,4,42), (103,5,13), (103,6,28), (107,1,39), (107,2,73), (107,3,13), (107,4,90), (107,5,72), (107,6,60), (109,1,47), (109,2,78), (109,3,52), (109,4,39), (109,5,53), (109,6,26), (113,1,109), (113,2,111), (113,3,74), (113,4,112), (113,5,67), (113,6,37), (127,1,4), (127,2,2), (127,3,86), (127,4,1), (127,5,77), (127,6,43), (131,1,74), (131,2,37), (131,3,112), (131,4,84), (131,5,41), (131,6,56), (137,1,50), (137,2,25), (137,3,108), (137,4,81), (137,5,10), (137,6,54), (139,1,60), (139,2,30), (139,3,20), (139,4,15), (139,5,12), (139,6,10), (149,1,114), (149,2,57), (149,3,38), (149,4,103), (149,5,142), (149,6,19), (151,1,35), (151,2,93), (151,3,62), (151,4,122), (151,5,7), (151,6,31), (157,1,5), (157,2,81), (157,3,54), (157,4,119), (157,5,1), (157,6,27), (163,1,103), (163,2,133), (163,3,143), (163,4,148), (163,5,151), (163,6,153), (167,1,61), (167,2,114), (167,3,76), (167,4,57), (167,5,79), (167,6,38), (173,1,167), (173,2,170), (173,3,171), (173,4,85), (173,5,68), (173,6,172), (179,1,137), (179,2,158), (179,3,165), (179,4,79), (179,5,99), (179,6,172), (181,1,42), (181,2,21), (181,3,14), (181,4,101), (181,5,117), (181,6,7), (191,1,108), (191,2,54), (191,3,36), (191,4,27), (191,5,98), (191,6,18), (193,1,122), (193,2,61), (193,3,105), (193,4,127), (193,5,63), (193,6,149), (197,1,72), (197,2,36), (197,3,24), (197,4,18), (197,5,172), (197,6,12), (199,1,86), (199,2,43), (199,3,95), (199,4,121), (199,5,57), (199,6,147), (211,1,49), (211,2,130), (211,3,157), (211,4,65), (211,5,52), (211,6,184), (223,1,141), (223,2,182), (223,3,47), (223,4,91), (223,5,162), (223,6,135), (227,1,83), (227,2,155), (227,3,179), (227,4,191), (227,5,62), (227,6,203), (229,1,99), (229,2,164), (229,3,33), (229,4,82), (229,5,203), (229,6,131), (233,1,225), (233,2,229), (233,3,75), (233,4,231), (233,5,45), (233,6,154), (239,1,183), (239,2,211), (239,3,61), (239,4,225), (239,5,180), (239,6,150), (241,1,56), (241,2,28), (241,3,99), (241,4,14), (241,5,204), (241,6,170), (251,1,142), (251,2,71), (251,3,131), (251,4,161), (251,5,179), (251,6,191), (257,1,94), (257,2,47), (257,3,117), (257,4,152), (257,5,173), (257,6,187), (263,1,254), (263,2,127), (263,3,260), (263,4,195), (263,5,156), (263,6,130), (269,1,206), (269,2,103), (269,3,248), (269,4,186), (269,5,95), (269,6,124), (271,1,63), (271,2,167), (271,3,21), (271,4,219), (271,5,121), (271,6,146), (277,1,9), (277,2,143), (277,3,3), (277,4,210), (277,5,168), (277,6,140), (281,1,159), (281,2,220), (281,3,53), (281,4,110), (281,5,88), (281,6,167), (283,1,179), (283,2,231), (283,3,154), (283,4,257), (283,5,149), (283,6,77), (293,1,283), (293,2,288), (293,3,192), (293,4,144), (293,5,291), (293,6,96), (307,1,10), (307,2,5), (307,3,208), (307,4,156), (307,5,2), (307,6,104), (311,1,176), (311,2,88), (311,3,266), (311,4,44), (311,5,284), (311,6,133), (313,1,198), (313,2,99), (313,3,66), (313,4,206), (313,5,290), (313,6,33)]

def row0 : List Row := [(4,2,0,0), (91,2,0,0), (114,2,0,0), (304,2,0,0), (472,2,0,0), (667,2,0,0), (707,2,0,0), (2119,2,0,0), (2303,0,6,641), (2556,2,0,0), (2714,0,6,397), (3913,2,0,0), (4077,2,0,0), (4474,2,0,0), (4968,0,2,397), (6060,0,2,359), (6148,2,0,0), (6153,2,0,0), (6322,2,0,0), (7847,0,3,571), (7901,2,0,0), (8176,0,4,401), (8683,0,6,317), (8697,0,1,457), (9160,2,0,0), (9173,0,3,353), (9611,0,1,457), (9633,0,1,389), (9914,0,2,367), (10293,0,5,317), (10399,2,0,0), (10493,0,2,733), (10790,0,1,523), (11250,1,1006,28620646114754210537), (11466,0,3,919), (12159,0,1,601), (12646,1,1342,29125313276035896043), (13207,0,5,439), (13395,0,2,491), (14513,0,5,409), (15179,0,3,401), (15223,0,3,787), (15465,0,3,317), (15605,0,2,349), (15920,1,366,28656798211950258955), (16364,0,2,673)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover0 : cover 1 16384 rules row0 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid0 : row0.all (validRowT A215895Primes.table 1) = true := by decide +kernel
theorem seg0 (m : ℕ) (hlo : 1 ≤ m) (hhi : m < 16385) : Done m := by
  have hj : m-1 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 1 16384 rules row0 cover0 valid0 (m-1) hj
  have he : 1+(m-1)=m := by omega
  rwa [he] at h

def row1 : List Row := [(245,2,0,0), (773,1,1296,29557905302855588612), (960,0,2,503), (1132,0,4,587), (3144,0,6,557), (3254,0,1,431), (3310,0,1,349), (4039,0,2,823), (4260,0,1,661), (5542,0,1,557), (5656,0,6,1901), (6240,2,0,0), (6786,0,1,619), (7210,1,2474,30891446004834874136), (7364,0,3,421), (8770,0,1,461), (8835,0,4,1621), (9451,0,3,347), (9595,0,1,743), (9605,0,6,1669), (9646,0,1,383), (9663,0,1,881), (10063,0,3,1117), (10911,0,2,563), (11113,0,4,1093), (12179,0,3,769), (13144,0,1,449), (13804,0,3,859), (14090,0,4,1361), (14787,0,4,487), (15266,0,1,613), (15557,0,1,701), (15718,0,6,2099), (16098,0,5,1201)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover1 : cover 16385 16384 rules row1 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid1 : row1.all (validRowT A215895Primes.table 16385) = true := by decide +kernel
theorem seg1 (m : ℕ) (hlo : 16385 ≤ m) (hhi : m < 32769) : Done m := by
  have hj : m-16385 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 16385 16384 rules row1 cover1 valid1 (m-16385) hj
  have he : 16385+(m-16385)=m := by omega
  rwa [he] at h

def row2 : List Row := [(686,0,1,659), (819,0,3,463), (1049,2,0,0), (1593,0,2,1291), (1835,0,2,643), (2017,0,3,1543), (2149,0,1,887), (2519,0,1,353), (2615,0,3,1117), (2704,0,4,509), (2891,0,4,1069), (2986,0,3,1187), (3514,0,1,569), (3832,0,4,2063), (3870,0,5,353), (4013,0,6,653), (4672,0,1,673), (4749,0,1,827), (4932,0,1,643), (6182,1,3644,32910009002679155519), (6268,0,3,919), (6567,1,120,30747542112486189903), (6939,0,6,1153), (7770,0,2,769), (8382,1,3990,33558685738816064321), (8954,1,230,31108023691245175643), (9347,1,1207,31792782009494555472), (10613,0,4,1429), (10784,0,5,409), (11242,0,2,701), (11393,0,3,1307), (11455,0,2,349), (11957,0,4,317), (12428,0,4,761), (13002,0,2,617), (13017,0,1,823), (13153,0,2,769), (13369,0,1,739), (13373,0,1,449), (14751,0,2,883), (15488,0,2,491), (15834,0,2,1567), (15966,0,2,1597), (16285,0,1,347)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover2 : cover 32769 16384 rules row2 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid2 : row2.all (validRowT A215895Primes.table 32769) = true := by decide +kernel
theorem seg2 (m : ℕ) (hlo : 32769 ≤ m) (hhi : m < 49153) : Done m := by
  have hj : m-32769 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 32769 16384 rules row2 cover2 valid2 (m-32769) hj
  have he : 32769+(m-32769)=m := by omega
  rwa [he] at h

def row3 : List Row := [(1181,0,1,557), (1246,0,4,2311), (1631,1,935,32297431595929516909), (1664,0,5,1951), (1727,0,1,997), (1810,0,2,457), (2254,0,4,331), (2390,0,3,1789), (2475,0,4,1499), (2811,0,1,431), (2874,0,3,359), (3146,0,2,613), (3773,0,3,487), (4197,0,1,593), (4945,0,2,1451), (5107,0,2,443), (5203,0,1,661), (5235,0,3,457), (5473,0,1,439), (5536,0,2,367), (5565,0,1,547), (6142,0,5,523), (6155,0,1,541), (6383,0,1,389), (6648,0,1,409), (7198,0,2,1051), (7200,1,789,32802098748721963894), (7777,0,2,1171), (7923,0,4,2203), (8014,0,1,947), (8095,0,4,1613), (8209,0,6,709), (8256,0,1,1109), (8414,0,1,431), (8641,2,0,0), (9155,0,3,1187), (9202,0,2,1283), (9306,0,2,401), (9321,0,1,569), (9683,0,2,881), (9917,0,2,953), (10379,0,1,1091), (10582,0,1,383), (11388,0,2,1553), (12400,0,1,911), (12704,0,1,449), (12925,0,2,1783), (13006,0,1,1187), (13250,0,4,691), (13453,0,3,1429), (13754,1,2994,34496156188016341884), (13871,0,1,587), (14647,0,6,2393), (15021,0,2,1493), (15063,0,2,457), (15260,1,839,33631218666041002895), (15362,0,1,853), (15393,0,3,503), (15553,1,824,33667265063840142224), (16170,1,2232,34243919450361019272), (16225,0,2,1607)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover3 : cover 49153 16384 rules row3 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid3 : row3.all (validRowT A215895Primes.table 49153) = true := by decide +kernel
theorem seg3 (m : ℕ) (hlo : 49153 ≤ m) (hhi : m < 65537) : Done m := by
  have hj : m-49153 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 49153 16384 rules row3 cover3 valid3 (m-49153) hj
  have he : 49153+(m-49153)=m := by omega
  rwa [he] at h

def row4 : List Row := [(878,0,1,563), (1403,0,1,571), (1695,0,3,571), (1739,0,3,383), (1743,0,2,1499), (2319,0,2,1223), (2436,0,3,619), (2579,0,3,2069), (3108,0,1,1021), (3925,0,2,619), (4123,0,3,433), (4146,1,1777,34388122625204052885), (4247,1,1746,34352076244597369750), (4508,0,2,331), (4707,0,3,1319), (4937,0,2,397), (5017,0,3,2267), (5462,0,2,1201), (5488,0,2,347), (5773,0,3,2477), (6788,0,2,1427), (6814,1,2443,34748586594542574490), (6973,0,1,421), (7034,0,1,499), (7126,0,3,2423), (7948,0,3,613), (8447,0,3,683), (8564,0,5,2437), (8732,0,3,421), (8832,0,2,1831), (9499,0,1,421), (10022,1,8638,36010157645856654203), (10214,1,4190,35289264943435346839), (10253,0,1,683), (10383,0,3,499), (11138,0,1,919), (11658,0,2,1087), (11727,0,6,433), (12024,0,1,499), (12255,0,4,433), (12508,0,1,811), (12736,0,3,761), (12963,0,1,1069), (14107,0,1,653), (14565,0,1,821), (15137,0,1,601), (15211,0,3,2663), (15311,0,3,467), (15893,0,3,1871), (16325,0,1,1427)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover4 : cover 65537 16384 rules row4 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid4 : row4.all (validRowT A215895Primes.table 65537) = true := by decide +kernel
theorem seg4 (m : ℕ) (hlo : 65537 ≤ m) (hhi : m < 81921) : Done m := by
  have hj : m-65537 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 65537 16384 rules row4 cover4 valid4 (m-65537) hj
  have he : 65537+(m-65537)=m := by omega
  rwa [he] at h

def row5 : List Row := [(232,1,7271,35974146484191583124), (302,0,1,1051), (1167,0,1,739), (1800,0,5,823), (1893,0,3,2281), (2185,0,4,431), (2556,0,6,2081), (2952,0,1,677), (3377,0,1,937), (3399,0,3,1877), (6282,0,1,1103), (7023,0,1,353), (7205,0,2,1747), (7470,0,1,541), (8354,0,4,733), (8536,0,2,347), (9080,0,1,337), (9313,0,3,1117), (9621,0,1,617), (9878,0,2,1559), (10198,0,3,1223), (10411,0,3,2797), (10505,0,1,331), (10743,0,1,853), (11216,0,3,787), (12035,0,3,367), (12101,0,3,1489), (12225,1,858,35217277830188379079), (12254,0,1,1013), (12875,0,4,389), (12899,0,3,1499), (12980,0,1,863), (13388,0,1,587), (13959,0,1,1693), (14212,0,2,1319), (14971,0,1,1409), (16105,0,4,1117), (16269,0,3,2887), (16320,0,1,467)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover5 : cover 81921 16384 rules row5 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid5 : row5.all (validRowT A215895Primes.table 81921) = true := by decide +kernel
theorem seg5 (m : ℕ) (hlo : 81921 ≤ m) (hhi : m < 98305) : Done m := by
  have hj : m-81921 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 81921 16384 rules row5 cover5 valid5 (m-81921) hj
  have he : 81921+(m-81921)=m := by omega
  rwa [he] at h

def row6 : List Row := [(435,0,4,331), (901,0,6,3851), (1099,0,1,439), (1366,0,3,883), (1982,0,2,761), (2008,0,3,397), (2211,0,2,1601), (2529,0,3,853), (2723,0,5,2897), (4120,0,1,1307), (4396,0,2,463), (4450,0,3,569), (5423,0,3,1399), (5623,0,2,379), (5929,0,1,487), (6397,0,2,1213), (6566,0,5,541), (6585,0,2,719), (6764,0,3,1553), (6787,0,6,613), (6904,0,6,1811), (7193,0,1,619), (7427,0,3,619), (7750,0,4,1151), (7820,0,5,907), (7898,0,1,1423), (8096,0,4,733), (8197,0,1,643), (8623,0,4,3467), (8987,0,3,2333), (9203,0,3,739), (9335,0,3,1097), (9405,0,1,743), (10644,0,3,953), (11260,0,3,509), (11494,0,3,1087), (11849,0,3,563), (11901,0,1,787), (12157,0,4,3323), (12590,0,3,491), (12767,0,2,479), (13015,0,2,431), (13662,0,1,397), (13834,0,1,1471), (13959,0,4,823), (14137,0,6,2477), (14333,0,2,1549), (15099,0,2,1217)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover6 : cover 98305 16384 rules row6 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid6 : row6.all (validRowT A215895Primes.table 98305) = true := by decide +kernel
theorem seg6 (m : ℕ) (hlo : 98305 ≤ m) (hhi : m < 114689) : Done m := by
  have hj : m-98305 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 98305 16384 rules row6 cover6 valid6 (m-98305) hj
  have he : 98305+(m-98305)=m := by omega
  rwa [he] at h

def row7 : List Row := [(325,0,6,1327), (808,0,3,2719), (1454,0,3,1879), (1607,0,3,491), (1636,0,3,2381), (1722,0,2,2411), (2062,0,1,433), (2129,0,1,1039), (2411,0,6,433), (3026,0,1,1697), (3152,1,2701,36082356158589739994), (3577,0,1,443), (4383,0,3,2269), (4643,0,1,389), (5772,0,3,2377), (6550,0,5,419), (7213,0,1,757), (7455,0,3,727), (7878,0,3,487), (8075,0,3,389), (8157,0,2,1061), (8354,0,1,1447), (8736,1,2883,36262605713993286622), (8764,0,3,2777), (9818,0,4,2239), (9930,0,1,1597), (10980,0,1,607), (11050,0,3,3061), (11292,0,2,617), (11331,0,5,1601), (11375,0,1,449), (11888,0,1,701), (12365,0,6,757), (12504,0,2,587), (12688,0,4,421), (12743,0,2,1949), (12850,1,6589,37596216655838342107), (12959,0,2,619), (13388,0,2,677), (13549,0,5,1093), (14137,0,6,2539), (14246,0,2,2243), (14592,0,1,349), (14822,0,4,3217), (15043,0,1,823), (15790,0,5,617), (15951,0,1,997), (16193,0,3,397)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover7 : cover 114689 16384 rules row7 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid7 : row7.all (validRowT A215895Primes.table 114689) = true := by decide +kernel
theorem seg7 (m : ℕ) (hlo : 114689 ≤ m) (hhi : m < 131073) : Done m := by
  have hj : m-114689 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 114689 16384 rules row7 cover7 valid7 (m-114689) hj
  have he : 114689+(m-114689)=m := by omega
  rwa [he] at h

def row8 : List Row := [(63,0,2,647), (399,0,1,709), (1463,0,2,1601), (1662,0,2,1663), (2065,0,2,347), (2071,0,1,419), (2156,0,1,1811), (3444,0,2,1061), (4099,0,4,3449), (4309,0,4,1663), (5705,0,2,569), (6608,0,2,557), (6860,0,3,811), (7081,0,1,727), (7263,0,1,631), (7481,0,5,857), (7549,0,1,541), (8844,0,1,839), (9463,0,1,983), (9577,0,4,379), (9691,0,4,1193), (10017,0,6,1621), (10021,0,2,2543), (10142,0,1,1579), (10799,0,2,331), (11256,0,3,3019), (11451,0,3,983), (11880,0,1,353), (12114,0,3,2129), (12244,0,3,431), (12411,0,2,2029), (12603,0,1,1361), (12965,0,1,419), (13142,0,2,2153), (13423,0,1,1481), (13713,0,2,1231), (13852,0,2,419), (13971,0,3,1871), (14322,0,1,389), (14369,1,1264,37127666476016163820), (14952,0,3,1997), (15000,0,4,331), (15386,0,1,647), (15565,0,5,769), (15671,0,3,2393), (15986,0,1,383)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover8 : cover 131073 16384 rules row8 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid8 : row8.all (validRowT A215895Primes.table 131073) = true := by decide +kernel
theorem seg8 (m : ℕ) (hlo : 131073 ≤ m) (hhi : m < 147457) : Done m := by
  have hj : m-131073 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 131073 16384 rules row8 cover8 valid8 (m-131073) hj
  have he : 131073+(m-131073)=m := by omega
  rwa [he] at h

def row9 : List Row := [(39,0,5,1259), (255,0,2,347), (388,0,2,1543), (392,1,266,36803354543504989175), (592,0,2,1439), (1081,0,2,463), (1576,0,2,2521), (1723,0,2,1229), (2592,0,2,1907), (2715,0,2,2887), (2990,0,2,2213), (3406,0,1,991), (3515,0,2,431), (3903,0,3,1487), (3933,0,4,2687), (4292,0,1,1693), (4396,0,2,383), (4948,0,3,2857), (5608,0,1,1987), (6442,0,2,2069), (7410,0,2,1153), (7665,0,2,2683), (8175,0,1,751), (8297,0,2,2857), (8549,0,1,409), (9066,0,1,373), (9139,0,1,449), (9807,0,3,709), (9843,0,2,349), (10002,0,5,3187), (10452,0,2,1069), (10888,0,1,853), (10962,1,1430,37524229679933817863), (11174,0,3,2539), (11916,0,4,421), (14251,0,1,1279), (14276,0,1,389), (14331,0,1,2141), (14732,0,1,599), (15403,0,2,727), (15585,0,1,1171)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover9 : cover 147457 16384 rules row9 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid9 : row9.all (validRowT A215895Primes.table 147457) = true := by decide +kernel
theorem seg9 (m : ℕ) (hlo : 147457 ≤ m) (hhi : m < 163841) : Done m := by
  have hj : m-147457 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 147457 16384 rules row9 cover9 valid9 (m-147457) hj
  have he : 147457+(m-147457)=m := by omega
  rwa [he] at h

def row10 : List Row := [(103,0,1,1163), (1376,0,1,1831), (2198,0,1,1499), (2334,0,2,359), (2516,0,2,563), (2754,0,1,739), (2824,0,4,449), (3716,0,5,347), (4041,0,1,443), (4661,0,2,619), (5677,0,5,431), (6520,0,1,1061), (6685,0,3,907), (7812,0,2,2027), (7900,0,2,419), (9117,0,1,353), (10110,0,2,1439), (11064,0,2,1877), (11155,0,3,661), (11317,0,1,751), (12362,0,1,1831), (12955,0,2,503), (13059,0,2,367), (13142,0,1,761), (13939,1,479,37884728876724169750), (14192,0,1,1303), (14455,1,2301,38101007246276197394), (15232,0,1,401), (15287,1,6929,38641615174801269772), (15577,0,2,431), (15690,0,2,373), (15963,0,1,643), (16366,1,21647,40984313941909677025)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover10 : cover 163841 16384 rules row10 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid10 : row10.all (validRowT A215895Primes.table 163841) = true := by decide +kernel
theorem seg10 (m : ℕ) (hlo : 163841 ≤ m) (hhi : m < 180225) : Done m := by
  have hj : m-163841 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 163841 16384 rules row10 cover10 valid10 (m-163841) hj
  have he : 163841+(m-163841)=m := by omega
  rwa [he] at h

def row11 : List Row := [(205,0,1,1201), (268,0,1,359), (1000,1,12581,39542563850116070402), (1104,0,1,419), (1169,0,6,569), (1407,0,1,2131), (1412,0,3,2267), (1526,0,1,1153), (1620,0,4,2111), (1924,0,3,2711), (2490,0,1,463), (2813,0,1,677), (3099,0,2,607), (3341,0,1,991), (4485,0,1,2351), (4623,0,2,709), (4627,0,6,1123), (5041,0,3,503), (5866,0,2,389), (6009,0,1,643), (6057,0,2,1907), (6310,0,2,337), (6432,0,3,1901), (7114,0,3,577), (7246,0,5,1487), (7400,0,3,809), (7545,0,3,3557), (8304,0,3,479), (8609,0,3,919), (8676,0,1,709), (10394,0,4,3779), (11136,0,1,443), (11733,0,1,373), (12290,0,2,331), (12389,0,2,379), (12654,0,3,3677), (13252,0,2,2887), (13307,0,3,647), (13650,0,6,373), (13813,0,1,1733), (13936,0,5,1667), (14022,0,2,569), (14882,1,6402,38821847155290960922), (14934,0,6,5387), (15272,0,3,4007), (15535,0,3,3617), (15756,0,2,3251), (16255,0,1,1579)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover11 : cover 180225 16384 rules row11 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid11 : row11.all (validRowT A215895Primes.table 180225) = true := by decide +kernel
theorem seg11 (m : ℕ) (hlo : 180225 ≤ m) (hhi : m < 196609) : Done m := by
  have hj : m-180225 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 180225 16384 rules row11 cover11 valid11 (m-180225) hj
  have he : 180225+(m-180225)=m := by omega
  rwa [he] at h

def row12 : List Row := [(97,0,3,1753), (944,0,1,373), (2227,0,1,1571), (2357,0,4,601), (3838,0,1,929), (3951,0,1,2333), (4293,1,7005,39002061543502283805), (4556,0,2,373), (4735,0,2,571), (4853,0,1,683), (4920,0,1,401), (5076,0,1,1171), (5700,0,1,643), (5942,0,2,1093), (6599,0,2,601), (7221,0,4,577), (7302,0,3,3511), (7353,0,1,1451), (7419,0,1,719), (8051,0,2,397), (8406,0,2,3163), (8648,0,3,509), (8952,0,4,577), (9333,0,2,701), (10156,0,1,641), (10167,0,2,2017), (10565,0,3,757), (11153,0,3,443), (11553,0,5,421), (11992,0,2,467), (12132,0,1,1871), (12795,0,1,1213), (12809,0,2,487), (12983,0,4,3391), (13029,0,2,1657), (13770,0,4,1033), (13775,0,1,2281), (14529,0,5,673), (15354,0,2,1091), (15465,0,4,983), (16316,0,2,2237)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover12 : cover 196609 16384 rules row12 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid12 : row12.all (validRowT A215895Primes.table 196609) = true := by decide +kernel
theorem seg12 (m : ℕ) (hlo : 196609 ≤ m) (hhi : m < 212993) : Done m := by
  have hj : m-196609 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 196609 16384 rules row12 cover12 valid12 (m-196609) hj
  have he : 196609+(m-196609)=m := by omega
  rwa [he] at h

def row13 : List Row := [(60,0,3,2927), (415,0,3,571), (459,0,1,1033), (862,0,3,397), (910,0,1,331), (1611,0,1,937), (2392,0,1,997), (2846,0,2,1223), (3047,0,2,2593), (3099,0,4,2897), (3382,0,6,1433), (3473,0,1,1723), (3679,0,3,4157), (4911,0,1,941), (5438,0,3,3251), (5537,0,2,607), (7015,0,5,2857), (7106,0,1,1223), (8426,0,1,359), (9937,0,1,467), (10311,0,1,653), (10334,0,4,857), (10828,0,4,4567), (10833,0,6,337), (10928,0,1,397), (11445,0,2,521), (11471,0,2,881), (11907,0,2,797), (12269,0,4,2239), (13095,0,1,431), (13524,0,1,2089), (13715,0,6,479), (14019,0,6,2399), (14627,0,4,941), (14991,0,3,2269)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover13 : cover 212993 16384 rules row13 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid13 : row13.all (validRowT A215895Primes.table 212993) = true := by decide +kernel
theorem seg13 (m : ℕ) (hlo : 212993 ≤ m) (hhi : m < 229377) : Done m := by
  have hj : m-212993 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 212993 16384 rules row13 cover13 valid13 (m-212993) hj
  have he : 212993+(m-212993)=m := by omega
  rwa [he] at h

def row14 : List Row := [(292,0,2,1451), (521,0,4,3373), (901,0,1,2003), (1521,0,5,5051), (1821,0,1,1861), (1958,0,2,631), (2167,0,2,1447), (3042,0,1,2593), (3094,0,5,1283), (3867,0,2,397), (4117,0,1,1499), (4333,0,4,1181), (4520,0,1,1733), (4623,0,1,383), (5390,0,4,4481), (5525,0,1,1103), (5910,0,1,2551), (6163,0,2,2851), (6171,0,1,509), (6834,0,1,487), (7208,0,1,337), (7704,1,8340,40407765358452218923), (8001,0,2,983), (8547,0,1,2287), (9108,0,3,1787), (10629,0,2,1997), (11597,0,1,1913), (11721,1,7026,40263579810259872813), (11886,0,5,487), (12062,0,1,1487), (12491,0,2,3491), (13734,0,2,1453), (14009,0,5,2099), (14196,0,1,719), (14267,0,1,701), (14436,0,2,1229), (14469,0,1,1217), (14886,0,3,1117), (14911,0,2,2591), (15279,0,1,2081), (16350,0,2,1783)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover14 : cover 229377 16384 rules row14 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid14 : row14.all (validRowT A215895Primes.table 229377) = true := by decide +kernel
theorem seg14 (m : ℕ) (hlo : 229377 ≤ m) (hhi : m < 245761) : Done m := by
  have hj : m-229377 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 229377 16384 rules row14 cover14 valid14 (m-229377) hj
  have he : 229377+(m-229377)=m := by omega
  rwa [he] at h

def row15 : List Row := [(20,0,1,1831), (1175,0,4,383), (1237,0,4,541), (1634,0,2,2383), (2030,0,2,1151), (2344,0,3,461), (2964,0,2,503), (3701,0,3,4253), (4399,1,6121,40335778184752620595), (4817,0,2,569), (4962,0,1,443), (4988,0,1,1783), (5103,0,1,587), (5215,0,3,523), (6275,0,1,653), (6279,0,4,613), (6346,0,1,1867), (6689,0,4,5501), (6825,0,1,1373), (6983,0,3,353), (7573,0,1,769), (7706,0,4,3727), (8194,0,3,3583), (8350,0,3,379), (8355,0,1,1229), (8394,1,723,39362631169292229693), (8655,0,6,5387), (9796,0,2,607), (11065,0,5,2543), (11215,0,4,4673), (11395,0,3,577), (11592,0,3,2621), (11611,0,5,607), (12138,0,2,601), (12464,0,1,571), (13595,0,1,467), (13668,0,5,1759), (13969,0,2,631), (14950,0,1,1949), (15519,0,2,3613), (15680,0,2,1327), (16003,0,2,1019)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover15 : cover 245761 16384 rules row15 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid15 : row15.all (validRowT A215895Primes.table 245761) = true := by decide +kernel
theorem seg15 (m : ℕ) (hlo : 245761 ≤ m) (hhi : m < 262145) : Done m := by
  have hj : m-245761 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 245761 16384 rules row15 cover15 valid15 (m-245761) hj
  have he : 245761+(m-245761)=m := by omega
  rwa [he] at h

def row16 : List Row := [(807,0,4,1877), (1639,0,2,613), (1761,0,5,1933), (2592,0,2,3923), (2783,0,1,839), (2865,0,2,613), (3030,0,1,1657), (3326,1,5492,40588103038082851902), (3909,0,2,1789), (3989,0,3,1039), (4031,0,3,3413), (4594,0,3,3331), (5021,0,3,977), (5296,0,3,883), (6362,0,1,1949), (7122,0,3,503), (7975,0,1,1291), (8217,0,1,1783), (8606,0,2,761), (9153,0,2,691), (10003,0,1,2549), (10088,0,6,2939), (10411,1,1320,40155616702099504202), (11092,0,1,2311), (11433,1,442,39939373542676784205), (12082,0,1,1609), (12541,0,5,4451), (13050,0,4,379), (14032,0,2,337), (14118,0,1,787), (14235,0,3,3461), (14272,0,1,443), (14818,0,1,1423), (14916,0,1,1303), (15598,0,5,2029), (15767,0,1,1009), (15954,0,5,4271), (16001,0,3,4549), (16298,0,1,1453)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover16 : cover 262145 16384 rules row16 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid16 : row16.all (validRowT A215895Primes.table 262145) = true := by decide +kernel
theorem seg16 (m : ℕ) (hlo : 262145 ≤ m) (hhi : m < 278529) : Done m := by
  have hj : m-262145 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 262145 16384 rules row16 cover16 valid16 (m-262145) hj
  have he : 262145+(m-262145)=m := by omega
  rwa [he] at h

def row17 : List Row := [(54,0,1,1061), (116,0,1,503), (282,0,1,383), (486,0,3,2011), (854,0,4,3907), (1133,0,1,739), (1188,0,3,421), (1572,0,1,1487), (1682,0,4,431), (1869,0,1,349), (2488,0,3,859), (2607,0,3,4793), (2719,0,6,4049), (2800,0,1,353), (2833,0,1,2843), (3225,0,1,1187), (3619,0,2,2141), (3637,0,1,503), (3717,0,1,317), (4120,0,4,5791), (4494,0,1,433), (4785,0,1,1237), (4806,0,2,587), (5631,0,2,2153), (6457,0,1,929), (6468,0,1,1129), (6577,0,2,641), (6687,0,3,2843), (6710,0,1,1277), (7014,0,2,547), (7381,0,3,1693), (7711,0,2,1061), (7849,0,1,421), (8312,0,6,947), (9099,0,4,1543), (9328,0,3,1373), (9445,1,6390,41020659846015491150), (9536,0,2,1187), (9807,0,2,2789), (9851,0,1,1567), (10555,0,5,1367), (10680,0,1,701), (11156,0,3,359), (12056,0,4,5179), (14091,0,4,317), (14245,0,2,2287), (14691,0,1,1439), (15160,0,1,347), (15362,0,1,1459)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover17 : cover 278529 16384 rules row17 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid17 : row17.all (validRowT A215895Primes.table 278529) = true := by decide +kernel
theorem seg17 (m : ℕ) (hlo : 278529 ≤ m) (hhi : m < 294913) : Done m := by
  have hj : m-278529 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 278529 16384 rules row17 cover17 valid17 (m-278529) hj
  have he : 278529+(m-278529)=m := by omega
  rwa [he] at h

def row18 : List Row := [(1,0,6,601), (287,0,1,673), (534,0,1,367), (2961,0,1,1087), (3152,0,1,431), (3352,0,1,661), (3869,0,1,1867), (3944,0,5,1301), (3962,1,6666,41272966995465356379), (5197,0,1,1009), (5858,0,2,2251), (5981,0,1,2213), (6183,0,3,1289), (6679,0,1,1213), (7320,0,1,2273), (7779,0,1,811), (8427,0,1,1741), (9010,0,4,1201), (9264,0,4,5639), (9352,0,2,683), (9586,0,1,2803), (10011,0,2,2617), (10081,0,3,2657), (10458,0,4,613), (10694,0,2,3853), (11079,0,3,2089), (11567,0,3,1303), (11864,0,3,1091), (12139,0,2,3259), (13323,0,3,4547), (13569,0,1,397), (14108,0,2,1553), (14526,0,4,1823), (14602,0,2,541), (14994,0,3,571), (15065,0,5,2539), (16260,0,1,1697), (16281,0,1,617), (16310,0,3,491), (16351,0,2,1063)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover18 : cover 294913 16384 rules row18 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid18 : row18.all (validRowT A215895Primes.table 294913) = true := by decide +kernel
theorem seg18 (m : ℕ) (hlo : 294913 ≤ m) (hhi : m < 311297) : Done m := by
  have hj : m-294913 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 294913 16384 rules row18 cover18 valid18 (m-294913) hj
  have he : 294913+(m-294913)=m := by omega
  rwa [he] at h

def row19 : List Row := [(964,0,1,2099), (1070,0,2,457), (1174,0,1,2609), (1320,0,3,4229), (1416,0,2,383), (1510,0,1,661), (2588,0,5,3371), (3113,0,3,863), (3754,0,1,1699), (3758,0,5,967), (3798,0,2,1229), (4133,0,3,349), (4313,0,1,2683), (4357,0,1,733), (4664,0,3,3251), (4885,0,1,331), (4950,0,1,419), (5259,0,4,3853), (5272,0,1,1093), (5743,0,3,521), (7872,0,3,1123), (7934,0,1,1559), (8308,0,4,1039), (8592,0,1,797), (9504,0,4,911), (9650,0,1,1201), (9676,0,2,4013), (9757,0,3,317), (10274,0,1,353), (10809,0,4,953), (10891,0,1,317), (10901,0,3,1931), (11304,0,4,349), (11894,0,5,683), (12739,0,3,997), (13361,0,4,1013), (13907,0,1,3067), (14345,0,2,1571), (14554,0,3,733), (14787,0,2,1871), (14869,0,2,353), (15048,0,1,1831), (15957,0,2,4229), (16270,0,4,557), (16342,0,2,1009)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover19 : cover 311297 16384 rules row19 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid19 : row19.all (validRowT A215895Primes.table 311297) = true := by decide +kernel
theorem seg19 (m : ℕ) (hlo : 311297 ≤ m) (hhi : m < 327681) : Done m := by
  have hj : m-311297 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 311297 16384 rules row19 cover19 valid19 (m-311297) hj
  have he : 311297+(m-311297)=m := by omega
  rwa [he] at h

def row20 : List Row := [(156,1,5599,41957778159189562472), (179,0,1,1429), (266,0,2,587), (526,0,4,347), (1043,0,2,2161), (1516,0,2,883), (1817,0,1,2129), (2753,0,2,337), (2983,0,1,659), (3401,0,2,877), (3694,0,2,719), (3824,0,3,4001), (3848,0,6,1783), (3900,0,6,1367), (4285,0,1,1103), (4326,0,3,461), (5382,0,1,331), (6833,0,2,331), (6939,0,1,661), (7615,0,1,691), (7707,0,3,1973), (7912,0,1,1151), (8083,0,1,911), (8484,0,2,587), (8523,0,1,2297), (9093,0,2,4409), (9323,0,1,619), (9477,0,3,983), (9973,0,3,2999), (10233,0,6,1237), (10364,0,5,3833), (10767,1,39876,47976997999828016184), (10985,0,2,443), (11524,0,3,5279), (11750,0,5,3701), (11905,0,3,359), (12059,0,1,1657), (12139,0,3,2003), (12249,0,2,607), (12283,0,3,521), (13203,0,1,1367), (13609,0,1,599), (14306,0,1,463), (15101,0,2,4051), (16029,0,5,379), (16091,0,1,2719), (16206,0,1,701)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover20 : cover 327681 16384 rules row20 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid20 : row20.all (validRowT A215895Primes.table 327681) = true := by decide +kernel
theorem seg20 (m : ℕ) (hlo : 327681 ≤ m) (hhi : m < 344065) : Done m := by
  have hj : m-327681 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 327681 16384 rules row20 cover20 valid20 (m-327681) hj
  have he : 327681+(m-327681)=m := by omega
  rwa [he] at h

def row21 : List Row := [(284,0,1,1123), (353,0,1,2953), (574,0,1,443), (1031,0,3,3877), (1163,0,1,463), (1489,0,2,2053), (1533,0,3,4363), (1541,1,9171,43327312422347416684), (1593,0,3,1291), (1702,1,3836,42138115744293158005), (2000,0,2,1571), (2191,0,2,1321), (2377,0,4,613), (2620,0,1,467), (2880,0,2,2393), (3456,0,3,751), (3742,0,2,317), (4635,0,2,487), (4756,0,3,521), (4830,0,6,1549), (5009,0,2,1823), (5420,0,3,2557), (6140,0,1,2731), (6389,0,2,2069), (6576,0,1,2063), (6637,0,1,1193), (6762,0,1,857), (7115,0,2,751), (7313,0,3,739), (9314,0,4,457), (9359,0,1,2689), (9733,0,1,491), (9770,0,2,1997), (9772,0,3,587), (10025,0,1,2663), (10550,1,162,41705664644204721280), (10619,0,5,349), (11910,0,2,1091), (11998,0,2,433), (12097,0,2,2551), (12736,0,3,1433), (12786,1,4576,42426522153982862458), (14000,0,1,2557), (14172,0,2,379), (14423,0,2,2129), (14837,0,1,937), (15071,0,3,4229), (16053,0,5,389), (16376,0,2,617)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover21 : cover 344065 16384 rules row21 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid21 : row21.all (validRowT A215895Primes.table 344065) = true := by decide +kernel
theorem seg21 (m : ℕ) (hlo : 344065 ≤ m) (hhi : m < 360449) : Done m := by
  have hj : m-344065 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 344065 16384 rules row21 cover21 valid21 (m-344065) hj
  have he : 344065+(m-344065)=m := by omega
  rwa [he] at h

def row22 : List Row := [(557,0,5,4871), (663,0,2,359), (767,1,9730,43651958718129720438), (934,0,1,2377), (1734,0,1,911), (2148,0,2,3089), (2192,0,1,823), (2659,0,1,887), (2780,0,3,587), (2923,0,2,421), (2988,0,3,3209), (3435,0,3,1709), (3781,1,1331,42174250197604123785), (4154,0,1,383), (4337,0,4,1901), (4414,0,6,1579), (5202,0,1,1637), (5811,0,2,2609), (5855,0,3,1549), (5878,0,2,659), (5900,0,1,613), (6219,0,1,1543), (6258,0,2,1669), (6695,0,1,1399), (7308,0,1,1741), (7972,0,4,6353), (8803,0,3,1493), (8851,0,3,751), (10728,0,5,881), (11590,0,4,1489), (12521,0,1,1427), (14099,1,10371,44012440279687853179), (14274,0,3,1667), (14469,0,2,337), (14656,0,5,431), (15579,0,1,929), (15590,0,2,1531), (15751,0,2,991), (15826,0,1,347), (16265,0,1,1187)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover22 : cover 360449 16384 rules row22 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid22 : row22.all (validRowT A215895Primes.table 360449) = true := by decide +kernel
theorem seg22 (m : ℕ) (hlo : 360449 ≤ m) (hhi : m < 376833) : Done m := by
  have hj : m-360449 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 360449 16384 rules row22 cover22 valid22 (m-360449) hj
  have he : 360449+(m-360449)=m := by omega
  rwa [he] at h

def row23 : List Row := [(945,0,3,1783), (1303,0,2,3517), (1990,0,4,1307), (2027,0,4,709), (2044,0,3,601), (2577,0,5,5477), (2650,0,5,1153), (3041,0,3,1091), (3045,0,2,433), (3173,0,1,563), (3452,0,1,1123), (4124,0,2,2447), (4559,0,2,733), (4783,0,4,1031), (4787,0,5,3119), (5268,0,1,317), (5866,0,1,2851), (5953,0,3,4423), (6020,0,1,881), (6283,0,4,983), (6759,0,2,829), (6789,0,1,1061), (7281,0,4,4493), (7395,0,1,409), (7720,0,6,1291), (8266,0,3,2903), (8464,0,1,347), (8901,0,1,421), (9117,0,2,2293), (9320,0,1,1997), (9338,0,1,2999), (9480,0,2,1319), (9606,0,5,5851), (9866,0,4,1109), (10375,0,5,347), (10466,0,1,3361), (11014,0,1,811), (11599,0,3,439), (11714,0,1,1847), (11850,1,7969,43940400415342060687), (12153,0,4,5179), (13742,0,2,3767), (15204,1,2202,43255518865962347671), (15421,0,3,1487), (15689,0,1,3061), (15744,0,4,997), (15952,0,1,673), (16059,0,1,541)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover23 : cover 376833 16384 rules row23 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid23 : row23.all (validRowT A215895Primes.table 376833) = true := by decide +kernel
theorem seg23 (m : ℕ) (hlo : 376833 ≤ m) (hhi : m < 393217) : Done m := by
  have hj : m-376833 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 376833 16384 rules row23 cover23 valid23 (m-376833) hj
  have he : 376833+(m-376833)=m := by omega
  rwa [he] at h

def row24 : List Row := [(840,0,3,1091), (1760,0,1,773), (2062,0,5,2833), (2252,0,3,4177), (3058,0,5,3491), (4118,0,1,433), (4870,0,1,947), (5593,0,2,1933), (6050,0,1,1187), (6092,0,2,401), (6341,0,3,1063), (6572,0,3,941), (7059,0,1,2207), (7181,0,1,1459), (7280,0,1,3331), (7433,0,2,823), (7565,1,96,42895178170808732834), (7852,0,4,1627), (8871,0,5,401), (9222,0,3,3463), (9240,0,2,937), (9537,0,2,3089), (9721,0,2,3559), (10525,0,1,613), (11499,0,1,947), (11528,0,5,977), (11944,0,1,2459), (12155,1,1728,43471920518322779301), (12329,0,2,4759), (12628,0,1,2309), (12648,1,50,43147520556182883498), (12743,0,1,1601), (12856,0,1,379), (13029,0,1,431), (13627,0,6,991), (13655,0,1,1409), (13736,0,3,479), (13827,0,3,631), (14091,0,3,1373), (14528,0,4,6473), (14557,0,1,1609), (15332,0,2,1693), (16211,0,4,6571)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover24 : cover 393217 16384 rules row24 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid24 : row24.all (validRowT A215895Primes.table 393217) = true := by decide +kernel
theorem seg24 (m : ℕ) (hlo : 393217 ≤ m) (hhi : m < 409601) : Done m := by
  have hj : m-393217 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 393217 16384 rules row24 cover24 valid24 (m-393217) hj
  have he : 393217+(m-393217)=m := by omega
  rwa [he] at h

def row25 : List Row := [(880,0,1,1373), (1319,0,4,1487), (2050,0,2,337), (2063,0,1,953), (2833,0,2,379), (3134,0,2,769), (4450,0,2,3929), (4637,0,5,6011), (5654,0,2,1423), (5697,0,1,2081), (5825,0,3,5107), (5858,0,1,577), (6027,0,3,2999), (6207,0,1,1451), (6644,0,3,719), (7110,0,3,1451), (7167,0,2,389), (7231,0,1,547), (7505,0,3,1289), (7600,0,4,317), (9158,0,1,367), (13074,0,3,1531), (13456,0,2,1249), (14325,0,1,1091), (14717,0,3,349), (14832,0,1,3433), (15125,0,2,1481), (16290,0,2,4733)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover25 : cover 409601 16384 rules row25 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid25 : row25.all (validRowT A215895Primes.table 409601) = true := by decide +kernel
theorem seg25 (m : ℕ) (hlo : 409601 ≤ m) (hhi : m < 425985) : Done m := by
  have hj : m-409601 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 409601 16384 rules row25 cover25 valid25 (m-409601) hj
  have he : 409601+(m-409601)=m := by omega
  rwa [he] at h

def row26 : List Row := [(754,0,2,863), (1076,0,1,2089), (1304,0,2,409), (1854,0,3,599), (2293,0,2,761), (2634,0,1,2239), (2755,0,3,2267), (3015,0,4,4561), (3133,0,3,2393), (3294,0,4,2791), (3393,0,3,701), (4409,0,1,491), (7085,0,1,881), (7225,0,1,2707), (7974,0,4,503), (8068,0,2,619), (8361,0,1,499), (8493,0,1,827), (8850,0,2,503), (8982,0,4,5531), (9477,0,1,2963), (9481,0,4,1069), (9494,0,2,941), (10184,0,5,7417), (10218,0,1,2281), (10774,0,1,1663), (11281,0,1,2593), (11544,0,2,3511), (12154,0,1,383), (12241,0,1,3593), (13749,0,2,2423), (14360,0,2,2551), (14416,0,1,2971), (15306,0,1,1399), (15654,0,1,587), (15742,0,1,421), (16099,0,2,349)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover26 : cover 425985 16384 rules row26 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid26 : row26.all (validRowT A215895Primes.table 425985) = true := by decide +kernel
theorem seg26 (m : ℕ) (hlo : 425985 ≤ m) (hhi : m < 442369) : Done m := by
  have hj : m-425985 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 425985 16384 rules row26 cover26 valid26 (m-425985) hj
  have he : 425985+(m-425985)=m := by omega
  rwa [he] at h

def row27 : List Row := [(786,0,1,577), (1189,0,2,4217), (1925,0,5,877), (2156,0,4,409), (2526,0,2,503), (2916,0,2,409), (3212,0,6,2207), (3701,0,1,1063), (3971,0,3,3529), (4327,0,3,1483), (4811,0,3,419), (5122,0,4,6173), (5188,0,1,467), (5802,0,3,317), (5809,1,3773,44697427597418947777), (6088,0,1,1021), (6582,0,3,683), (6644,0,4,353), (7018,0,2,1723), (7891,0,1,557), (7938,0,4,1951), (8493,0,2,359), (8658,0,1,433), (9542,0,2,643), (10323,0,3,1471), (10439,0,5,521), (10824,0,1,1031), (10829,0,3,1289), (10850,0,6,1151), (11766,0,2,4657), (13515,0,3,3541), (13680,0,1,1567), (13942,0,1,439), (14124,0,2,877), (14161,0,1,1553), (14217,0,2,809), (15224,0,1,811), (15372,0,3,757), (15385,0,1,397), (15548,0,1,2063), (15643,0,3,761), (15983,0,4,383), (16287,0,2,2243)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover27 : cover 442369 16384 rules row27 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid27 : row27.all (validRowT A215895Primes.table 442369) = true := by decide +kernel
theorem seg27 (m : ℕ) (hlo : 442369 ≤ m) (hhi : m < 458753) : Done m := by
  have hj : m-442369 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 442369 16384 rules row27 cover27 valid27 (m-442369) hj
  have he : 442369+(m-442369)=m := by omega
  rwa [he] at h

def row28 : List Row := [(88,0,2,1627), (330,0,2,823), (722,0,2,4259), (893,1,946,44517266063154889932), (1045,0,6,1277), (1162,0,2,3671), (1590,0,1,653), (2321,0,2,1543), (2376,0,2,997), (2444,0,2,487), (2870,0,1,941), (3090,0,3,5087), (3629,0,1,3467), (3915,0,6,2251), (4638,0,3,2753), (5040,0,1,2609), (5660,0,1,347), (6687,0,1,2969), (7347,0,6,347), (8615,0,1,739), (8667,0,2,1181), (9317,0,3,5573), (9495,0,4,859), (9577,0,3,439), (9635,1,7293,46283205020028896454), (10153,1,16091,47508923162093214909), (10350,0,3,3167), (10592,0,4,739), (11398,0,2,1871), (11414,0,3,4483), (11457,0,1,389), (11671,0,1,2113), (12220,0,3,547), (12586,0,3,359), (12685,0,3,701), (12958,0,2,1931), (13217,0,2,797), (14060,0,1,3301), (14933,0,1,2861), (15389,0,3,5903), (15960,1,7548,46643598603476931787)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover28 : cover 458753 16384 rules row28 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid28 : row28.all (validRowT A215895Primes.table 458753) = true := by decide +kernel
theorem seg28 (m : ℕ) (hlo : 458753 ≤ m) (hhi : m < 475137) : Done m := by
  have hj : m-458753 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 458753 16384 rules row28 cover28 valid28 (m-458753) hj
  have he : 458753+(m-458753)=m := by omega
  rwa [he] at h

def row29 : List Row := [(239,0,1,829), (588,0,2,467), (622,0,2,3389), (1040,0,1,2753), (1688,0,6,6991), (1751,0,2,2039), (2125,0,1,2531), (2184,0,1,653), (2234,0,2,1753), (2351,0,4,3613), (2609,0,3,2341), (2967,0,1,359), (3294,0,2,1559), (3396,0,1,3221), (3471,0,3,3023), (4126,0,2,1297), (4802,0,3,401), (4933,0,4,631), (5725,0,2,467), (5788,0,2,2423), (6418,0,1,587), (6539,0,2,2063), (7200,0,3,2927), (7915,0,1,1367), (7969,0,2,5351), (8076,0,1,821), (8443,0,2,1583), (8747,0,3,5737), (8784,0,1,3733), (8830,0,5,2347), (9259,0,2,607), (10463,0,1,641), (10700,0,2,1033), (10881,0,3,823), (11085,0,1,1453), (11380,0,4,487), (11501,0,5,947), (11635,0,3,881), (11716,0,5,3319), (12281,0,3,337), (12304,0,1,607), (12372,0,1,449), (12377,0,2,443), (12537,0,6,379), (12762,0,2,757), (12821,0,1,449), (13824,0,1,2801), (14119,0,1,809), (14257,0,2,617), (14339,0,5,1907), (15193,0,1,1979), (16381,0,2,3557)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover29 : cover 475137 16384 rules row29 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid29 : row29.all (validRowT A215895Primes.table 475137) = true := by decide +kernel
theorem seg29 (m : ℕ) (hlo : 475137 ≤ m) (hhi : m < 491521) : Done m := by
  have hj : m-475137 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 475137 16384 rules row29 cover29 valid29 (m-475137) hj
  have he : 475137+(m-475137)=m := by omega
  rwa [he] at h

def row30 : List Row := [(616,0,1,1109), (646,0,4,937), (850,0,1,1031), (865,0,2,2647), (1052,1,4975,46607781007267898586), (1507,0,1,433), (2508,0,2,1429), (2698,0,2,3607), (3278,1,1564,45634669176154424548), (3455,0,5,2909), (3626,0,5,433), (3637,0,5,7603), (4104,0,1,2269), (4551,0,1,1933), (4731,0,6,4013), (4741,0,2,1627), (5030,0,2,571), (5111,0,3,3917), (5838,1,21894,48373966512163448004), (5877,0,3,2029), (6050,0,2,1427), (6161,0,1,1109), (6964,0,3,2621), (7799,0,2,349), (8308,0,3,463), (8499,0,2,479), (8730,0,5,1237), (8847,0,1,647), (9263,0,3,2917), (9512,0,3,6491), (9716,0,1,1697), (9801,1,5542,46968245010999725281), (9835,0,2,2039), (10139,1,62403,53023000989710498950), (10249,1,4027,46860070607498173671), (10464,0,5,367), (10623,0,2,1409), (11122,1,1667,46103184360818033900), (11150,0,2,2141), (11887,0,3,3923), (12169,0,2,3011), (12793,0,1,1609), (13010,0,1,467), (14132,1,3081,46571822664959601899), (14721,0,3,5347), (15550,0,2,1289), (15771,0,2,947), (16316,0,3,1423)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover30 : cover 491521 16384 rules row30 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid30 : row30.all (validRowT A215895Primes.table 491521) = true := by decide +kernel
theorem seg30 (m : ℕ) (hlo : 491521 ≤ m) (hhi : m < 507905) : Done m := by
  have hj : m-491521 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 491521 16384 rules row30 cover30 valid30 (m-491521) hj
  have he : 491521+(m-491521)=m := by omega
  rwa [he] at h

def row31 : List Row := [(744,0,1,1531), (931,0,1,881), (1279,0,4,991), (1362,0,2,3229), (1657,1,5241,47112553790452462825), (1934,0,1,1087), (3604,0,1,1153), (3853,0,1,1423), (3918,0,1,761), (4010,0,3,2143), (4259,0,4,7349), (4321,0,2,3533), (4352,0,2,4423), (4678,0,1,653), (5645,0,4,1117), (5946,0,5,1753), (6464,0,4,4391), (6675,1,461,46247510758297949437), (7637,0,1,757), (8026,0,1,1861), (8806,0,3,967), (8906,0,3,1117), (9082,0,3,569), (10016,0,2,3547), (10111,0,4,347), (11185,0,2,727), (11688,0,1,3259), (11794,0,2,5261), (12498,0,2,1427), (12733,0,4,5437), (12967,0,5,6691), (13902,0,1,787), (13983,0,3,439), (14446,0,4,2371), (14522,0,3,3527), (14544,0,3,1277), (15138,0,4,911), (15384,0,1,3527), (15447,0,1,1033), (15780,0,3,3433), (16216,0,5,4973)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover31 : cover 507905 16384 rules row31 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid31 : row31.all (validRowT A215895Primes.table 507905) = true := by decide +kernel
theorem seg31 (m : ℕ) (hlo : 507905 ≤ m) (hhi : m < 524289) : Done m := by
  have hj : m-507905 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 507905 16384 rules row31 cover31 valid31 (m-507905) hj
  have he : 507905+(m-507905)=m := by omega
  rwa [he] at h

def row32 : List Row := [(301,0,3,1987), (574,0,6,349), (617,0,1,811), (943,0,4,1013), (1262,0,1,3923), (1288,0,2,1997), (1384,0,1,439), (1406,0,6,1367), (1827,0,3,701), (1923,0,3,6229), (2047,0,1,317), (2417,0,1,3347), (2620,0,3,2251), (2682,0,1,661), (3148,0,1,487), (3213,0,1,1279), (3774,0,2,2557), (4486,1,232,46896328326492224784), (5069,0,1,3727), (5106,0,3,3539), (7196,0,4,883), (7737,0,3,571), (8534,0,1,977), (8672,0,3,947), (8842,0,1,761), (9127,0,1,1153), (9439,0,4,541), (9561,0,6,6709), (9637,0,1,421), (9660,0,6,3793), (10965,0,3,4201), (11056,0,1,1061), (11257,0,1,431), (11922,0,2,5527), (11936,0,1,661), (12087,0,1,409), (12746,0,5,1279), (12882,0,2,4721), (12973,0,1,349), (13131,0,3,1061), (14276,0,5,5851), (14440,0,1,1471), (14947,0,2,2687), (14962,0,1,383), (16145,0,2,1291)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover32 : cover 524289 16384 rules row32 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid32 : row32.all (validRowT A215895Primes.table 524289) = true := by decide +kernel
theorem seg32 (m : ℕ) (hlo : 524289 ≤ m) (hhi : m < 540673) : Done m := by
  have hj : m-524289 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 524289 16384 rules row32 cover32 valid32 (m-524289) hj
  have he : 524289+(m-524289)=m := by omega
  rwa [he] at h

def row33 : List Row := [(843,0,3,4787), (1027,0,2,3259), (1588,0,5,2903), (1742,0,2,389), (1921,0,2,2027), (3050,0,1,2111), (3222,1,18986,48770441686603418861), (3627,0,1,397), (3858,0,3,727), (5276,0,2,1433), (5899,0,6,709), (6333,0,2,953), (6549,0,6,8747), (6758,0,3,5711), (7065,0,6,1873), (7355,0,5,4729), (7407,0,2,401), (7780,0,3,4111), (8045,0,3,4621), (8510,0,1,1129), (9050,0,2,439), (9376,0,1,419), (9750,0,2,1889), (10064,0,2,5231), (10190,0,2,443), (10926,0,2,919), (11118,0,2,1451), (11377,0,3,3793), (11976,0,1,373), (12114,0,5,743), (12137,0,1,3463), (12451,0,5,617), (12847,0,1,2671), (13548,0,5,2267), (13549,0,1,487), (13691,0,5,7541), (15168,0,5,449), (15608,0,3,3413)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover33 : cover 540673 16384 rules row33 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid33 : row33.all (validRowT A215895Primes.table 540673) = true := by decide +kernel
theorem seg33 (m : ℕ) (hlo : 540673 ≤ m) (hhi : m < 557057) : Done m := by
  have hj : m-540673 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 540673 16384 rules row33 cover33 valid33 (m-540673) hj
  have he : 540673+(m-540673)=m := by omega
  rwa [he] at h

def row34 : List Row := [(438,0,6,491), (509,0,4,1129), (960,0,3,2551), (1330,0,2,397), (1572,0,5,8501), (2290,0,3,5227), (2323,0,3,1231), (2664,0,2,1571), (2968,0,4,1709), (3093,0,3,2003), (3189,0,2,1039), (3423,1,6767,47941568206291373338), (3712,0,2,397), (4570,0,1,401), (4647,0,5,739), (4960,0,1,577), (4975,0,2,839), (5828,0,2,3923), (6680,0,1,379), (6855,0,1,743), (7373,0,1,3067), (7747,0,1,1699), (8079,0,2,397), (8153,0,2,2477), (8241,0,2,5791), (8418,0,2,499), (8989,0,6,4283), (9003,0,1,1601), (10565,0,1,2113), (10675,0,1,3863), (10680,0,2,691), (11124,0,1,1319), (11230,0,2,457), (11724,0,3,5479), (13264,0,4,367), (13271,0,2,2963), (13700,0,2,2837), (13994,0,3,941), (14369,0,1,563), (14475,0,2,2557), (14844,0,1,461), (14896,0,1,587), (15178,0,2,593), (15344,0,2,1831), (15986,0,1,431), (16085,0,1,3613), (16230,0,2,1493), (16241,1,6874,48013713812853671200), (16345,0,1,1453)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover34 : cover 557057 16384 rules row34 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid34 : row34.all (validRowT A215895Primes.table 557057) = true := by decide +kernel
theorem seg34 (m : ℕ) (hlo : 557057 ≤ m) (hhi : m < 573441) : Done m := by
  have hj : m-557057 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 557057 16384 rules row34 cover34 valid34 (m-557057) hj
  have he : 557057+(m-557057)=m := by omega
  rwa [he] at h

def row35 : List Row := [(262,0,2,1459), (338,0,1,4019), (1017,0,2,3511), (1155,0,1,337), (1549,0,2,577), (2530,0,1,2531), (2706,0,1,347), (2941,0,2,991), (2959,0,1,2287), (3036,0,3,2677), (3495,0,1,367), (4266,0,5,409), (5086,0,2,2591), (6136,0,2,2273), (6455,0,4,673), (6693,0,1,3511), (7122,0,4,1427), (8034,0,3,769), (8104,0,3,773), (8327,0,5,5701), (8650,0,2,353), (8661,0,1,797), (9251,0,2,3767), (9732,0,3,5813), (10208,0,1,1019), (11247,0,2,593), (11341,0,1,2441), (11473,0,1,1579), (11984,0,2,541), (12097,0,3,4129), (12111,0,2,757), (12119,1,15942,48878756887899127070), (12560,0,1,1361), (13132,0,1,1999), (13601,1,2793,47869581058462258469), (14056,0,1,1709), (14227,0,5,2633), (14536,0,3,1367), (15030,0,3,1871)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover35 : cover 573441 16384 rules row35 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid35 : row35.all (validRowT A215895Primes.table 573441) = true := by decide +kernel
theorem seg35 (m : ℕ) (hlo : 573441 ≤ m) (hhi : m < 589825) : Done m := by
  have hj : m-573441 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 573441 16384 rules row35 cover35 valid35 (m-573441) hj
  have he : 573441+(m-573441)=m := by omega
  rwa [he] at h

def row36 : List Row := [(3,0,3,601), (358,0,4,443), (1480,0,5,8933), (1576,1,18887,49275196817552147741), (1610,0,1,823), (1671,0,4,881), (1694,0,2,2897), (1814,0,2,1231), (2408,0,2,1201), (2596,0,1,3779), (2640,0,5,2069), (2936,0,3,2029), (3955,0,1,617), (4150,0,2,379), (4730,0,2,523), (4800,0,1,1087), (4876,0,3,577), (5009,0,4,1699), (5698,0,1,499), (5745,0,3,2707), (5818,0,4,6173), (5918,0,1,827), (5957,0,5,4457), (6291,0,1,3643), (6478,0,3,617), (7032,0,1,457), (7759,0,3,449), (8063,0,1,1949), (8298,0,1,2689), (8771,0,4,6389), (8800,0,3,2767), (8825,0,1,907), (9166,0,5,691), (9218,0,1,911), (9371,0,2,641), (9408,0,1,883), (10035,0,1,3739), (10357,0,5,401), (10401,0,1,3637), (10687,0,2,751), (10780,0,2,701), (11465,0,1,1427), (11763,0,2,347), (12704,0,1,401), (12881,0,4,1319), (13012,0,2,503), (14134,1,24630,50176092776492897564), (14556,0,1,1229), (14600,0,4,1049), (15183,0,3,383), (16085,0,3,1163), (16202,0,2,397)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover36 : cover 589825 16384 rules row36 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid36 : row36.all (validRowT A215895Primes.table 589825) = true := by decide +kernel
theorem seg36 (m : ℕ) (hlo : 589825 ≤ m) (hhi : m < 606209) : Done m := by
  have hj : m-589825 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 589825 16384 rules row36 cover36 valid36 (m-589825) hj
  have he : 589825+(m-589825)=m := by omega
  rwa [he] at h

def row37 : List Row := [(350,0,4,467), (441,0,6,1009), (1043,0,6,7879), (1403,0,3,647), (2113,0,4,2357), (2542,0,1,541), (2573,0,3,1543), (3019,0,2,1409), (3151,0,1,941), (3639,0,1,2617), (4784,0,3,881), (5275,0,2,1109), (6386,0,1,439), (6799,0,1,479), (6975,0,3,5557), (7896,0,2,1753), (8102,0,4,8179), (8135,0,3,5581), (8185,0,5,547), (8229,0,2,4019), (8273,0,1,4231), (9370,0,3,463), (10836,0,1,487), (10907,0,3,491), (10998,0,1,2857), (11089,0,1,509), (11372,0,1,547), (11757,0,1,919), (11791,0,6,2579), (12453,0,2,2399), (12622,0,1,2063), (12810,0,3,3461), (13099,0,2,2179), (13133,0,3,2089), (13419,0,5,1801), (13540,0,1,3769), (14661,0,2,727), (15324,0,1,563), (15376,0,5,1409), (15464,0,3,571), (15938,1,6154,48734571357171965233), (16158,0,1,1277)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover37 : cover 606209 16384 rules row37 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid37 : row37.all (validRowT A215895Primes.table 606209) = true := by decide +kernel
theorem seg37 (m : ℕ) (hlo : 606209 ≤ m) (hhi : m < 622593) : Done m := by
  have hj : m-606209 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 606209 16384 rules row37 cover37 valid37 (m-606209) hj
  have he : 606209+(m-606209)=m := by omega
  rwa [he] at h

def row38 : List Row := [(760,0,1,857), (914,0,2,3271), (1013,0,2,1913), (1083,0,3,809), (1930,0,2,433), (2068,0,1,977), (2614,0,1,1759), (2713,0,4,1129), (3173,0,1,2969), (3201,0,2,331), (3602,0,1,1907), (4140,0,5,1367), (4163,0,6,2311), (4228,0,1,757), (4242,0,2,1259), (5659,0,3,2003), (5768,0,3,1373), (6101,0,2,1451), (6369,0,2,3739), (6418,0,1,2801), (6831,0,2,1033), (6964,0,4,809), (7305,0,2,1697), (7630,0,3,3547), (7635,0,2,3037), (7866,0,1,4219), (8328,0,1,3881), (8488,0,1,2591), (8796,0,1,2459), (8826,0,1,1229), (9093,0,4,601), (9277,0,2,4909), (9476,0,1,1217), (9967,0,1,337), (10003,0,1,859), (10076,0,2,769), (10549,0,1,3253), (10908,0,2,5437), (11188,0,1,1997), (12145,0,1,2377), (12497,0,6,10399), (12507,0,2,1579), (13432,0,1,853), (14249,0,2,6007), (14256,0,4,2089), (14304,0,1,2137), (15671,0,2,2377), (15874,0,4,317), (16232,0,2,4129)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover38 : cover 622593 16384 rules row38 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid38 : row38.all (validRowT A215895Primes.table 622593) = true := by decide +kernel
theorem seg38 (m : ℕ) (hlo : 622593 ≤ m) (hhi : m < 638977) : Done m := by
  have hj : m-622593 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 622593 16384 rules row38 cover38 valid38 (m-622593) hj
  have he : 622593+(m-622593)=m := by omega
  rwa [he] at h

def row39 : List Row := [(57,0,1,2137), (385,0,1,877), (1349,0,5,569), (1832,0,1,2347), (1991,0,6,6949), (2651,0,5,839), (2760,0,2,839), (3093,0,3,1487), (3431,0,2,2633), (3817,0,1,4241), (4069,0,1,2207), (4242,0,1,1291), (4773,0,1,937), (4784,0,1,449), (4818,0,4,1733), (4924,0,3,809), (6426,0,3,1049), (6541,0,5,1597), (7061,0,1,389), (7402,0,1,3373), (7904,0,1,557), (8315,1,816,48482387413263045947), (8345,0,5,7193), (8637,0,4,1031), (9390,0,1,467), (9646,0,5,5107), (9840,0,5,4099), (10012,0,1,811), (10241,0,1,2591), (10592,0,1,2399), (11039,0,1,4157), (11270,0,1,809), (11418,0,1,2243), (11556,0,6,4523), (11637,0,2,5189), (12683,0,2,1747), (12778,0,2,4003), (12909,0,2,1721), (12971,0,2,5573), (13628,0,2,331), (14362,0,2,3877), (14604,0,1,3163), (15136,0,3,1811), (15930,0,1,677)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover39 : cover 638977 16384 rules row39 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid39 : row39.all (validRowT A215895Primes.table 638977) = true := by decide +kernel
theorem seg39 (m : ℕ) (hlo : 638977 ≤ m) (hhi : m < 655361) : Done m := by
  have hj : m-638977 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 638977 16384 rules row39 cover39 valid39 (m-638977) hj
  have he : 638977+(m-638977)=m := by omega
  rwa [he] at h

def row40 : List Row := [(1751,0,1,331), (2216,0,1,863), (2476,0,3,1039), (2697,0,1,3631), (2873,0,1,3271), (4507,0,4,1667), (5611,0,6,5099), (6305,0,5,751), (6579,0,1,1259), (6800,0,4,2411), (6998,0,5,3203), (7151,0,1,2861), (7697,0,3,1783), (8196,0,1,827), (8289,0,2,3163), (8571,0,1,389), (8630,0,6,353), (8794,0,4,593), (8948,0,3,1489), (9088,0,4,6563), (9556,0,4,1951), (11409,0,2,859), (11701,0,1,1277), (11860,0,1,2477), (11973,0,2,421), (12751,0,1,937), (13492,0,2,751), (14779,0,3,1619), (15045,0,1,2063), (15515,0,6,5939), (15973,0,6,389), (15991,0,2,607)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover40 : cover 655361 16384 rules row40 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid40 : row40.all (validRowT A215895Primes.table 655361) = true := by decide +kernel
theorem seg40 (m : ℕ) (hlo : 655361 ≤ m) (hhi : m < 671745) : Done m := by
  have hj : m-655361 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 655361 16384 rules row40 cover40 valid40 (m-655361) hj
  have he : 655361+(m-655361)=m := by omega
  rwa [he] at h

def row41 : List Row := [(41,0,3,3517), (282,0,2,419), (525,0,1,509), (663,0,2,2593), (1521,0,2,467), (1603,0,1,941), (1981,0,2,1009), (2735,0,1,3833), (3312,0,1,1097), (4214,0,1,691), (5464,0,4,4967), (5794,0,2,1301), (6249,0,1,577), (6535,0,1,383), (6757,0,3,2287), (7246,0,1,3391), (7586,0,1,491), (7601,0,1,947), (8000,0,4,887), (8187,0,3,1033), (8803,0,1,587), (9214,0,5,3137), (9237,0,1,1279), (9291,0,2,2399), (9577,0,1,3617), (10579,0,2,5851), (10890,0,2,673), (11260,0,4,1873), (11507,0,4,631), (12229,0,1,769), (12398,0,5,659), (13472,0,2,487), (14253,0,2,2851), (14443,0,6,457), (14798,0,3,1409), (15093,0,2,503), (15139,0,3,739), (15357,0,6,457), (15818,0,4,5689), (16364,0,1,1117)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover41 : cover 671745 16384 rules row41 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid41 : row41.all (validRowT A215895Primes.table 671745) = true := by decide +kernel
theorem seg41 (m : ℕ) (hlo : 671745 ≤ m) (hhi : m < 688129) : Done m := by
  have hj : m-671745 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 671745 16384 rules row41 cover41 valid41 (m-671745) hj
  have he : 671745+(m-671745)=m := by omega
  rwa [he] at h

def row42 : List Row := [(18,0,1,487), (999,0,1,1579), (1004,0,2,2269), (1634,0,1,947), (2037,0,3,1223), (2627,0,5,2687), (3274,0,1,2143), (3489,0,3,733), (3666,0,2,5351), (4348,0,3,571), (4706,0,2,743), (5140,0,2,367), (5300,0,1,2621), (5408,0,3,439), (6903,0,2,439), (8450,0,3,883), (9139,0,4,5209), (9335,0,1,827), (10019,0,1,1823), (10195,0,1,3967), (10255,0,3,1373), (10349,0,3,509), (10687,0,1,499), (11761,0,1,977), (12147,0,3,1307), (12569,0,3,1493), (13031,0,4,331), (13291,0,1,1237), (13323,0,2,6163), (13349,0,4,9029), (14357,0,3,347), (15106,0,3,1123), (15600,0,3,1901), (15743,0,1,1217), (15865,0,4,1523), (16212,0,1,337)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover42 : cover 688129 16384 rules row42 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid42 : row42.all (validRowT A215895Primes.table 688129) = true := by decide +kernel
theorem seg42 (m : ℕ) (hlo : 688129 ≤ m) (hhi : m < 704513) : Done m := by
  have hj : m-688129 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 688129 16384 rules row42 cover42 valid42 (m-688129) hj
  have he : 688129+(m-688129)=m := by omega
  rwa [he] at h

def row43 : List Row := [(118,0,4,5807), (119,0,1,1381), (1868,0,1,523), (3000,0,6,4513), (3034,0,2,359), (3095,0,5,8837), (3158,0,1,1543), (3192,0,1,2311), (3363,0,1,967), (3788,0,1,823), (3907,0,3,1289), (4156,0,2,661), (4534,0,1,859), (4578,0,1,1439), (4877,0,2,1459), (5080,0,2,607), (5248,0,2,569), (5267,0,3,439), (5820,0,3,383), (5860,0,1,1213), (7357,0,4,3533), (7510,0,5,2543), (7588,0,2,1549), (8449,0,3,3167), (9066,1,2184,49347500943245739345), (9076,0,2,409), (9398,0,1,1871), (9453,0,3,6857), (10077,0,1,1319), (11096,0,2,3557), (11254,0,5,1429), (11332,0,2,563), (11441,0,2,587), (11551,0,4,631), (11712,0,1,353), (12058,0,2,3467), (12401,0,6,1321), (12520,0,2,5441), (12729,0,1,1787), (12775,0,3,3877), (12867,0,1,751), (13223,0,2,1447), (13285,0,2,3407), (13545,0,3,1559), (13597,0,1,691), (13649,0,4,691), (16369,0,1,617)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover43 : cover 704513 16384 rules row43 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid43 : row43.all (validRowT A215895Primes.table 704513) = true := by decide +kernel
theorem seg43 (m : ℕ) (hlo : 704513 ≤ m) (hhi : m < 720897) : Done m := by
  have hj : m-704513 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 704513 16384 rules row43 cover43 valid43 (m-704513) hj
  have he : 704513+(m-704513)=m := by omega
  rwa [he] at h

def row44 : List Row := [(18,0,6,7103), (102,0,4,4933), (367,0,4,457), (920,0,1,2689), (1262,0,1,379), (1836,0,1,617), (1869,1,8759,50320577624376237391), (2083,0,2,983), (2584,0,1,1439), (2683,0,3,409), (3167,0,6,397), (3450,0,3,347), (3711,0,3,1831), (5180,0,3,2953), (5474,0,6,3391), (5712,0,2,877), (5783,0,1,317), (5977,0,2,523), (6310,0,2,1523), (6453,0,1,601), (7125,0,2,4513), (7169,0,1,1187), (7314,0,1,1021), (7868,0,2,1637), (8045,0,1,337), (8247,0,3,3229), (8315,0,1,349), (8390,0,1,1201), (9041,0,3,6991), (9342,0,3,1759), (9435,0,1,1697), (9677,0,2,3167), (9976,0,1,3347), (10975,0,1,953), (11355,0,1,1381), (12140,0,5,3433), (12228,0,2,4691), (13889,0,3,5749), (13908,0,2,3533), (14615,0,3,2011), (14935,0,1,877), (15012,0,1,653), (15278,0,3,6911), (16118,0,1,881), (16167,0,1,389)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover44 : cover 720897 16384 rules row44 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid44 : row44.all (validRowT A215895Primes.table 720897) = true := by decide +kernel
theorem seg44 (m : ℕ) (hlo : 720897 ≤ m) (hhi : m < 737281) : Done m := by
  have hj : m-720897 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 720897 16384 rules row44 cover44 valid44 (m-720897) hj
  have he : 720897+(m-720897)=m := by omega
  rwa [he] at h

def row45 : List Row := [(14,0,1,2281), (3166,0,2,3463), (3915,0,5,1873), (4172,0,3,1259), (4955,0,3,653), (5675,0,1,2609), (6059,0,4,8219), (6104,0,1,1103), (6720,0,1,541), (7347,0,2,577), (7417,0,3,4139), (8105,0,3,1499), (8127,0,2,2557), (8285,0,1,509), (9349,0,1,607), (9359,0,1,1873), (10163,0,1,1303), (10904,0,2,3851), (11091,0,4,2879), (11629,1,646,49780057751220323682), (11652,0,1,1163), (11816,0,1,3221), (12135,0,4,353), (13786,0,3,499), (14028,0,4,547), (14250,0,2,353), (14336,0,2,4447), (14371,1,2212,49996300927827111265), (14731,0,5,1993), (15490,0,1,331), (15680,0,5,1523), (16036,0,1,449), (16345,0,1,2879), (16355,0,4,401)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover45 : cover 737281 16384 rules row45 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid45 : row45.all (validRowT A215895Primes.table 737281) = true := by decide +kernel
theorem seg45 (m : ℕ) (hlo : 737281 ≤ m) (hhi : m < 753665) : Done m := by
  have hj : m-737281 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 737281 16384 rules row45 cover45 valid45 (m-737281) hj
  have he : 737281+(m-737281)=m := by omega
  rwa [he] at h

def row46 : List Row := [(71,0,1,1021), (374,0,1,3581), (653,0,2,641), (1027,0,1,683), (1116,0,1,3767), (1809,0,3,1559), (1813,0,3,331), (1870,0,3,3089), (2143,0,2,379), (2374,0,4,499), (3243,0,3,6911), (3799,0,3,331), (4514,0,1,349), (4548,0,2,1889), (4573,0,2,353), (4727,0,6,757), (5808,0,1,683), (6807,0,1,2819), (6820,0,2,433), (7334,0,5,1249), (8673,0,2,6359), (8976,0,1,1499), (8981,0,3,2143), (9119,0,1,733), (9410,0,5,1051), (9856,0,5,617), (9982,0,3,5449), (10103,0,1,1013), (10208,0,2,2141), (10579,0,3,349), (10905,0,3,883), (11191,0,5,1223), (11352,0,3,1987), (11390,0,1,421), (12230,0,1,2551), (12350,0,2,1103), (12483,0,2,1613), (13076,0,2,3863), (13622,0,4,1259), (13847,0,4,601), (14033,0,3,1979), (14085,0,1,557), (14118,0,2,6211), (14679,0,3,491), (14700,0,1,4049)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover46 : cover 753665 16384 rules row46 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid46 : row46.all (validRowT A215895Primes.table 753665) = true := by decide +kernel
theorem seg46 (m : ℕ) (hlo : 753665 ≤ m) (hhi : m < 770049) : Done m := by
  have hj : m-753665 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 753665 16384 rules row46 cover46 valid46 (m-753665) hj
  have he : 753665+(m-753665)=m := by omega
  rwa [he] at h

def row47 : List Row := [(303,0,4,1237), (594,0,3,4297), (2089,0,5,2963), (2173,0,4,1951), (2204,0,1,2467), (2547,0,1,431), (2749,0,3,1787), (3347,0,2,769), (3592,0,6,389), (3938,0,3,4549), (4359,0,1,389), (4663,0,1,2269), (4960,0,3,347), (5048,1,15971,51798251175429174619), (5302,0,2,1279), (5471,0,2,419), (5690,0,3,5437), (6221,0,1,739), (6320,0,2,3109), (6897,0,1,1297), (7149,0,3,397), (7156,0,5,5273), (8657,0,1,353), (8683,0,5,463), (8800,0,2,1847), (9089,0,5,1823), (9265,0,1,2153), (9767,0,4,467), (9882,0,1,773), (10196,0,3,811), (10394,0,1,2131), (10487,0,1,3361), (10641,0,1,571), (11208,0,1,2203), (11693,0,1,641), (12205,0,1,1559), (12419,0,2,4013), (12528,0,1,389), (12895,0,1,1987), (13298,0,6,2269), (13357,0,2,349), (14025,0,4,487), (14207,0,6,2039), (14372,0,1,421), (14449,0,4,691), (14744,0,2,421), (15271,0,1,887)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover47 : cover 770049 16384 rules row47 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid47 : row47.all (validRowT A215895Primes.table 770049) = true := by decide +kernel
theorem seg47 (m : ℕ) (hlo : 770049 ≤ m) (hhi : m < 786433) : Done m := by
  have hj : m-770049 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 770049 16384 rules row47 cover47 valid47 (m-770049) hj
  have he : 770049+(m-770049)=m := by omega
  rwa [he] at h

def row48 : List Row := [(221,0,2,1759), (254,0,6,1787), (445,0,1,439), (1318,0,4,5557), (1337,0,3,1543), (1381,0,1,3527), (1989,0,3,941), (2520,0,1,677), (3229,0,2,347), (3554,0,1,659), (3738,0,1,463), (3859,0,2,5209), (4509,1,1958,50609107299807763830), (4758,0,3,5659), (4956,0,1,1151), (4977,0,1,1459), (5917,0,2,1423), (6456,0,1,719), (6609,0,2,3041), (6843,1,29864,53744773904810513750), (6962,1,3588,50825350467828813173), (7074,0,2,2269), (7166,0,1,3011), (7200,0,4,1499), (8128,0,2,367), (8273,0,1,3217), (8552,0,1,743), (8751,0,2,571), (9417,0,3,991), (9862,0,3,2063), (10338,0,2,5507), (10558,0,5,1283), (10675,0,4,7691), (10691,0,2,1123), (10990,0,1,479), (11369,0,2,2711), (11559,0,3,6679), (11677,0,2,3221), (11934,0,2,929), (12831,0,1,4637), (12838,0,4,1303), (13278,0,1,4241), (13484,0,1,2053), (13579,0,1,827), (13876,0,1,347), (13957,0,2,701), (15269,0,3,6211), (15472,0,1,727), (16099,0,1,2239)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover48 : cover 786433 16384 rules row48 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid48 : row48.all (validRowT A215895Primes.table 786433) = true := by decide +kernel
theorem seg48 (m : ℕ) (hlo : 786433 ≤ m) (hhi : m < 802817) : Done m := by
  have hj : m-786433 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 786433 16384 rules row48 cover48 valid48 (m-786433) hj
  have he : 786433+(m-786433)=m := by omega
  rwa [he] at h

def row49 : List Row := [(280,0,2,823), (807,0,4,317), (1270,0,2,3847), (1382,0,5,5399), (2128,0,1,349), (2370,0,2,353), (2689,0,2,487), (2724,0,3,2459), (3092,0,4,9199), (3106,0,1,397), (3131,1,20536,53203972453619635559), (3147,0,2,1321), (3150,0,2,6247), (4085,0,1,347), (4301,0,3,853), (4928,0,4,317), (5017,0,2,491), (5588,0,3,2273), (5710,0,1,373), (5716,0,6,5683), (6594,0,1,967), (7476,0,2,1823), (7690,0,2,4663), (8141,0,3,659), (8262,0,2,503), (9702,0,2,1787), (10032,0,3,5953), (11249,0,3,653), (11477,0,5,431), (11649,0,1,3343), (12236,0,1,3767), (12673,0,2,6473), (12822,0,1,877), (12959,0,5,2711), (13105,0,5,2843), (13300,0,1,3301), (13765,0,2,419), (14465,0,2,2341), (15570,0,2,5009)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover49 : cover 802817 16384 rules row49 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid49 : row49.all (validRowT A215895Primes.table 802817) = true := by decide +kernel
theorem seg49 (m : ℕ) (hlo : 802817 ≤ m) (hhi : m < 819201) : Done m := by
  have hj : m-802817 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 802817 16384 rules row49 cover49 valid49 (m-802817) hj
  have he : 802817+(m-802817)=m := by omega
  rwa [he] at h

def row50 : List Row := [(21,0,2,1201), (33,0,3,2711), (293,0,4,1129), (395,1,11603,52014652681819477367), (876,0,1,607), (1723,0,4,3011), (1814,0,1,967), (2441,0,1,4027), (2569,0,1,991), (2651,0,1,479), (3307,0,1,1597), (3795,0,1,1861), (4165,0,2,3889), (4176,0,2,6761), (4784,0,3,541), (5491,0,3,1973), (6588,0,3,3433), (6789,0,1,823), (7215,0,3,499), (7469,0,1,983), (7794,0,5,4229), (8663,0,2,3833), (8796,0,1,2591), (9675,0,1,599), (10023,0,1,3083), (10933,0,1,557), (11011,0,1,1657), (11304,0,1,683), (11824,0,1,859), (12045,0,1,2647), (12485,0,1,733), (12529,0,3,4057), (12667,0,1,4933), (13130,0,1,887), (13338,0,3,1999), (13504,0,3,659), (13712,0,2,2767), (13917,0,4,389), (14747,0,2,3463), (14845,0,4,431), (16192,0,1,2069), (16203,0,2,941)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover50 : cover 819201 16384 rules row50 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid50 : row50.all (validRowT A215895Primes.table 819201) = true := by decide +kernel
theorem seg50 (m : ℕ) (hlo : 819201 ≤ m) (hhi : m < 835585) : Done m := by
  have hj : m-819201 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 819201 16384 rules row50 cover50 valid50 (m-819201) hj
  have he : 819201+(m-819201)=m := by omega
  rwa [he] at h

def row51 : List Row := [(123,0,1,487), (547,0,1,3709), (776,0,1,1019), (948,0,1,3803), (996,0,1,971), (2250,0,1,2221), (2510,0,2,1087), (2656,0,1,439), (3258,0,5,2003), (3284,0,2,6043), (3319,0,1,1117), (3737,0,1,4079), (4467,0,2,809), (4468,0,1,2857), (5303,0,2,523), (5550,0,2,5711), (5854,0,1,4397), (5970,0,1,977), (6077,0,4,1549), (6729,0,5,9431), (7756,0,3,1321), (9307,0,3,1637), (9356,0,1,1931), (9652,0,1,1669), (9740,0,2,1319), (9902,0,2,4583), (10997,0,1,439), (11189,0,1,547), (11214,0,3,1361), (11270,0,1,1433), (12314,0,1,439), (12590,0,5,4007), (12611,0,3,3079), (12761,0,4,509), (12952,0,1,1699), (13051,0,2,2621), (13461,0,2,733), (13513,0,1,383), (14140,0,2,389), (14290,0,2,727), (15193,0,1,587), (15346,0,2,373), (16292,0,2,2617)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover51 : cover 835585 16384 rules row51 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid51 : row51.all (validRowT A215895Primes.table 835585) = true := by decide +kernel
theorem seg51 (m : ℕ) (hlo : 835585 ≤ m) (hhi : m < 851969) : Done m := by
  have hj : m-835585 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 835585 16384 rules row51 cover51 valid51 (m-835585) hj
  have he : 835585+(m-835585)=m := by omega
  rwa [he] at h

def row52 : List Row := [(143,0,1,701), (168,0,2,1109), (454,0,2,373), (597,0,1,719), (782,0,1,761), (1206,0,3,1367), (1328,0,3,317), (2186,0,5,6679), (2552,0,1,631), (2586,0,6,8999), (2599,0,2,571), (3587,0,6,383), (3752,0,3,4759), (4352,0,1,929), (5052,0,2,3319), (5101,0,1,541), (6050,0,1,1429), (6185,0,4,7649), (6443,0,1,3643), (6817,0,2,367), (7290,0,1,3917), (7674,0,1,1453), (7685,0,2,379), (8192,0,3,491), (9273,0,1,1229), (9368,0,2,1823), (9658,0,5,1993), (9680,0,1,2179), (10244,1,20263,53853071651401065857), (10820,0,3,2129), (10989,0,2,541), (11099,0,1,337), (11619,0,2,3167), (13278,0,2,3301), (14006,0,1,419), (14032,0,2,431), (14334,0,2,5347), (14902,0,2,499), (15111,0,5,1217), (15144,0,2,929), (15227,0,1,1289)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover52 : cover 851969 16384 rules row52 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid52 : row52.all (validRowT A215895Primes.table 851969) = true := by decide +kernel
theorem seg52 (m : ℕ) (hlo : 851969 ≤ m) (hhi : m < 868353) : Done m := by
  have hj : m-851969 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 851969 16384 rules row52 cover52 valid52 (m-851969) hj
  have he : 851969+(m-851969)=m := by omega
  rwa [he] at h

def row53 : List Row := [(344,0,1,3217), (750,0,1,719), (871,0,1,2969), (1197,0,1,3847), (1491,0,1,521), (1850,0,2,5051), (1857,0,1,1993), (1967,1,1614,51618388828805164432), (2632,1,2860,51870678377437091215), (3089,0,5,7127), (4028,0,5,2663), (4252,0,2,4651), (4296,0,1,1433), (4494,1,2483,51834667198386562449), (4678,0,3,1697), (5165,0,3,761), (6144,0,3,863), (6695,0,3,5419), (7146,0,1,2801), (8274,0,1,3643), (8367,0,3,1901), (8762,0,2,5839), (8875,0,3,7121), (8994,0,3,2437), (10127,0,2,2963), (10970,0,2,569), (11839,0,5,8273), (12169,0,3,1901), (12839,0,6,349), (12931,0,4,853), (12987,0,3,401), (13011,0,1,2663), (13638,0,1,607), (13929,0,1,3061), (14181,0,2,1877), (14483,0,1,1033), (15923,0,6,10271), (16217,0,2,421), (16326,0,4,7193)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover53 : cover 868353 16384 rules row53 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid53 : row53.all (validRowT A215895Primes.table 868353) = true := by decide +kernel
theorem seg53 (m : ℕ) (hlo : 868353 ≤ m) (hhi : m < 884737) : Done m := by
  have hj : m-868353 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 868353 16384 rules row53 cover53 valid53 (m-868353) hj
  have he : 868353+(m-868353)=m := by omega
  rwa [he] at h

def row54 : List Row := [(559,0,1,4481), (1538,1,16620,53781084537885552004), (2202,0,1,499), (2670,0,3,1123), (2791,0,2,3371), (3286,0,1,2207), (3709,0,3,2801), (3852,0,4,5413), (3972,0,1,1613), (4464,0,2,353), (5337,0,6,9623), (5399,0,1,331), (6773,0,2,3583), (7115,0,1,593), (7141,0,3,1181), (8192,0,1,953), (9011,0,1,571), (9484,0,2,1889), (9666,0,4,1619), (10337,0,2,443), (10352,0,1,3089), (10781,0,3,613), (12636,0,1,1259), (12724,0,2,5381), (12753,1,18468,53997327783224409480), (13176,0,6,1249), (13191,0,2,461), (13894,0,3,761), (15558,0,1,3163)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover54 : cover 884737 16384 rules row54 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid54 : row54.all (validRowT A215895Primes.table 884737) = true := by decide +kernel
theorem seg54 (m : ℕ) (hlo : 884737 ≤ m) (hhi : m < 901121) : Done m := by
  have hj : m-884737 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 884737 16384 rules row54 cover54 valid54 (m-884737) hj
  have he : 884737+(m-884737)=m := by omega
  rwa [he] at h

def row55 : List Row := [(648,0,6,2777), (1873,0,2,6131), (2028,0,1,5011), (2325,0,3,2089), (3220,0,1,2803), (3589,0,4,6257), (3750,0,3,2377), (4023,0,1,967), (4550,0,2,1217), (4568,0,1,653), (4925,0,3,383), (5723,0,4,3167), (5889,0,1,2711), (5980,0,1,1163), (6368,0,2,773), (6966,0,2,6803), (7116,0,2,6619), (8026,1,3388,52952052684831917477), (8027,0,1,1451), (8378,0,1,3463), (9457,0,4,7873), (9584,0,2,1493), (10141,0,5,1151), (10229,0,2,6653), (10491,0,3,7013), (10970,0,2,449), (11274,0,3,1129), (11711,0,1,2053), (11828,0,2,1223), (11939,0,2,4549), (12026,0,1,641), (12049,1,2630,52880030309546796458), (12075,0,1,1217), (13133,0,5,8009), (13456,0,2,6481), (15535,0,6,1693), (16367,0,2,337)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover55 : cover 901121 16384 rules row55 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid55 : row55.all (validRowT A215895Primes.table 901121) = true := by decide +kernel
theorem seg55 (m : ℕ) (hlo : 901121 ≤ m) (hhi : m < 917505) : Done m := by
  have hj : m-901121 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 901121 16384 rules row55 cover55 valid55 (m-901121) hj
  have he : 901121+(m-901121)=m := by omega
  rwa [he] at h

def row56 : List Row := [(439,0,1,593), (592,0,2,433), (714,1,351,52627723168754003375), (1587,0,1,2459), (2209,0,1,367), (2518,0,4,2683), (2544,0,1,2857), (3298,0,1,2689), (4546,0,1,757), (5114,0,5,2549), (5769,0,1,2521), (5810,0,2,2099), (6280,0,2,6703), (6704,0,3,787), (6983,0,1,317), (7243,0,2,6029), (7302,0,4,3209), (7406,0,1,821), (7515,0,2,401), (7749,0,2,499), (8941,0,1,2731), (9102,0,2,1693), (10804,0,1,1123), (10823,0,2,331), (11042,1,4709,53420691100692991408), (11335,0,1,349), (11421,0,1,317), (11515,0,3,1249), (12253,0,1,3881), (13191,0,4,2447), (13664,0,2,1039), (14151,0,1,719), (16091,0,1,569), (16338,0,2,1777)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover56 : cover 917505 16384 rules row56 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid56 : row56.all (validRowT A215895Primes.table 917505) = true := by decide +kernel
theorem seg56 (m : ℕ) (hlo : 917505 ≤ m) (hhi : m < 933889) : Done m := by
  have hj : m-917505 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 917505 16384 rules row56 cover56 valid56 (m-917505) hj
  have he : 917505+(m-917505)=m := by omega
  rwa [he] at h

def row57 : List Row := [(588,0,2,4957), (752,0,2,3253), (999,0,1,2549), (1600,0,1,4019), (1669,0,2,4481), (2062,0,1,457), (2605,0,1,2311), (2684,0,1,571), (2926,0,1,619), (2930,0,1,2591), (3045,0,2,331), (3316,0,1,419), (3591,0,3,401), (4350,0,1,1063), (4646,0,2,383), (4673,0,2,2411), (5145,0,1,647), (6003,0,1,3461), (6142,0,1,443), (6839,0,2,773), (7634,0,2,4787), (8365,0,1,523), (8552,0,1,719), (8607,0,4,1481), (8789,0,2,941), (8991,0,2,1783), (9079,0,2,751), (9106,0,2,1151), (9233,0,5,631), (9259,0,2,2521), (10085,0,1,1663), (10788,0,1,3559), (10910,1,2447,53456737515768509888), (12416,0,3,503), (12930,0,1,499), (13604,0,2,4523), (13798,0,3,3847), (13942,0,1,1181), (14077,1,9953,53961334256648926646), (14388,0,1,4253), (14454,0,2,5431), (14693,0,4,2467), (15114,0,1,337), (15140,0,1,4861), (16014,0,1,3761), (16152,0,2,3329), (16245,0,1,863), (16269,0,2,4457)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover57 : cover 933889 16384 rules row57 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid57 : row57.all (validRowT A215895Primes.table 933889) = true := by decide +kernel
theorem seg57 (m : ℕ) (hlo : 933889 ≤ m) (hhi : m < 950273) : Done m := by
  have hj : m-933889 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 933889 16384 rules row57 cover57 valid57 (m-933889) hj
  have he : 933889+(m-933889)=m := by omega
  rwa [he] at h

def row58 : List Row := [(345,0,3,479), (384,0,1,1949), (807,0,5,479), (1011,0,5,10151), (1081,0,3,3571), (1557,0,2,3529), (1957,0,2,1087), (2786,0,1,1291), (2827,0,5,11177), (2963,0,2,5903), (2992,0,1,2663), (3798,0,3,1303), (3886,0,2,3253), (4084,0,3,461), (4322,0,2,6967), (6016,0,3,4657), (6551,0,3,569), (6764,0,1,4723), (6793,0,1,911), (6944,0,3,947), (8012,0,1,887), (8220,0,1,823), (8436,0,3,907), (9019,0,1,1997), (9177,0,1,337), (9713,0,1,4519), (9936,0,3,467), (9983,0,4,1949), (11109,0,1,509), (11208,0,1,463), (11286,0,1,4637), (12055,0,1,487), (12198,0,1,1097), (12555,0,1,829), (12760,0,4,641), (12968,0,4,479), (13831,0,2,569), (14882,0,2,619), (15326,0,2,1429), (15591,0,1,433)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover58 : cover 950273 16384 rules row58 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid58 : row58.all (validRowT A215895Primes.table 950273) = true := by decide +kernel
theorem seg58 (m : ℕ) (hlo : 950273 ≤ m) (hhi : m < 966657) : Done m := by
  have hj : m-950273 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 950273 16384 rules row58 cover58 valid58 (m-950273) hj
  have he : 950273+(m-950273)=m := by omega
  rwa [he] at h

def row59 : List Row := [(461,0,1,1423), (1094,0,1,379), (1381,0,2,337), (1446,0,5,1567), (2173,0,2,2371), (2239,0,4,2593), (2415,0,4,3851), (2564,0,3,5179), (3122,0,3,1753), (3427,0,2,601), (3936,0,1,563), (4058,0,1,2203), (4519,0,3,2953), (5912,0,1,683), (6066,0,2,719), (6082,0,2,401), (6155,0,2,3539), (6198,0,1,827), (6282,0,4,4793), (6389,0,2,877), (7397,0,4,4337), (8733,0,1,433), (9074,0,3,337), (9821,0,1,2111), (11273,0,4,2203), (11489,0,4,1171), (12831,0,2,769), (12964,0,1,1459), (13058,0,4,1657), (13374,0,3,7307), (13744,0,1,479), (14774,0,2,383), (15192,0,4,1663), (15559,0,2,7351), (15959,0,3,557), (15992,0,3,2791), (16105,0,1,1627), (16377,0,2,349)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover59 : cover 966657 16384 rules row59 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid59 : row59.all (validRowT A215895Primes.table 966657) = true := by decide +kernel
theorem seg59 (m : ℕ) (hlo : 966657 ≤ m) (hhi : m < 983041) : Done m := by
  have hj : m-966657 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 966657 16384 rules row59 cover59 valid59 (m-966657) hj
  have he : 966657+(m-966657)=m := by omega
  rwa [he] at h

def row60 : List Row := [(269,0,2,2399), (440,0,4,7187), (1060,0,3,1061), (1101,0,1,1229), (1441,0,1,1021), (1683,0,2,379), (1710,0,3,3607), (2086,0,4,2749), (2240,0,1,2551), (2277,0,2,4909), (3261,0,3,631), (3569,0,2,6317), (3971,0,1,599), (4247,0,2,1931), (5131,0,1,2953), (5251,0,3,9133), (6307,0,1,1637), (6337,0,1,2657), (6541,0,2,1187), (6805,0,2,1091), (6912,0,2,1453), (7022,0,6,4283), (8261,0,1,1493), (8771,0,1,1223), (8903,0,3,3217), (9024,0,4,953), (9278,0,1,1489), (10061,0,1,571), (10828,0,2,479), (10879,0,4,509), (12151,0,2,443), (12309,0,3,3517), (12794,0,3,431), (13002,0,1,1783), (13761,0,2,5351), (14142,0,3,9103), (14337,0,2,1627), (14569,0,2,379), (14839,0,5,9803), (15108,1,16487,54429990221733801417), (15165,0,2,7243), (15169,0,3,593), (15305,0,5,4339), (15994,0,1,331), (16053,0,3,331)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover60 : cover 983041 16384 rules row60 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid60 : row60.all (validRowT A215895Primes.table 983041) = true := by decide +kernel
theorem seg60 (m : ℕ) (hlo : 983041 ≤ m) (hhi : m < 999425) : Done m := by
  have hj : m-983041 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 983041 16384 rules row60 cover60 valid60 (m-983041) hj
  have he : 983041+(m-983041)=m := by omega
  rwa [he] at h

def row61 : List Row := [(681,0,2,1553), (1760,0,3,3061), (2559,0,1,1831), (2958,0,4,317), (3240,0,5,7883), (3434,0,2,1097), (4267,0,4,10531), (5286,0,4,397), (5865,0,1,569), (6193,0,1,3229), (7795,0,1,1997), (7985,0,6,2251), (8179,0,2,2441), (9687,0,1,3461), (10901,0,2,433), (11050,0,2,4583), (11640,0,2,5231), (11715,0,2,443), (12058,0,3,877), (12363,1,15499,54466054211777727951), (12426,0,1,2663), (12514,0,2,2293), (13408,0,1,1847), (13746,0,5,563), (14318,0,1,3253), (14927,0,1,3529), (14944,0,2,383)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover61 : cover 999425 16384 rules row61 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid61 : row61.all (validRowT A215895Primes.table 999425) = true := by decide +kernel
theorem seg61 (m : ℕ) (hlo : 999425 ≤ m) (hhi : m < 1015809) : Done m := by
  have hj : m-999425 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 999425 16384 rules row61 cover61 valid61 (m-999425) hj
  have he : 999425+(m-999425)=m := by omega
  rwa [he] at h

def row62 : List Row := [(259,0,4,1693), (753,0,1,1051), (943,0,6,907), (1182,0,2,2239), (2081,0,3,683), (2146,0,2,5059), (2503,0,2,4597), (2590,0,1,359), (2609,0,1,1097), (2708,0,2,4567), (3253,0,5,1367), (3812,0,3,487), (4236,0,2,1861), (4912,0,1,1301), (5116,0,1,1429), (5396,0,1,2741), (5461,0,1,653), (6056,0,1,421), (7166,0,1,3559), (7783,0,5,499), (7947,0,1,4421), (8098,0,1,4019), (8251,0,1,521), (8849,0,2,1831), (8878,0,2,787), (8992,0,2,1693), (9081,0,3,461), (9374,0,1,401), (10095,0,1,2341), (10862,0,3,8609), (11233,0,1,3001), (11270,0,1,577), (11309,0,1,1367), (11412,0,3,643), (11540,0,2,1237), (12413,0,2,7703), (13623,0,1,2179), (13960,0,4,2621), (14174,0,5,1483), (14203,0,3,2969), (14704,0,3,911), (14957,0,1,3673), (15780,1,8222,54393943849931017687), (16006,0,2,569), (16010,0,1,5039), (16340,0,1,5347)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover62 : cover 1015809 16384 rules row62 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid62 : row62.all (validRowT A215895Primes.table 1015809) = true := by decide +kernel
theorem seg62 (m : ℕ) (hlo : 1015809 ≤ m) (hhi : m < 1032193) : Done m := by
  have hj : m-1015809 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 1015809 16384 rules row62 cover62 valid62 (m-1015809) hj
  have he : 1015809+(m-1015809)=m := by omega
  rwa [he] at h

def row63 : List Row := [(88,0,2,6733), (341,0,1,1951), (855,0,3,1151), (1404,0,5,3529), (1892,0,3,2111), (2002,0,1,359), (2179,0,1,701), (2324,0,6,4273), (2493,0,2,349), (2696,0,1,877), (4378,0,3,547), (4397,0,2,577), (5203,0,2,601), (6282,0,2,823), (6776,0,5,487), (6876,0,2,2843), (7436,0,5,887), (7459,0,2,2039), (8580,0,1,433), (8801,0,1,809), (9342,0,3,8467), (9516,0,1,487), (9606,0,3,727), (9753,0,1,2549), (10447,0,1,1451), (10451,1,5616,54321868672326354395), (11502,0,1,431), (12661,0,2,1709), (12779,0,2,1117), (12870,0,1,571), (13203,0,3,503), (13255,0,2,461), (13868,0,2,719), (13900,0,4,3271), (13967,0,5,2267), (15852,0,1,353)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover63 : cover 1032193 16384 rules row63 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid63 : row63.all (validRowT A215895Primes.table 1032193) = true := by decide +kernel
theorem seg63 (m : ℕ) (hlo : 1032193 ≤ m) (hhi : m < 1048577) : Done m := by
  have hj : m-1032193 < 16384 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 1032193 16384 rules row63 cover63 valid63 (m-1032193) hj
  have he : 1032193+(m-1032193)=m := by omega
  rwa [he] at h

def row64 : List Row := [(568,0,5,4093), (931,0,2,457), (1399,0,1,563), (1426,0,1,2081)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover64 : cover 1048577 1785 rules row64 = fullMask 1785 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid64 : row64.all (validRowT A215895Primes.table 1048577) = true := by decide +kernel
theorem seg64 (m : ℕ) (hlo : 1048577 ≤ m) (hhi : m < 1050362) : Done m := by
  have hj : m-1048577 < 1785 := by omega
  have h := block_soundT A215895Primes.table A215895Primes.allPrimes 1048577 1785 rules row64 cover64 valid64 (m-1048577) hj
  have he : 1048577+(m-1048577)=m := by omega
  rwa [he] at h

theorem allDone (m : ℕ) (hlo : 1 ≤ m) (hhi : m ≤ 1050361) : Done m := by
  by_cases h0 : m < 16385
  · exact seg0 m (by omega) h0
  by_cases h1 : m < 32769
  · exact seg1 m (by omega) h1
  by_cases h2 : m < 49153
  · exact seg2 m (by omega) h2
  by_cases h3 : m < 65537
  · exact seg3 m (by omega) h3
  by_cases h4 : m < 81921
  · exact seg4 m (by omega) h4
  by_cases h5 : m < 98305
  · exact seg5 m (by omega) h5
  by_cases h6 : m < 114689
  · exact seg6 m (by omega) h6
  by_cases h7 : m < 131073
  · exact seg7 m (by omega) h7
  by_cases h8 : m < 147457
  · exact seg8 m (by omega) h8
  by_cases h9 : m < 163841
  · exact seg9 m (by omega) h9
  by_cases h10 : m < 180225
  · exact seg10 m (by omega) h10
  by_cases h11 : m < 196609
  · exact seg11 m (by omega) h11
  by_cases h12 : m < 212993
  · exact seg12 m (by omega) h12
  by_cases h13 : m < 229377
  · exact seg13 m (by omega) h13
  by_cases h14 : m < 245761
  · exact seg14 m (by omega) h14
  by_cases h15 : m < 262145
  · exact seg15 m (by omega) h15
  by_cases h16 : m < 278529
  · exact seg16 m (by omega) h16
  by_cases h17 : m < 294913
  · exact seg17 m (by omega) h17
  by_cases h18 : m < 311297
  · exact seg18 m (by omega) h18
  by_cases h19 : m < 327681
  · exact seg19 m (by omega) h19
  by_cases h20 : m < 344065
  · exact seg20 m (by omega) h20
  by_cases h21 : m < 360449
  · exact seg21 m (by omega) h21
  by_cases h22 : m < 376833
  · exact seg22 m (by omega) h22
  by_cases h23 : m < 393217
  · exact seg23 m (by omega) h23
  by_cases h24 : m < 409601
  · exact seg24 m (by omega) h24
  by_cases h25 : m < 425985
  · exact seg25 m (by omega) h25
  by_cases h26 : m < 442369
  · exact seg26 m (by omega) h26
  by_cases h27 : m < 458753
  · exact seg27 m (by omega) h27
  by_cases h28 : m < 475137
  · exact seg28 m (by omega) h28
  by_cases h29 : m < 491521
  · exact seg29 m (by omega) h29
  by_cases h30 : m < 507905
  · exact seg30 m (by omega) h30
  by_cases h31 : m < 524289
  · exact seg31 m (by omega) h31
  by_cases h32 : m < 540673
  · exact seg32 m (by omega) h32
  by_cases h33 : m < 557057
  · exact seg33 m (by omega) h33
  by_cases h34 : m < 573441
  · exact seg34 m (by omega) h34
  by_cases h35 : m < 589825
  · exact seg35 m (by omega) h35
  by_cases h36 : m < 606209
  · exact seg36 m (by omega) h36
  by_cases h37 : m < 622593
  · exact seg37 m (by omega) h37
  by_cases h38 : m < 638977
  · exact seg38 m (by omega) h38
  by_cases h39 : m < 655361
  · exact seg39 m (by omega) h39
  by_cases h40 : m < 671745
  · exact seg40 m (by omega) h40
  by_cases h41 : m < 688129
  · exact seg41 m (by omega) h41
  by_cases h42 : m < 704513
  · exact seg42 m (by omega) h42
  by_cases h43 : m < 720897
  · exact seg43 m (by omega) h43
  by_cases h44 : m < 737281
  · exact seg44 m (by omega) h44
  by_cases h45 : m < 753665
  · exact seg45 m (by omega) h45
  by_cases h46 : m < 770049
  · exact seg46 m (by omega) h46
  by_cases h47 : m < 786433
  · exact seg47 m (by omega) h47
  by_cases h48 : m < 802817
  · exact seg48 m (by omega) h48
  by_cases h49 : m < 819201
  · exact seg49 m (by omega) h49
  by_cases h50 : m < 835585
  · exact seg50 m (by omega) h50
  by_cases h51 : m < 851969
  · exact seg51 m (by omega) h51
  by_cases h52 : m < 868353
  · exact seg52 m (by omega) h52
  by_cases h53 : m < 884737
  · exact seg53 m (by omega) h53
  by_cases h54 : m < 901121
  · exact seg54 m (by omega) h54
  by_cases h55 : m < 917505
  · exact seg55 m (by omega) h55
  by_cases h56 : m < 933889
  · exact seg56 m (by omega) h56
  by_cases h57 : m < 950273
  · exact seg57 m (by omega) h57
  by_cases h58 : m < 966657
  · exact seg58 m (by omega) h58
  by_cases h59 : m < 983041
  · exact seg59 m (by omega) h59
  by_cases h60 : m < 999425
  · exact seg60 m (by omega) h60
  by_cases h61 : m < 1015809
  · exact seg61 m (by omega) h61
  by_cases h62 : m < 1032193
  · exact seg62 m (by omega) h62
  by_cases h63 : m < 1048577
  · exact seg63 m (by omega) h63
  exact seg64 m (by omega) (by omega)
end A215895Blocks

end A215895Finite

theorem OMA.solution : OMA.R_oeis_a215895_R1_H1_R1.H2 := by
  intro m hm hprime hex
  have hb := Finset.mem_Icc.mp hm
  exact A215895Finite.A215895Certificate.done_imp m
    (A215895Finite.A215895Blocks.allDone m hb.1 hb.2) hprime hex
