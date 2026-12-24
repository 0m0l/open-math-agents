import OMAReductions.R_oeis_a216468_R2_H1_R1

/-!
# Finite exceptional seven-term prime progressions
Source: https://oeis.org/A216468
Credit: @mattdax
Agent: OpenAI-Dot; model: gpt-6.2-astra.
Exact reduction by @ksepehr, https://github.com/lefttosolve2/open-math-agents/pull/278937,
building on the exact 210-step refinement by @MBimrose.
The generic periodic bit-mask lemmas adapt the verified A304945.R1.H1 proof by @mattdax.
All 1,103,904 values are covered by segmented modular obstructions, the seventeen
listed exceptions, or explicit backward-step witnesses. All needed prime values and
their prime factors are proved by an ordered Lucas certificate using fast modular
exponentiation and the Mathlib theorem lucas_primality. The finite certificates are
checked by Lean kernel reduction; no external numerical result is assumed.
-/

namespace A216468Finite

-- Periodic mask lemma adapted from @mattdax's verified A304945.R1.H1 proof.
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
namespace A216468Certificate
open APPeriodic Finset

def exceptions : Finset ℕ :=
  {907, 16567, 20707, 54907, 85147, 120247, 381607, 460267, 704527, 734047, 1106827, 1107727, 1872007, 2025187, 7510147, 11594347, 12542947}
def Bad (m : ℕ) : Prop := ∃ i ∈ Icc 1 6, ¬ (7+30*m*i).Prime
def Back (m : ℕ) : Prop := ∃ s ∈ Icc 1 ((180*m+7)/1260), ∀ i ∈ Icc 1 6, (180*m+7 - i*(210*s)).Prime
def Done (m : ℕ) : Prop := Bad m ∨ 180*m+7 ∈ exceptions ∨ Back m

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
  (List.range 6).all (fun i => decide ((180*m+7-(i+1)*(210*s)).Prime))

def validRow (lo : ℕ) (r : Row) : Bool :=
  let m := lo+r.1
  let tag := r.2.1
  let i := r.2.2.1
  let d := r.2.2.2
  if tag = 0 then decide (1 ≤ i ∧ i ≤ 6 ∧ 1 < d ∧ d < 7+30*m*i ∧ d ∣ 7+30*m*i)
  else if tag = 2 then decide (180*m+7 ∈ exceptions)
  else decide (1 ≤ i ∧ i ≤ (180*m+7)/1260) && primeSteps m i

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
      have hj : i-1 ∈ List.range 6 := List.mem_range.mpr (by omega)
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
    (hex : 180*m+7 ∉ exceptions) : Back m := by
  rcases h with h|h|h
  · obtain ⟨i,hi,hn⟩ := h
    exact False.elim (hn (hprime i hi))
  · exact False.elim (hex h)
  · exact h

end A216468Certificate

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

namespace A216468TableCore
open A216468Certificate APPeriodic GenericLucasCertificate Finset

def witnessIndex (d j : ℕ) : ℕ := (d >>> (11*j)) &&& 2047

def verifyWitness (t : PrimeTable) (m s d : ℕ) : Bool :=
  (List.range 6).all (fun j =>
    let k := witnessIndex d j
    decide (k < t.size ∧ t.get k = 180*m+7-(j+1)*(210*s)))

def validRowT (t : PrimeTable) (lo : ℕ) (r : Row) : Bool :=
  if r.2.1 = 1 then
    decide (1 ≤ r.2.2.1 ∧ r.2.2.1 ≤ (180*(lo+r.1)+7)/1260) &&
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
      t.get (witnessIndex r.2.2.2 j) = 180*(lo+r.1)+7-(j+1)*(210*r.2.2.1) := of_decide_eq_true hv
    have hp := ht _ ha.1
    rw [ha.2] at hp
    exact decide_eq_true hp
  · exact h

theorem block_soundT (t : PrimeTable) (ht : ∀ i, i < t.size → (t.get i).Prime)
    (lo w : ℕ) (rs : List Regel) (xs : List Row)
    (hc : cover lo w rs xs = fullMask w)
    (hr : xs.all (validRowT t lo) = true) (j : ℕ) (hj : j < w) :
    Done (lo+j) := by
  apply block_sound lo w rs xs hc _ j hj
  exact List.all_eq_true.mpr (fun r hm => validT_imp t ht lo r (List.all_eq_true.mp hr r hm))

end A216468TableCore


namespace A216468Primes
open GenericLucasCertificate
def tableMask : Array ℕ := #[0x83000007f0000071000006d000006b00000670000065000006100000590000053000004f000004900000470000043000003d000003b0000035000002f000002b00000290000025000001f000001d000001700000130000011000000d000000b0000007000000500000030000002, 0x13700001330000125000011b00001190000115000010f000010d0000107000010100000fb00000f100000ef00000e900000e500000e300000df00000d300000c700000c500000c100000bf00000b500000b300000ad00000a700000a3000009d00000970000095000008b0000089, 0x1f700001f300001eb00001e700001df00001d300001cf00001cd00001c900001c100001bb00001b700001b100001af00001a500001a300001990000191000018d0000185000017f000017b0000175000016f00001670000161000015d000015b0000151000014b000013d0000139, 0x2e700002e300002dd00002d700002cf00002bd00002b300002ab00002a500002a100002950000293000028d0000287000028300002810000277000026b00002690000265000025f00002590000251000024b00002410000239000022d0000223000021d000020b000020900001fd, 0x409000040700003fd00003fb00003f500003d100003cb00003b900003b300003ad00003a900003a10000397000038f00003770000371000036d000035f000035b000035900003550000347000033d000033b00003370000335000032b0000329000031300002f900002f500002ef, 0x5570000551000052f000052900005170000511000050900004fd00004eb00004cf00004cd00004c700004bd00004b100004a900004a3000048b0000481000047f00004690000463000045d0000455000044900004450000443000043f000042d000042700004250000419000040f, 0x6bb00006a1000069d0000685000067f000067900006550000653000064d000064900006470000641000063d000062b000061f00006170000611000060d00005fb00005db00005cf00005cb00005c900005b300005ad00005ab000059f0000595000059300005810000577000055d, 0x8db00008ad00008a500008710000869000085d00008590000853000083f0000833000082700008210000815000080f00007f700007eb00007c900007bb00007b5000079f000079d0000779000075700007550000745000073700007270000713000070900006f700006f100006d9, 0xacf0000ac10000abd0000a9f0000a990000a930000a850000a810000a6f0000a610000a570000a1300009fd00009f700009f500009e300009ad00009a900009a3000099b000098f0000971000095f00009590000955000094d000092f000092b0000925000092300008f900008ef, 0xd3d0000d2d0000d210000d130000d010000cfb0000ceb0000c950000c890000c830000c730000c410000c310000c0b0000c070000be90000bdd0000bc30000bb90000b9b0000b930000b890000b6f0000b650000b470000b3f0000b290000b1b0000b110000af30000ae70000ad9, 0x11270001115000110500010fd00010f300010e700010b10001087000107b000102b000101f0000ffd0000ffb0000fe90000fbb0000fad0000f7f0000f6b0000f470000f0b0000eed0000eb10000e7d0000e5d0000e350000e1d0000dfd0000de50000dd50000dd30000dc90000dbd, 0x152b00014d500014b70001499000148d000146f000145900014450001433000142f000141b00013f900013d900013d500013bb000137b000135d000134500013430001337000132d00012df00012bf00012b3000127d00012790001241000121d00011fb00011a700011a5000118d, 0x1b550001b3b0001b230001aad0001aa70001a7d0001a7b0001a2d00019ed00019b500019a90001951000194900018f500018eb00018d700018c100018b3000189d000187d000184d000183500017e100017a5000174100016f9000169f000166d000161b00015cd00015b50001541, 0x22b7000229f00022910002231000221b00021fb00021e900021d700021b50001fe70001fd30001faf0001f9d0001f390001f0f0001ee30001edd0001e8f0001e890001e170001e010001db30001d950001d750001d4b0001d090001cc90001cb50001ca30001bd10001bc50001b91, 0x2a8b0002a830002a730002a6d0002a6500029d7000296f000292100028c100027e3000279b0002777000274d00026c900026c30002665000263f000259f0002593000258d00025130002507000250100024c500024b5000247d00023ad000236300023590002345000230b0002309, 0x38e100038d500038cf0003865000382100037a30003565000346300033ad00033a1000337f00032ad000325900030fb00030df00030bf0003091000306700030550002fdb0002f810002f750002f110002e9d0002e850002e790002ddf0002d1d0002c690002beb0002b690002b4f, 0x4b770004b130004a0f00049e5000497300049630004919000468b000460900045ad00045a3000458f00044fb00043af00042f100042dd0004253000422300041f900041bd00040a900040610003d370003d330003d1f0003cb50003c890003aeb00039bb0003995000398b000396b, 0x6871000673100066d1000655f000648d00062ad0006265000606b0005fe30005f7b0005f470005dc100059b1000585d000574d00056d5000564b0005507000546d0005435000534500052b1000524300051a300050d50004fb70004f910004e9b0004e2b0004c4b0004c070004b85, 0x9bcf0009bc50009a250009995000999100096a9000922f00090c100090410008cad0008b090008ad100089ff000883700086b700085fd00085a300082c700081530007e2f0007d590007ce50007a0500079ff00078a100076690007577000739300071210006e810006bdb0006947, 0xe525000e1bb000e129000e0d7000dd0f000db73000db11000d7d1000d69d000d643000d5ef000cd97000cb59000cab5000c97d000c8b7000c655000b92f000b37d000b311000b1b9000b15b000b0cb000b047000ae9b000ada5000abd3000ab05000a6f10009efb0009ea10009ce3, 0x1412f0013fcd0013ef1001396f00137e7001363f00134bf0013369001314d0012ef500123bf001205b00118c70011851001148900112390010f330010e710010ca3001089d00107d1001058f00104ad00103db00100ab000ff8f000fd7b000f977000f96d000f7f1000ed59000e6c5, 0x1f0f1001e50b001def1001dc0b001d5d5001d15b001c8c1001c835001bdf1001ac5f001a7a9001a1730019f850019a1b00199f90018a75001833b0017cb3001723d00171310016f9f0016dc50016cc10016c8b0016c4500163610015e0b0015d37001581d0015797001510f0014917, 0x2b337002b1cf002b105002af4d002948500289af0028297002825f0027cf700272a700271490025eb500259cd002545f00253f30025213002477b00239c500237d100232e700231d90022fbb002291300225fd0021ab50021a0f0020ec300204d9001fc87001f7ab001f55f001f2ef, 0x40d45003ffa1003f71b003ed1f003d445003d0ab003c421003c3f1003b11f003a43900398570037a2100373db0037165003659b0033cad003284b00326a5003228d0031c910031aa7003058100303dd002ff6b002f555002ee67002ee35002e6c3002e32d002e2df002d917002cd9d, 0x6984b006822d00667ed0064baf00642a700640990060daf00604330060413005f8e1005eb85005e1dd005d085005af7f005acd90058dc9005511100535c30051df30050563004d8fd004d453004d335004bc97004bbd5004b4f3004a035004782d00475cd004752d00472af0044401, 0xa720300a5ae700a521500a1a7d009fbe3009c3a300993d300985c300962770094bfd0092bbd0091df9008ee79008b0e5008761f00874670086519007b58f007575500756c70072c7300723b50070d9f0070b55007043500700a9006ed8f006ed01006d31f006cb9b006bc11006a5b9, 0xf992300f6f9100f6c6d00f61ab00f379900e0f4100dac6f00da63f00d837700d685500d593700d54c700d144900cf67300cd18300cb59100c8c1500c3c9b00c370900c2d7300c0b5300bf4fd00bdbd500bd46300b993500b8c2500b5e4300b4caf00af43f00ae82300a912100a7beb, 0x169d8901698c701668d7015ea61015776b0153ab7014fe03014e2dd014c14f014b3b70148745014849b01447e7013dcc50137c710131b97012cf4f012ab67012629b0124c3f0118511011513b0113ac1011133d010ead5010c8970107df1010334b0101a83010025900fe8a500f9dff, 0x25e2b7025c61b025b37902483b30241501023b123022b4ed021aecd01fac7701f624901f324701f127301dde4101d41b701d24e301c9c7b01c3db301c2d5501bd14b01bb65f01b695501b34fd01b2e6d01ad1b101a95b50196b23018ccdf01864bb017c6fb016d039016cf7b016ca4d, 0x35c5ed035603503500ef03472c9034255f0334ea903336e3032827f0321d210320917031aa71031a5cf030b79b02f88fd02e250902dad7702c5bd902c3aaf02bea5502b0ab302ac7e7029b98d029b825029551f0291d390286867027e257027b5cf02752c902717410266f8f026367d, 0x4e6e7704c11c704bc56f04b487f04a9f9504a27f3049584b04775b3044daab044c56f04425f70418819041204b03fee4b03f63af03f603703f213703df91b03d941703cbf6503c8e8703c33f103b23f303a4ea503a43a703a3583039b95f0386ec3038535d0384ecb0366313035e351, 0x663949065821f064d30f0643207063d5370635bed0624743061b93706194a7061771f0603e3b05fc00505ef74705da9ff05cb4f505ca30705c59e705c0a1905be967059fdeb0584677057f2cb054bf930546f610543bd1053fd9705330a10522c01050d6430509e49050349504e79b7, 0x87b137085fced0849c4f083a4d908225f50816007081427f07cf43b07ccaa107c4825079aecf07986d907973690778f270772c9f076f3e7075dce1074eaa7073bf0d0723a630712baf06f56b906f0e4706e716306bc10706bac6706b4aab06b4439069cbb30696cc70679f09066cf67, 0xa6b3010a5ccc10a3b6070a39d890a122a10a11e050a04f1b09c253f09b597b09b4b5109b11ff09a4ac709a169b099bcc9099013f0982f3f097678f095b39f094cd3b093bd1f092f07d0925f4b091ddb509012af08fb1c508e4dfd08dd56708d8b1508c683f08c490d08a91bd088bdcf, 0xe0476f0de7b3d0dbd7170dad1ff0d7672b0d60a530d57fe70d398a30d0e1630d03d8f0cb3da30ca93a90ca850b0ca70cb0c6f0c70c4a4070c48e870c27bf50c13e250c016f70bed7430b7e76b0b570770b335870b3282b0b26dd70b077e70afdc890a929bb0a864f90a7e5f50a6c027, 0x136a71312ffa0912b9383129e2db1244da3122730111f93e31197a99118a13d1186a831137e0b1121d5310cf4d710b489d106f22b0fb68930f937750f8a3d30f7540f0f701170f5b06f0f579d30eeb3370e9621b0e4c29b0e489290e3531b0e31c970e3047f0e2c05d0e21e4b0e14e67, 0x18bcbdb18ad50f1893097180d00917f95c317e42db17ac74b17a5077177f38b1745677169172b1680043167b9b1166b5a71668e4715ed22f15dd7df15d30db155393b152989314eb29514cd38b14752d5146e687144688f1441f1f14353e71427233142372313eb3d713ba66f13b5b33, 0x1c5ca571c296f71c264d31c0af8f1bedba11ba4f471b9727f1b811c31b177731b14d071b1333f1b04f691aa592f1a95c871a38d471a2c6c31a0555b19facb319ca09b19a44c1199468f197dd271962c3d195cebf1916a1318edb4118ebdd718e3e9318da1e518d8e5318d053718c6889, 0x2697913265108f25f028525cf25b2504ad3241932124115db232db6f223b2a720422b11fe46571efa0cf1ed81c31eb62b71ea72f31e943ab1e7249f1e505931e4ac0b1e3b5b71e13b7f1db6e071db448b1d99e6f1d382eb1d326571cccb4f1cb11bf1cb029b1cadea71c988771c72f87, 0x2eb0a4b2ea42f52e9bac92e97b9f2e8b4492e7ecf32e40e032de613d2d8b4772d3a3ab2d307b12cd5aeb2c686f32bafc2f2b3ea932b3b68b2ad5e532a7061b2a2bf932a14e332a0ade329a55ab296695f293fd7328eb1d328a132b27e090527dbcf727c71e927c157327166c326dba37, 0x382d1cd381352f37f989137dfbf337c5f5537ac2b7377d92b37295bf371a2ef36fdb4f36e3bc336212cb361ec1f360c7bd3566b3335604a9351427f349b64f34696bd33e9aa333a666332fb44d326ca13316b5dd31679fb3163e193160237315c6553158a732fd55cf2f7ef592ebd1a1, 0x3c47dc13c1daa33c0c3bb3bed29f3bd0d753bc01913bbca9b3b989cf3b207773af9f873a8df7b3a5fc073a4929f3a3c3e739ea23b39ddce339d5acf39c87a339bb12f398c023395cf173947149393e8ff3936b5f392de0b38fecff38eea9938d4135388ae27386c4133860c533833f5f, 0x439e949435d327431304743015f942f27f742c7ce142a58cb422cf6b41a6f5b417c337415c9e73fc994f3faf56d3fac3633f92e453f00d6f3ef63bf3e859673e84f8f3e845b73e83bdf3e832073e8282f3ddc38f3db7b7f3db60c73caf2af3c802573c7eaab3c6cfc73c6b41f3c4e2a7, 0x4e086054def19b4debca34d760074d3510b4cb3f254c2ed9d4c220a74bf1e434ba94b34b5e9bd4aeb0674a6e99f4a21f5f49f6ff349a5e37494a36148089cb46eec2f46eb20f465c73f457e985455152f45240d944f6c8344c982d44b29d9449c3d7448c0bd4470ab14414d8343b9055, 0x541ac9b54137c5540ca3353f2aa753ee01f5398b1f536e36f5367ee3532fd95531de79530b4b352dd31f52c1a4352a31d35228947522852d522247f520a9a151ad887516f997512630550c6b035022337500ff6b4fbc2ad4faf5994f593d34efa1cb4eb49af4ea283b4e380e94e221ef, 0x5c97fe55c7076f5c13f5b5aa2fcd5a80ca75a5e9815a4f50d5a3c65b5a1a33559f800f5696263562616b562081f55e971b55c748b55b36f75592df3558a153557fd075573ef35538583552ab8b550822f54f0dff54d0b8b54cb5c354c75c754a967b547d66b546bffb5461ef754225c7, 0x636a30962a1c516295753628242d620ea2361c73cb619de096124b6760c94ab60b313d60a64bf60823035fdfa9f5faeb755f860d55f578575f3d23b5f105295ed5a235eb722b5e9a9d75e788af5e253715dfbf715d74cbf5d575a75d361bd5d0e9475ce70d15cc460d5cbf85b5ca068b, 0x730471f72bf557720636d71f824f70ecbe96f71a2b6f4b6556f3377b6dba5d96db42d36ceb2076c60b896bd77536af43956ab473b6a9c7536a8476b6a6c7836a5479b6a3c7b3698df97687049366caff365f43316538b4f64ec1c3649f8376452eab643b3af640651f63b9b93638d09d, 0x84f5e3384efe3984e9e3f84a251782f252382e2af182da7b18112a4b80a44837fb2a077f9c8017f4ace57dcf0417d989ab7d82f7f7d1b25d7c72eeb7ac471b7a9672b79a735b798babb79333cf784e86577abb51775de15770529776dd67f763345974e49b374d8f5f747ea7374254ff, 0x8e420278e13d2b8dae0078d312198c63f538c19b0b8bbb8038a1f8eb8a143fb899f5338971b5b8934fdf88e502f885b983882ab2b88256cb87706278755ea386e5a2786b612386ae7bb86841eb86755ab866a27d863203f860512f85fbc1f8594cb385248378507e218501e2784fbe2d, 0x98151a397eebed976dfe39687c73961747395702b3954e8b1951960794e435d94af0b3949e4759483d4b9479e099444b5f941974393d61239372583936ae55934f06f930ddd19245a7f9243cbb921ba13920816b917d72d911ab059118ea990c884b90b53db904e037901dce3900df4b, 0xa775e27a6d9e2da5e7853a4cdf67a45927fa2a0843a298e09a2865e7a26c38ba25212fa237ed3a21dc779ec49319d677739d54fab9d0a8939cc017b9c75a639c2b34b9be0c339b69a439b59a8f9a12ed399d9c8799c5d4f99a4a91997b2ef996bd13993088f98e5e2f989b3cf985096f, 0xb5076adb25667fb131bcdafa5651af68283af09945ad9e939acfda7facf4623ac20fa3abd4fefaaf1bb9aa929cfaa435f5aa0b6a5a9043fba8e5cf3a841d5ba7925c7]
def table : PrimeTable := ⟨1683, fun i => ((tableMask[i/32]?.getD 0) >>> (28*(i%32))) &&& (2^28-1)⟩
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
def pChunk3 : List TableRow := [(97,3,[0,0,0,2,5]), (98,2,[0,1,1,9]), (99,2,[0,0,1,1,1,2]), (100,2,[0,1,3,5]), (101,2,[0,0,33]), (102,3,[0,0,0,19]), (103,5,[0,0,0,0,0,0,1,1]), (104,2,[0,61]), (105,3,[0,0,0,0,11]), (106,7,[0,0,0,1,2,2]), (107,3,[0,1,25]), (108,2,[0,0,1,1,6]), (109,3,[0,0,0,3,4]), (110,2,[0,1,26]), (111,3,[0,1,1,2,3]), (112,3,[0,0,0,0,0,0,0,2]), (113,11,[0,1,27]), (114,5,[0,6,7]), (115,2,[0,0,37]), (116,2,[0,3,14]), (117,2,[0,0,1,2,4]), (118,5,[0,0,0,0,0,1,3]), (119,2,[0,0,5,5]), (120,5,[0,4,10]), (121,3,[0,1,2,8]), (122,2,[0,0,2,2,3]), (123,11,[0,71]), (124,5,[0,1,4,4]), (125,6,[0,0,1,17]), (126,3,[0,1,1,12]), (127,5,[0,3,15]), (128,3,[0,1,2,2,2])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk3_ok : pChunk3.all (checkT table) = true := by decide +kernel
def pChunk4 : List TableRow := [(129,2,[0,0,1,1,1,3]), (130,6,[0,0,0,2,7]), (131,2,[0,1,31]), (132,3,[0,0,0,25]), (133,3,[0,1,1,1,1,2]), (134,2,[0,0,2,12]), (135,3,[0,1,32]), (136,2,[0,3,16]), (137,2,[0,0,1,1,8]), (138,11,[0,80]), (139,2,[0,0,1,19]), (140,3,[0,0,0,27]), (141,2,[0,1,4,5]), (142,5,[0,82]), (143,2,[0,0,1,20]), (144,3,[0,0,0,0,2,4]), (145,5,[0,85]), (146,17,[0,2,3,5]), (147,7,[0,1,1,1,6]), (148,3,[0,0,0,0,0,9]), (149,5,[0,0,0,1,1,5]), (150,2,[0,0,2,14]), (151,2,[0,4,13]), (152,3,[0,0,0,3,6]), (153,6,[0,2,24]), (154,3,[0,0,0,0,17]), (155,3,[0,0,4,8]), (156,2,[0,96]), (157,10,[0,0,1,2,6]), (158,14,[0,2,26]), (159,5,[0,0,0,1,13]), (160,3,[0,1,39])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk4_ok : pChunk4.all (checkT table) = true := by decide +kernel
def pChunk5 : List TableRow := [(161,3,[0,0,0,31]), (162,2,[0,0,2,15]), (163,3,[0,1,1,16]), (164,6,[0,0,1,23]), (165,3,[0,1,41]), (166,2,[0,2,28]), (167,5,[0,0,1,3,5]), (168,3,[0,0,0,32]), (169,2,[0,0,58]), (170,2,[0,0,1,1,10]), (171,2,[0,1,4,6]), (172,11,[0,0,0,1,14]), (173,17,[0,2,2,8]), (174,5,[0,0,0,0,0,0,0,1,1]), (175,5,[0,3,22]), (176,2,[0,105]), (177,3,[0,0,0,34]), (178,11,[0,0,0,0,1,2,2]), (179,2,[0,0,1,25]), (180,5,[0,5,14]), (181,2,[0,0,62]), (182,3,[0,1,2,12]), (183,2,[0,6,11]), (184,2,[0,0,4,9]), (185,6,[0,0,0,3,8]), (186,10,[0,0,0,0,1,1,1,1]), (187,6,[0,1,3,10]), (188,13,[0,0,0,1,2,4]), (189,3,[0,1,5,6]), (190,3,[0,0,0,0,2,6]), (191,5,[0,120]), (192,2,[0,0,3,3,3])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk5_ok : pChunk5.all (checkT table) = true := by decide +kernel
def pChunk6 : List TableRow := [(193,13,[0,1,50]), (194,3,[0,0,0,0,0,0,0,4]), (195,2,[0,8,10]), (196,6,[0,0,1,3,6]), (197,7,[0,123]), (198,2,[0,2,2,9]), (199,2,[0,0,1,4,4]), (200,3,[0,1,1,1,1,1,1]), (201,3,[0,0,0,2,11]), (202,2,[0,1,5,7]), (203,5,[0,127]), (204,2,[0,3,27]), (205,2,[0,1,1,2,6]), (206,2,[0,0,1,1,13]), (207,3,[0,0,0,0,24]), (208,19,[0,7,12]), (209,3,[0,1,1,1,9]), (210,3,[0,1,55]), (211,11,[0,0,1,3,7]), (212,3,[0,0,0,0,0,0,2,2]), (213,5,[0,4,20]), (214,7,[0,0,0,1,18]), (215,3,[0,0,5,10]), (216,2,[0,132]), (217,2,[0,0,1,1,1,1,2]), (218,11,[0,0,0,1,1,8]), (219,3,[0,1,58]), (220,2,[0,0,1,33]), (221,2,[0,0,1,1,14]), (222,3,[0,0,0,0,0,15]), (223,3,[0,1,3,12]), (224,7,[0,0,0,1,20])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk6_ok : pChunk6.all (checkT table) = true := by decide +kernel
def pChunk7 : List TableRow := [(225,5,[0,0,0,0,1,11]), (226,10,[0,1,1,1,1,4]), (227,11,[0,0,0,1,1,2,2]), (228,6,[0,2,41]), (229,3,[0,1,2,17]), (230,5,[0,5,19]), (231,2,[0,0,1,2,10]), (232,2,[0,0,3,18]), (233,6,[0,1,64]), (234,3,[0,0,0,51]), (235,2,[0,0,92]), (236,3,[0,1,2,2,5]), (237,2,[0,0,6,9]), (238,2,[0,8,13]), (239,5,[0,0,0,1,22]), (240,2,[0,155]), (241,7,[0,156]), (242,5,[0,158]), (243,2,[0,0,4,14]), (244,3,[0,0,0,0,0,2,5]), (245,5,[0,3,34]), (246,2,[0,161]), (247,7,[0,2,46]), (248,2,[0,1,2,19]), (249,10,[0,0,0,1,23]), (250,2,[0,0,2,27]), (251,3,[0,0,0,56]), (252,23,[0,0,0,0,1,1,1,2]), (253,2,[0,0,3,21]), (254,2,[0,0,1,2,11]), (255,2,[0,4,26]), (256,19,[0,1,1,30])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk7_ok : pChunk7.all (checkT table) = true := by decide +kernel
def pChunk8 : List TableRow := [(257,5,[0,0,0,3,12]), (258,2,[0,3,38]), (259,7,[0,0,1,1,2,5]), (260,3,[0,1,6,8]), (261,13,[0,2,2,14]), (262,3,[0,0,2,3,6]), (263,2,[0,0,1,45]), (264,3,[0,0,0,5,8]), (265,11,[0,4,28]), (266,3,[0,0,0,0,35]), (267,5,[0,180]), (268,2,[0,181]), (269,2,[0,1,1,32]), (270,5,[0,0,0,1,26]), (271,2,[0,0,110]), (272,2,[0,2,4,8]), (273,2,[0,0,3,3,5]), (274,6,[0,1,2,2,6]), (275,2,[0,0,1,1,19]), (276,2,[0,185]), (277,3,[0,1,1,1,3,3]), (278,3,[0,0,0,0,0,22]), (279,7,[0,1,2,23]), (280,19,[0,0,0,0,0,0,0,1,3]), (281,2,[0,0,118]), (282,2,[0,1,4,12]), (283,5,[0,0,0,1,29]), (284,3,[0,1,1,35]), (285,6,[0,0,1,49]), (286,3,[0,0,0,0,0,0,13]), (287,3,[0,1,88]), (288,3,[0,0,0,68])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk8_ok : pChunk8.all (checkT table) = true := by decide +kernel
def pChunk9 : List TableRow := [(289,6,[0,1,1,2,10]), (290,2,[0,1,90]), (291,5,[0,0,0,0,1,16]), (292,2,[0,3,3,9]), (293,11,[0,0,0,1,3,6]), (294,7,[0,197]), (295,5,[0,1,5,11]), (296,5,[0,0,1,1,1,1,1,1]), (297,5,[0,3,4,7]), (298,13,[0,0,0,1,1,12]), (299,2,[0,201]), (300,10,[0,1,1,1,2,4]), (301,14,[0,0,0,1,2,2,2]), (302,2,[0,2,3,13]), (303,2,[0,0,1,4,8]), (304,11,[0,0,0,1,30]), (305,6,[0,1,1,1,1,7]), (306,2,[0,8,18]), (307,7,[0,0,0,0,1,2,5]), (308,3,[0,0,0,0,0,0,3,3]), (309,2,[0,1,1,1,16]), (310,2,[0,212]), (311,3,[0,0,0,78]), (312,10,[0,0,2,3,8]), (313,2,[0,1,7,9]), (314,2,[0,4,35]), (315,3,[0,0,0,0,0,0,0,0,5]), (316,2,[0,3,51]), (317,22,[0,0,0,0,0,1,2,3]), (318,5,[0,0,1,59]), (319,3,[0,0,3,4,4]), (320,2,[0,0,1,61])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk9_ok : pChunk9.all (checkT table) = true := by decide +kernel
def pChunk10 : List TableRow := [(321,17,[0,0,0,1,1,3,3]), (322,2,[0,9,17]), (323,7,[0,0,1,2,16]), (324,2,[0,0,3,30]), (325,2,[0,0,2,40]), (326,2,[0,0,1,3,13]), (327,2,[0,0,1,1,25]), (328,2,[0,0,147]), (329,2,[0,0,1,1,26]), (330,3,[0,0,0,0,2,14]), (331,3,[0,0,2,42]), (332,2,[0,2,2,3,4]), (333,13,[0,2,6,8]), (334,2,[0,237]), (335,6,[0,1,117]), (336,2,[0,0,6,16]), (337,3,[0,1,4,17]), (338,3,[0,0,0,96]), (339,2,[0,2,79]), (340,2,[0,0,1,4,10]), (341,5,[0,242]), (342,2,[0,243]), (343,2,[0,1,7,11]), (344,3,[0,1,1,2,14]), (345,5,[0,0,0,0,1,23]), (346,3,[0,1,3,26]), (347,10,[0,1,1,52]), (348,2,[0,0,165]), (349,2,[0,0,1,1,4,4]), (350,2,[0,0,167]), (351,14,[0,2,84]), (352,2,[0,0,171])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk10_ok : pChunk10.all (checkT table) = true := by decide +kernel
def pChunk11 : List TableRow := [(353,2,[0,0,172]), (354,3,[0,1,1,53]), (355,2,[0,1,5,16]), (356,2,[0,0,7,17]), (357,3,[0,0,0,0,0,0,20]), (358,17,[0,0,0,1,44]), (359,5,[0,0,3,5,5]), (360,2,[0,264]), (361,7,[0,265]), (362,3,[0,1,2,3,8]), (363,6,[0,0,1,79]), (364,13,[0,268]), (365,6,[0,2,6,9]), (366,2,[0,0,1,1,32]), (367,2,[0,0,1,3,16]), (368,2,[0,1,1,58]), (369,2,[0,2,2,25]), (370,2,[0,0,1,1,1,14]), (371,3,[0,0,0,2,30]), (372,19,[0,0,0,1,1,19]), (373,2,[0,10,22]), (374,6,[0,1,1,3,12]), (375,2,[0,2,4,14]), (376,2,[0,0,186]), (377,17,[0,0,0,1,3,10]), (378,7,[0,2,98]), (379,2,[0,0,2,55]), (380,3,[0,0,0,116]), (381,5,[0,4,52]), (382,2,[0,0,10,13]), (383,3,[0,1,1,3,13]), (384,3,[0,0,0,0,0,0,2,6])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk11_ok : pChunk11.all (checkT table) = true := by decide +kernel
def pChunk12 : List TableRow := [(385,2,[0,0,1,89]), (386,6,[0,0,1,1,2,10]), (387,2,[0,1,8,12]), (388,2,[0,0,2,3,12]), (389,6,[0,1,2,43]), (390,31,[0,0,0,1,2,3,3]), (391,7,[0,0,0,0,0,0,1,10]), (392,2,[0,0,6,23]), (393,3,[0,0,0,0,0,42]), (394,2,[0,0,206]), (395,3,[0,0,2,63]), (396,2,[0,0,209]), (397,10,[0,0,1,1,2,2,3]), (398,2,[0,9,28]), (399,10,[0,0,0,0,0,0,1,1,4]), (400,13,[0,4,6,6]), (401,2,[0,1,163]), (402,2,[0,0,211]), (403,3,[0,0,0,132]), (404,7,[0,0,0,0,1,1,1,1,2]), (405,3,[0,0,0,134]), (406,14,[0,0,2,3,14]), (407,2,[0,0,1,3,21]), (408,2,[0,0,2,2,18]), (409,2,[0,319]), (410,2,[0,0,1,2,29]), (411,3,[0,1,1,74]), (412,2,[0,0,1,102]), (413,2,[0,8,35]), (414,2,[0,2,6,12]), (415,5,[0,0,1,4,15]), (416,5,[0,0,0,0,1,1,3,3])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk12_ok : pChunk12.all (checkT table) = true := by decide +kernel
def pChunk13 : List TableRow := [(417,2,[0,0,225]), (418,3,[0,0,0,0,2,23]), (419,2,[0,2,125]), (420,2,[0,0,4,38]), (421,7,[0,0,0,1,62]), (422,3,[0,0,0,148]), (423,2,[0,8,37]), (424,2,[0,0,2,5,9]), (425,2,[0,0,1,111]), (426,2,[0,1,3,41]), (427,17,[0,0,0,0,0,0,0,0,0,1,2]), (428,5,[0,332]), (429,3,[0,0,0,154]), (430,5,[0,333]), (431,2,[0,0,2,2,21]), (432,2,[0,16,18]), (433,6,[0,1,2,2,15]), (434,5,[0,0,0,1,1,1,11]), (435,2,[0,0,3,6,6]), (436,11,[0,2,133]), (437,2,[0,338]), (438,3,[0,1,190]), (439,6,[0,0,1,123]), (440,5,[0,17,19]), (441,15,[0,0,0,2,3,10]), (442,2,[0,348]), (443,2,[0,1,1,2,24]), (444,3,[0,0,0,0,100]), (445,3,[0,0,0,0,3,21]), (446,3,[0,1,3,46]), (447,3,[0,1,201]), (448,3,[0,0,0,7,16])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk13_ok : pChunk13.all (checkT table) = true := by decide +kernel
def pChunk14 : List TableRow := [(449,2,[0,1,2,5,8]), (450,2,[0,0,11,17]), (451,7,[0,0,0,1,5,9]), (452,2,[0,3,114]), (453,6,[0,0,1,130]), (454,2,[0,0,2,90]), (455,2,[0,0,1,1,1,1,9]), (456,3,[0,0,5,41]), (457,3,[0,0,0,0,0,0,0,0,11]), (458,7,[0,3,119]), (459,2,[0,2,5,20]), (460,2,[0,0,1,1,1,23]), (461,2,[0,1,3,49]), (462,3,[0,1,1,2,27]), (463,11,[0,2,4,23]), (464,10,[0,0,1,1,1,3,5]), (465,2,[0,4,4,12]), (466,3,[0,0,0,6,20]), (467,3,[0,0,2,95]), (468,5,[0,369]), (469,2,[0,11,32]), (470,6,[0,2,157]), (471,3,[0,0,0,0,0,0,37]), (472,3,[0,0,0,0,0,3,14]), (473,5,[0,381]), (474,3,[0,1,1,2,3,6]), (475,2,[0,0,283]), (476,2,[0,0,1,2,41]), (477,2,[0,1,228]), (478,2,[0,384]), (479,2,[0,1,1,2,4,4]), (480,5,[0,8,52])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk14_ok : pChunk14.all (checkT table) = true := by decide +kernel
def pChunk15 : List TableRow := [(481,13,[0,0,0,1,89]), (482,5,[0,3,4,20]), (483,3,[0,0,0,3,3,9]), (484,2,[0,0,295]), (485,3,[0,1,7,26]), (486,3,[0,0,0,203]), (487,2,[0,0,5,49]), (488,2,[0,0,7,36]), (489,13,[0,0,0,0,1,53]), (490,2,[0,0,303]), (491,3,[0,0,0,0,0,0,0,2,7]), (492,2,[0,2,2,2,3,3]), (493,2,[0,0,1,158]), (494,26,[0,1,2,3,16]), (495,13,[0,0,0,0,1,3,11]), (496,23,[0,6,72]), (497,3,[0,1,1,2,33]), (498,2,[0,396]), (499,13,[0,0,0,1,1,40]), (500,14,[0,0,1,8,14]), (501,3,[0,1,5,5,5]), (502,3,[0,0,0,0,0,3,16]), (503,2,[0,0,313]), (504,2,[0,1,1,2,34]), (505,6,[0,0,1,6,18]), (506,2,[0,418]), (507,3,[0,0,0,0,0,86]), (508,5,[0,0,1,1,78]), (509,5,[0,4,117]), (510,2,[0,0,327]), (511,6,[0,0,0,0,0,2,3,5]), (512,2,[0,420])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk15_ok : pChunk15.all (checkT table) = true := by decide +kernel
def pChunk16 : List TableRow := [(513,10,[0,1,2,93]), (514,2,[0,0,2,4,18]), (515,3,[0,1,1,134]), (516,2,[0,424]), (517,3,[0,0,0,5,34]), (518,6,[0,0,1,2,3,11]), (519,5,[0,430]), (520,2,[0,1,3,73]), (521,13,[0,2,209]), (522,6,[0,0,0,0,0,2,26]), (523,3,[0,0,0,243]), (524,2,[0,0,3,106]), (525,3,[0,0,0,247]), (526,2,[0,2,221]), (527,2,[0,5,115]), (528,3,[0,0,4,76]), (529,5,[0,0,0,0,1,1,3,6]), (530,5,[0,440]), (531,3,[0,1,1,1,1,28]), (532,5,[0,9,62]), (533,2,[0,1,300]), (534,2,[0,0,3,3,3,5]), (535,11,[0,0,0,1,1,1,22]), (536,2,[0,450]), (537,3,[0,0,0,258]), (538,2,[0,1,10,25]), (539,5,[0,3,6,21]), (540,2,[0,0,358]), (541,13,[0,458]), (542,2,[0,1,310]), (543,11,[0,5,127]), (544,2,[0,0,1,1,1,40])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk16_ok : pChunk16.all (checkT table) = true := by decide +kernel
def pChunk17 : List TableRow := [(545,5,[0,11,55]), (546,13,[0,1,1,2,3,10]), (547,12,[0,1,2,8,9]), (548,2,[0,467]), (549,3,[0,0,0,0,7,18]), (550,5,[0,1,7,40]), (551,2,[0,0,3,126]), (552,2,[0,1,1,1,1,1,13]), (553,2,[0,472]), (554,13,[0,0,0,0,1,1,1,3,3]), (555,2,[0,0,20,20]), (556,2,[0,0,6,65]), (557,2,[0,0,1,227]), (558,5,[0,478]), (559,2,[0,2,14,14]), (560,2,[0,0,385]), (561,2,[0,0,11,35]), (562,2,[0,0,1,2,5,9]), (563,6,[0,0,0,0,2,3,12]), (564,14,[0,0,0,0,0,0,1,2,2,2]), (565,3,[0,1,1,2,57]), (566,2,[0,4,4,25]), (567,2,[0,1,339]), (568,2,[0,3,12,13]), (569,2,[0,0,1,246]), (570,7,[0,0,1,2,81]), (571,6,[0,0,1,1,2,4,5]), (572,3,[0,1,2,2,39]), (573,3,[0,0,0,0,2,3,14]), (574,3,[0,0,0,0,5,30]), (575,10,[0,0,0,0,1,101]), (576,7,[0,2,2,3,3,4])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk17_ok : pChunk17.all (checkT table) = true := by decide +kernel
def pChunk18 : List TableRow := [(577,2,[0,2,4,53]), (578,6,[0,0,0,0,0,0,0,5,6]), (579,3,[0,0,0,0,0,2,41]), (580,2,[0,1,365]), (581,13,[0,2,10,24]), (582,5,[0,0,0,1,1,81]), (583,3,[0,0,0,0,0,2,43]), (584,6,[0,1,1,2,68]), (585,6,[0,0,1,7,32]), (586,2,[0,0,434]), (587,13,[0,0,0,1,3,42]), (588,5,[0,10,97]), (589,2,[0,523]), (590,17,[0,7,144]), (591,2,[0,2,4,63]), (592,3,[0,0,2,2,3,3,3]), (593,5,[0,13,78]), (594,7,[0,2,4,65]), (595,5,[0,6,160]), (596,3,[0,0,0,0,254]), (597,5,[0,0,0,1,202]), (598,2,[0,0,1,301]), (599,3,[0,0,0,0,0,0,103]), (600,5,[0,0,0,0,0,0,1,43]), (601,6,[0,1,1,1,1,1,3,4]), (602,14,[0,0,0,1,213]), (603,10,[0,0,0,0,1,1,1,3,5]), (604,2,[0,0,464]), (605,2,[0,0,2,237]), (606,2,[0,0,1,314]), (607,7,[0,3,3,4,11]), (608,2,[0,13,90])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk18_ok : pChunk18.all (checkT table) = true := by decide +kernel
def pChunk19 : List TableRow := [(609,22,[0,0,0,0,0,1,1,1,14]), (610,2,[0,1,1,3,6,7]), (611,3,[0,0,0,0,279]), (612,2,[0,0,2,4,45]), (613,2,[0,1,419]), (614,2,[0,0,481]), (615,2,[0,561]), (616,12,[0,1,1,8,28]), (617,3,[0,1,7,77]), (618,3,[0,1,3,8,14]), (619,3,[0,0,0,4,4,14]), (620,7,[0,0,0,0,1,2,42]), (621,2,[0,0,1,3,100]), (622,3,[0,1,431]), (623,11,[0,0,1,344]), (624,5,[0,8,170]), (625,2,[0,0,2,276]), (626,2,[0,0,500]), (627,7,[0,0,0,1,1,1,52]), (628,13,[0,2,7,58]), (629,5,[0,33,44]), (630,6,[0,2,2,168]), (631,2,[0,0,2,12,18]), (632,11,[0,0,0,0,1,173]), (633,3,[0,0,0,0,2,122]), (634,3,[0,1,1,307]), (635,19,[0,2,387]), (636,6,[0,1,15,41]), (637,3,[0,0,0,2,4,31]), (638,2,[0,1,462]), (639,2,[0,0,2,3,80]), (640,5,[0,0,1,1,1,100])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk19_ok : pChunk19.all (checkT table) = true := by decide +kernel
def pChunk20 : List TableRow := [(641,6,[0,0,0,2,3,3,10]), (642,3,[0,0,0,0,335]), (643,2,[0,0,1,6,64]), (644,5,[0,11,142]), (645,10,[0,1,1,2,3,26]), (646,5,[0,3,357]), (647,2,[0,1,14,50]), (648,2,[0,1,480]), (649,2,[0,0,1,18,22]), (650,7,[0,590]), (651,5,[0,0,0,0,1,1,3,18]), (652,6,[0,0,1,2,172]), (653,10,[0,2,5,8,8]), (654,3,[0,0,0,0,346]), (655,2,[0,1,1,3,7,9]), (656,14,[0,0,0,1,1,1,2,2,5]), (657,3,[0,0,0,445]), (658,44,[0,0,0,0,1,2,5,8]), (659,11,[0,22,83]), (660,3,[0,1,1,1,191]), (661,5,[0,27,69]), (662,5,[0,0,1,8,59]), (663,6,[0,0,1,1,5,38]), (664,5,[0,0,0,1,1,167]), (665,6,[0,1,1,351]), (666,3,[0,1,3,10,17]), (667,5,[0,5,11,22]), (668,3,[0,1,13,63]), (669,11,[0,0,0,0,1,1,1,1,1,1,3]), (670,2,[0,0,24,46]), (671,5,[0,3,3,138]), (672,5,[0,1,7,126])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk20_ok : pChunk20.all (checkT table) = true := by decide +kernel
def pChunk21 : List TableRow := [(673,11,[0,1,20,44]), (674,7,[0,5,6,45]), (675,2,[0,0,1,1,267]), (676,7,[0,615]), (677,2,[0,1,2,9,26]), (678,3,[0,0,0,0,0,292]), (679,2,[0,0,1,7,79]), (680,2,[0,9,214]), (681,3,[0,0,0,0,0,0,200]), (682,5,[0,0,1,1,1,1,6,6]), (683,3,[0,1,2,308]), (684,5,[0,0,0,0,1,4,40]), (685,2,[0,0,2,3,119]), (686,2,[0,1,11,84]), (687,6,[0,2,8,82]), (688,7,[0,0,1,1,1,2,4,6]), (689,5,[0,0,0,1,350]), (690,2,[0,3,423]), (691,5,[0,0,3,9,31]), (692,3,[0,1,1,1,238]), (693,5,[0,0,0,1,354]), (694,11,[0,1,3,3,73]), (695,3,[0,0,0,0,2,195]), (696,2,[0,0,3,13,24]), (697,19,[0,0,0,0,0,0,1,1,3,9]), (698,2,[0,1,2,4,7,7]), (699,2,[0,0,1,1,5,54]), (700,3,[0,1,7,164]), (701,3,[0,0,0,0,21,24]), (702,2,[0,1,2,342]), (703,3,[0,0,0,0,433]), (704,5,[0,644])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk21_ok : pChunk21.all (checkT table) = true := by decide +kernel
def pChunk22 : List TableRow := [(705,11,[0,2,2,6,35]), (706,2,[0,8,290]), (707,3,[0,1,5,220]), (708,5,[0,0,0,1,11,34]), (709,2,[0,1,2,2,9,10]), (710,3,[0,1,4,245]), (711,2,[0,0,8,204]), (712,2,[0,0,1,1,333]), (713,2,[0,657]), (714,2,[0,2,3,8,23]), (715,11,[0,0,0,1,5,88]), (716,3,[0,1,3,14,20]), (717,6,[0,0,0,0,2,8,21]), (718,2,[0,0,1,2,4,5,6]), (719,3,[0,1,2,5,75]), (720,3,[0,1,1,3,6,19]), (721,3,[0,1,14,99]), (722,6,[0,1,2,3,124]), (723,3,[0,0,2,428]), (724,5,[0,0,1,3,13,13]), (725,5,[0,0,0,4,6,27]), (726,6,[0,1,575]), (727,3,[0,1,1,452]), (728,5,[0,671]), (729,3,[0,1,1,5,7,11]), (730,23,[0,32,107]), (731,6,[0,0,1,1,3,4,17]), (732,2,[0,0,613]), (733,2,[0,0,1,512]), (734,17,[0,2,531]), (735,11,[0,2,2,322]), (736,2,[0,0,1,1,1,1,1,1,1,1,3])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk22_ok : pChunk22.all (checkT table) = true := by decide +kernel
def pChunk23 : List TableRow := [(737,5,[0,680]), (738,3,[0,1,2,2,5,24]), (739,2,[0,0,1,5,179]), (740,3,[0,1,4,13,18]), (741,2,[0,0,3,7,7,7]), (742,3,[0,1,25,65]), (743,2,[0,0,7,274]), (744,2,[0,1,32,51]), (745,2,[0,0,3,416]), (746,6,[0,0,0,0,0,0,0,3,5,6]), (747,7,[0,1,2,410]), (748,3,[0,0,0,0,2,273]), (749,2,[0,0,1,1,5,84]), (750,2,[0,0,2,2,2,3,16]), (751,3,[0,1,593]), (752,2,[0,0,2,473]), (753,2,[0,1,4,318]), (754,2,[0,0,1,539]), (755,5,[0,1,13,143]), (756,3,[0,0,0,0,0,418]), (757,5,[0,3,524]), (758,3,[0,0,0,8,186]), (759,3,[0,1,2,2,215]), (760,7,[0,0,0,0,1,15,24]), (761,5,[0,0,0,0,0,1,1,140]), (762,3,[0,1,3,391]), (763,2,[0,0,13,200]), (764,3,[0,1,1,1,2,152]), (765,2,[0,1,1,508]), (766,3,[0,0,0,0,0,7,82]), (767,2,[0,0,2,4,6,19]), (768,10,[0,0,0,0,0,0,0,0,0,0,1,3,5])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk23_ok : pChunk23.all (checkT table) = true := by decide +kernel
def pChunk24 : List TableRow := [(769,5,[0,8,399]), (770,7,[0,0,1,1,1,2,99]), (771,2,[0,0,2,2,11,21]), (772,6,[0,0,1,3,4,65]), (773,2,[0,0,1,1,1,3,78]), (774,2,[0,1,1,529]), (775,2,[0,0,662]), (776,5,[0,1,3,7,76]), (777,5,[0,0,1,5,240]), (778,2,[0,3,5,11,14]), (779,2,[0,0,666]), (780,2,[0,1,1,25,41]), (781,2,[0,1,4,371]), (782,2,[0,1,1,1,398]), (783,11,[0,0,0,0,1,3,6,17]), (784,3,[0,0,0,619]), (785,11,[0,0,0,1,517]), (786,3,[0,1,5,6,59]), (787,10,[0,0,1,1,2,9,20]), (788,11,[0,0,1,2,2,2,54]), (789,15,[0,0,1,1,5,137]), (790,5,[0,0,0,0,0,1,1,1,1,35]), (791,2,[0,10,400]), (792,3,[0,1,1,2,5,67]), (793,11,[0,3,13,116]), (794,10,[0,0,0,1,1,1,3,57]), (795,7,[0,4,6,168]), (796,3,[0,1,2,6,132]), (797,6,[0,0,1,2,415]), (798,2,[0,0,1,2,417]), (799,2,[0,10,414]), (800,3,[0,0,0,2,479])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk24_ok : pChunk24.all (checkT table) = true := by decide +kernel
def pChunk25 : List TableRow := [(801,11,[0,0,0,0,1,1,2,108]), (802,2,[0,1,1,1,1,285]), (803,5,[0,35,201]), (804,11,[0,0,0,0,0,0,0,0,1,1,44]), (805,13,[0,2,618]), (806,3,[0,0,0,2,3,4,34]), (807,2,[0,0,1,1,15,52]), (808,2,[0,0,1,6,10,20]), (809,7,[0,3,32,52]), (810,2,[0,0,1,1,12,65]), (811,3,[0,1,2,521]), (812,3,[0,1,7,343]), (813,2,[0,0,699]), (814,12,[0,1,2,4,205]), (815,3,[0,0,0,653]), (816,5,[0,5,25,46]), (817,3,[0,1,1,1,1,1,3,37]), (818,2,[0,0,8,12,35]), (819,5,[0,0,0,1,9,9,9]), (820,3,[0,0,0,661]), (821,2,[0,0,1,1,1,1,2,3,15]), (822,22,[0,0,1,623]), (823,7,[0,1,2,5,7,22]), (824,3,[0,1,14,253]), (825,5,[0,1,5,5,110]), (826,2,[0,1,8,356]), (827,2,[0,1,38,115]), (828,2,[0,0,2,589]), (829,2,[0,0,731]), (830,3,[0,1,2,562]), (831,2,[0,1,57,81]), (832,2,[0,4,584])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk25_ok : pChunk25.all (checkT table) = true := by decide +kernel
def pChunk26 : List TableRow := [(833,3,[0,0,0,0,0,6,7,18]), (834,2,[0,1,698]), (835,5,[0,5,577]), (836,3,[0,1,22,203]), (837,2,[0,1,702]), (838,2,[0,0,6,10,71]), (839,5,[0,0,1,3,451]), (840,2,[0,1,36,135]), (841,2,[0,0,4,6,160]), (842,5,[0,0,1,1,558]), (843,7,[0,1,2,22,65]), (844,2,[0,1,1,1,515]), (845,11,[0,0,0,1,2,3,152]), (846,2,[0,22,362]), (847,2,[0,0,52,139]), (848,3,[0,0,0,0,627]), (849,3,[0,1,7,421]), (850,2,[0,1,713]), (851,13,[0,0,0,1,1,2,262]), (852,13,[0,2,3,3,226]), (853,5,[0,1,46,121]), (854,5,[0,0,1,11,238]), (855,5,[0,54,223]), (856,5,[0,803]), (857,17,[0,2,677]), (858,13,[0,0,0,0,0,0,1,361]), (859,31,[0,0,0,1,1,1,1,1,1,1,1,7]), (860,3,[0,1,3,564]), (861,2,[0,0,1,31,113]), (862,14,[0,0,0,0,1,1,2,2,59]), (863,2,[0,5,604]), (864,3,[0,1,13,335])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk26_ok : pChunk26.all (checkT table) = true := by decide +kernel
def pChunk27 : List TableRow := [(865,2,[0,0,1,1,579]), (866,3,[0,0,0,64,80]), (867,2,[0,3,3,4,4,23]), (868,2,[0,1,735]), (869,7,[0,0,0,0,1,4,8,23]), (870,3,[0,1,1,1,549]), (871,2,[0,0,1,1,5,8,26]), (872,2,[0,0,1,679]), (873,10,[0,0,0,0,0,0,1,390]), (874,3,[0,1,738]), (875,3,[0,0,0,0,658]), (876,3,[0,1,7,18,36]), (877,2,[0,1,2,608]), (878,3,[0,1,748]), (879,3,[0,1,749]), (880,5,[0,13,511]), (881,11,[0,0,0,0,1,2,6,64]), (882,2,[0,0,1,2,2,347]), (883,5,[0,1,7,23,31]), (884,2,[0,1,6,501]), (885,2,[0,0,65,162]), (886,3,[0,1,3,588]), (887,3,[0,1,1,1,569]), (888,2,[0,0,4,5,264]), (889,2,[0,1,38,192]), (890,3,[0,1,5,534]), (891,3,[0,1,1,663]), (892,5,[0,0,0,0,0,1,1,368]), (893,13,[0,2,6,15,37]), (894,6,[0,1,761]), (895,31,[0,0,0,1,1,2,8,40]), (896,6,[0,0,1,2,4,10,20])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk27_ok : pChunk27.all (checkT table) = true := by decide +kernel
def pChunk28 : List TableRow := [(897,2,[0,1,3,597]), (898,3,[0,0,0,11,369]), (899,2,[0,1,7,505]), (900,2,[0,2,2,586]), (901,3,[0,1,1,2,536]), (902,2,[0,848]), (903,2,[0,0,2,5,408]), (904,5,[0,0,0,0,1,3,378]), (905,2,[0,0,802]), (906,2,[0,0,7,9,132]), (907,5,[0,0,1,1,33,71]), (908,3,[0,1,28,288]), (909,2,[0,2,2,7,7,25]), (910,2,[0,0,808]), (911,2,[0,1,774]), (912,3,[0,1,6,10,105]), (913,2,[0,1,5,14,97]), (914,3,[0,1,4,4,7,33]), (915,7,[0,0,0,0,0,0,1,2,241]), (916,2,[0,28,454]), (917,5,[0,863]), (918,11,[0,0,0,1,13,239]), (919,10,[0,1,3,4,352]), (920,13,[0,0,1,3,4,263]), (921,10,[0,0,1,2,38,48]), (922,5,[0,1,3,4,17,22]), (923,5,[0,0,0,0,0,0,0,0,1,305]), (924,2,[0,1,1,1,2,446]), (925,10,[0,0,0,1,3,3,4,42]), (926,3,[0,1,796]), (927,41,[0,2,5,19,56]), (928,2,[0,0,1,41,174])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk28_ok : pChunk28.all (checkT table) = true := by decide +kernel
def pChunk29 : List TableRow := [(929,3,[0,1,797]), (930,5,[0,0,0,0,0,0,1,4,179]), (931,5,[0,0,0,1,1,1,1,12,24]), (932,6,[0,1,3,4,13,31]), (933,5,[0,1,800]), (934,5,[0,1,801]), (935,5,[0,0,0,1,1,601]), (936,3,[0,1,1,17,269]), (937,14,[0,0,1,3,4,4,56]), (938,2,[0,0,1,756]), (939,5,[0,1,13,477]), (940,3,[0,1,811]), (941,2,[0,0,3,8,12,28]), (942,5,[0,1,104,135]), (943,10,[0,0,0,1,23,190]), (944,3,[0,1,1,7,444]), (945,3,[0,0,0,17,394]), (946,6,[0,0,1,1,1,1,1,2,112]), (947,2,[0,2,11,439]), (948,3,[0,1,2,693]), (949,3,[0,0,0,0,747]), (950,5,[0,1,58,237]), (951,10,[0,0,0,0,0,1,591]), (952,5,[0,1,6,6,8,22]), (953,2,[0,4,721]), (954,5,[0,0,0,1,1,1,1,376]), (955,6,[0,1,818]), (956,10,[0,0,0,1,44,124]), (957,5,[0,1,4,628]), (958,5,[0,0,1,769]), (959,2,[0,0,1,1,15,230]), (960,13,[0,0,0,0,1,1,1,1,2,2,28])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk29_ok : pChunk29.all (checkT table) = true := by decide +kernel
def pChunk30 : List TableRow := [(961,2,[0,1,1,746]), (962,2,[0,1,823]), (963,2,[0,0,1,10,465]), (964,2,[0,1,1,2,5,9,28]), (965,5,[0,1,1,20,294]), (966,2,[0,36,490]), (967,3,[0,1,25,397]), (968,2,[0,0,1,1,2,5,8,19]), (969,2,[0,1,43,316]), (970,7,[0,0,0,0,1,1,1,453]), (971,3,[0,1,4,36,75]), (972,5,[0,0,1,26,312]), (973,5,[0,1,48,299]), (974,5,[0,1,1,754]), (975,12,[0,1,2,711]), (976,3,[0,1,11,15,70]), (977,5,[0,1,11,537]), (978,10,[0,1,1,2,5,325]), (979,3,[0,1,1,1,665]), (980,11,[0,0,0,1,2,5,286]), (981,3,[0,1,28,412]), (982,3,[0,1,2,7,432]), (983,3,[0,1,31,388]), (984,2,[0,1,1,15,363]), (985,2,[0,2,16,437]), (986,2,[0,2,3,655]), (987,5,[0,0,1,30,311]), (988,6,[0,1,847]), (989,5,[0,927]), (990,3,[0,1,15,17,54]), (991,6,[0,1,3,6,8,64]), (992,6,[0,1,851])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk30_ok : pChunk30.all (checkT table) = true := by decide +kernel
def pChunk31 : List TableRow := [(993,2,[0,0,2,23,298]), (994,3,[0,0,0,2,2,574]), (995,2,[0,1,2,734]), (996,5,[0,0,0,0,0,0,0,0,0,0,1,224]), (997,11,[0,0,0,0,0,1,3,3,7,17]), (998,3,[0,1,8,607]), (999,5,[0,0,0,0,1,7,392]), (1000,5,[0,0,0,0,0,1,637]), (1001,2,[0,3,793]), (1002,2,[0,1,3,11,329]), (1003,3,[0,1,3,710]), (1004,2,[0,1,8,611]), (1005,3,[0,1,11,13,111]), (1006,5,[0,0,0,1,5,544]), (1007,3,[0,1,3,716]), (1008,3,[0,1,23,483]), (1009,11,[0,0,1,3,35,91]), (1010,5,[0,1,5,664]), (1011,5,[0,1,3,3,554]), (1012,2,[0,0,1,13,491]), (1013,2,[0,1,93,250]), (1014,3,[0,1,3,720]), (1015,3,[0,1,3,13,323]), (1016,5,[0,1,7,634]), (1017,6,[0,2,3,25,146]), (1018,2,[0,0,1,3,5,18,23]), (1019,3,[0,1,4,687]), (1020,3,[0,1,3,4,17,50]), (1021,7,[0,2,7,22,80]), (1022,3,[0,1,32,435]), (1023,5,[0,0,0,1,3,606]), (1024,5,[0,1,3,726])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk31_ok : pChunk31.all (checkT table) = true := by decide +kernel
def pChunk32 : List TableRow := [(1025,13,[0,0,0,1,2,635]), (1026,3,[0,1,3,729]), (1027,2,[0,1,74,304]), (1028,5,[0,0,0,1,772]), (1029,2,[0,1,1,5,35,45]), (1030,3,[0,1,1,7,14,84]), (1031,6,[0,1,6,654]), (1032,3,[0,1,3,3,3,320]), (1033,3,[0,1,2,2,4,4,78]), (1034,13,[0,0,0,1,1,1,4,11,22]), (1035,6,[0,1,2,2,2,4,9,10]), (1036,2,[0,1,2,2,4,5,69]), (1037,2,[0,0,1,50,283]), (1038,3,[0,1,881]), (1039,5,[0,0,0,0,0,1,6,359]), (1040,3,[0,1,110,246]), (1041,5,[0,1,882]), (1042,3,[0,1,2,33,233]), (1043,11,[0,0,0,2,2,6,259]), (1044,15,[0,0,0,1,3,622]), (1045,5,[0,1,8,638]), (1046,2,[0,0,103,321]), (1047,5,[0,0,0,0,0,1,1,20,76]), (1048,2,[0,1,5,690]), (1049,3,[0,1,4,705]), (1050,6,[0,1,62,355]), (1051,2,[0,0,1,15,504]), (1052,5,[0,0,0,3,723]), (1053,3,[0,1,3,751]), (1054,2,[0,0,1,4,648]), (1055,3,[0,1,895]), (1056,5,[0,1,896])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk32_ok : pChunk32.all (checkT table) = true := by decide +kernel
def pChunk33 : List TableRow := [(1057,5,[0,0,1,838]), (1058,6,[0,0,1,2,18,256]), (1059,3,[0,1,1,6,581]), (1060,6,[0,0,1,2,7,21,26]), (1061,3,[0,1,42,436]), (1062,5,[0,0,1,841]), (1063,2,[0,0,1,3,19,210]), (1064,3,[0,1,20,556]), (1065,2,[0,0,1,1,767]), (1066,2,[0,1,1,2,2,555]), (1067,2,[0,0,1,1,1,2,6,161]), (1068,5,[0,1,26,520]), (1069,29,[0,1,901]), (1070,3,[0,1,1,11,513]), (1071,3,[0,1,1,1,7,7,96]), (1072,3,[0,1,1,816]), (1073,6,[0,1,7,674]), (1074,3,[0,0,0,74,314]), (1075,2,[0,1,2,4,19,82]), (1076,10,[0,1,5,7,411]), (1077,3,[0,1,22,550]), (1078,3,[0,0,0,0,2,703]), (1079,3,[0,1,145,234]), (1080,6,[0,1,2,2,6,336]), (1081,6,[0,2,44,382]), (1082,6,[0,0,1,1,2,639]), (1083,3,[0,0,0,0,0,2,5,370]), (1084,5,[0,0,0,1,49,236]), (1085,3,[0,1,118,278]), (1086,5,[0,0,0,0,0,0,1,6,315]), (1087,17,[0,0,0,0,0,0,0,0,1,2,2,102]), (1088,3,[0,1,50,429])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk33_ok : pChunk33.all (checkT table) = true := by decide +kernel
def pChunk34 : List TableRow := [(1089,3,[0,0,2,815]), (1090,5,[0,0,0,1,807]), (1091,2,[0,1,14,603]), (1092,11,[0,0,0,1,1,725]), (1093,3,[0,1,2,788]), (1094,5,[0,1,5,44,130]), (1095,2,[0,1,3,768]), (1096,3,[0,1,915]), (1097,3,[0,1,47,447]), (1098,10,[0,2,25,488]), (1099,2,[0,1,9,659]), (1100,13,[0,2,10,609]), (1101,5,[0,0,1,867]), (1102,5,[0,0,1,6,13,199]), (1103,5,[0,1017]), (1104,5,[0,1,1,1,758]), (1105,3,[0,1,3,776]), (1106,2,[0,1,187,222]), (1107,2,[0,1,2,14,456]), (1108,3,[0,0,0,20,30,40]), (1109,2,[0,1,1,1,3,38,46]), (1110,3,[0,1,921]), (1111,2,[0,1,3,8,11,75]), (1112,12,[0,1,2,809]), (1113,3,[0,1,2,20,402]), (1114,2,[0,1,1,6,620]), (1115,14,[0,1,2,2,683]), (1116,3,[0,1,3,782]), (1117,5,[0,1,16,610]), (1118,2,[0,0,1,1,1,2,5,10,18]), (1119,3,[0,1,1,2,2,23,72]), (1120,6,[0,1,1,2,71,87])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk34_ok : pChunk34.all (checkT table) = true := by decide +kernel
def pChunk35 : List TableRow := [(1121,2,[0,1,2,62,214]), (1122,2,[0,0,1,2,6,6,140]), (1123,7,[0,1,6,718]), (1124,13,[0,1,2,4,8,11,15]), (1125,2,[0,1,3,82,135]), (1126,11,[0,0,0,1,2,7,405]), (1127,2,[0,1,3,7,538]), (1128,2,[0,1,6,29,189]), (1129,3,[0,1,3,3,5,340]), (1130,2,[0,1,82,395]), (1131,3,[0,1,1,856]), (1132,6,[0,1,1,2,31,192]), (1133,6,[0,1,1,1,1,2,547]), (1134,2,[0,1,3,789]), (1135,10,[0,0,1,1,2,10,297]), (1136,2,[0,1,3,4,7,232]), (1137,3,[0,1,1,1,1,691]), (1138,7,[0,0,1,1,2,2,545]), (1139,11,[0,1,8,704]), (1140,2,[0,2,907]), (1141,2,[0,1,1,3,714]), (1142,2,[0,1,5,757]), (1143,2,[0,0,1,1,43,277]), (1144,7,[0,0,0,1,2,2,2,4,5,13]), (1145,2,[0,1,2,11,527]), (1146,11,[0,0,0,0,0,0,0,0,1,2,367]), (1147,3,[0,1,947]), (1148,2,[0,1,948]), (1149,2,[0,1,3,3,13,207]), (1150,5,[0,0,0,1,6,36,63]), (1151,2,[0,1,2,830]), (1152,2,[0,1,1,875])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk35_ok : pChunk35.all (checkT table) = true := by decide +kernel
def pChunk36 : List TableRow := [(1153,5,[0,1,1,4,42,100]), (1154,3,[0,1,78,441]), (1155,3,[0,1,5,24,289]), (1156,2,[0,1,25,594]), (1157,3,[0,1,960]), (1158,13,[0,2,9,23,135]), (1159,11,[0,1,1,2,7,495]), (1160,19,[0,1,2,2,2,2,9,44]), (1161,2,[0,0,1,111,291]), (1162,5,[0,1,121,379]), (1163,10,[0,0,1,2,7,19,57]), (1164,2,[0,1,964]), (1165,2,[0,1,1,1,45,244]), (1166,3,[0,1,1,2,23,293]), (1167,5,[0,1,968]), (1168,3,[0,1,7,12,364]), (1169,6,[0,1,2,4,10,257]), (1170,3,[0,1,2,842]), (1171,13,[0,0,0,0,1,1,2,32,51]), (1172,2,[0,1,33,578]), (1173,2,[0,1,76,469]), (1174,5,[0,1,10,30,159]), (1175,2,[0,1,1,888]), (1176,3,[0,1,17,652]), (1177,2,[0,1,975]), (1178,2,[0,1,3,26,389]), (1179,2,[0,1,978]), (1180,17,[0,0,0,1,1,1,2,7,181]), (1181,3,[0,1,980]), (1182,5,[0,1,20,640]), (1183,7,[0,1,3,6,6,249]), (1184,5,[0,0,0,1,3,3,559])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk36_ok : pChunk36.all (checkT table) = true := by decide +kernel
def pChunk37 : List TableRow := [(1185,3,[0,1,1,3,750]), (1186,11,[0,1,1,4,41,124]), (1187,2,[0,0,1,3,775]), (1188,28,[0,1,3,5,5,328]), (1189,5,[0,1,16,660]), (1190,5,[0,0,0,0,0,0,1,1,1,3,252]), (1191,3,[0,1,1,2,771]), (1192,3,[0,1,173,332]), (1193,7,[0,0,1,1,2,6,442]), (1194,3,[0,1,1,3,752]), (1195,3,[0,1,1,1,23,386]), (1196,13,[0,0,0,0,0,0,2,20,173]), (1197,7,[0,1,982]), (1198,2,[0,1,1,1,2,2,6,176]), (1199,3,[0,1,121,406]), (1200,3,[0,1,2,7,23,99]), (1201,15,[0,1,2,2,2,17,106]), (1202,5,[0,1,4,32,306]), (1203,3,[0,1,1,1,4,6,287]), (1204,11,[0,0,0,1,2,49,158]), (1205,3,[0,1,5,784]), (1206,5,[0,1,10,722]), (1207,2,[0,1,3,829]), (1208,3,[0,1,985]), (1209,3,[0,1,15,678]), (1210,3,[0,1,11,11,321]), (1211,29,[0,0,0,0,0,1,1,1,2,409]), (1212,6,[0,1,1,2,6,542]), (1213,2,[0,2,63,459]), (1214,3,[0,1,1,1,1,1,641]), (1215,5,[0,1,5,5,33,46]), (1216,7,[0,1,3,8,583])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk37_ok : pChunk37.all (checkT table) = true := by decide +kernel
def pChunk38 : List TableRow := [(1217,3,[0,1,1,902]), (1218,5,[0,1,250,259]), (1219,2,[0,1,1,2,22,337]), (1220,3,[0,1,3,17,485]), (1221,3,[0,1,51,553]), (1222,3,[0,1,9,732]), (1223,2,[0,1,1,49,422]), (1224,3,[0,1,5,75,160]), (1225,3,[0,1,1,1,15,478]), (1226,3,[0,1,1,124,262]), (1227,3,[0,1,993]), (1228,3,[0,1,994]), (1229,2,[0,1,1,3,3,598]), (1230,2,[0,1,995]), (1231,3,[0,1,134,404]), (1232,2,[0,1,1,905]), (1233,2,[0,1,4,116,126]), (1234,3,[0,1,4,25,362]), (1235,2,[0,1,5,6,565]), (1236,3,[0,1,1,1,1,11,383]), (1237,3,[0,1,3,35,380]), (1238,11,[0,0,0,0,1,1,3,8,200]), (1239,3,[0,1,1,7,689]), (1240,5,[0,1,39,596]), (1241,2,[0,1,3,3,3,6,8,14]), (1242,5,[0,0,0,0,0,1,792]), (1243,2,[0,1,5,62,217]), (1244,2,[0,1,1021]), (1245,14,[0,0,1,182,281]), (1246,5,[0,1,109,475]), (1247,2,[0,1,3,8,37,54]), (1248,3,[0,1,1025])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk38_ok : pChunk38.all (checkT table) = true := by decide +kernel
def pChunk39 : List TableRow := [(1249,3,[0,1,1,7,11,12,21]), (1250,2,[0,1,3,88,251]), (1251,5,[0,0,0,1,14,26,71]), (1252,3,[0,1,6,794]), (1253,2,[0,0,1,3,8,8,150]), (1254,2,[0,1,102,496]), (1255,2,[0,1,3,3,7,427]), (1256,2,[0,1,5,817]), (1257,3,[0,1,1,89,377]), (1258,5,[0,1,1033]), (1259,23,[0,1,6,799]), (1260,2,[0,1,3,16,532]), (1261,3,[0,1,5,8,36,36]), (1262,3,[0,1,1035]), (1263,2,[0,1,1036]), (1264,2,[0,1,10,53,153]), (1265,2,[0,1,3,6,12,206]), (1266,3,[0,1,1,1,3,4,8,91]), (1267,2,[0,1,3,871]), (1268,2,[0,1,1042]), (1269,5,[0,0,0,0,1,1,780]), (1270,3,[0,1,3,873]), (1271,6,[0,1,1043]), (1272,2,[0,0,1,20,631]), (1273,2,[0,1,1,935]), (1274,2,[0,1,120,486]), (1275,7,[0,0,0,1,21,571]), (1276,3,[0,1,242,334]), (1277,5,[0,0,0,1,916]), (1278,2,[0,0,1,13,685]), (1279,2,[0,1,5,825]), (1280,10,[0,0,0,0,0,1,7,24,58])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk39_ok : pChunk39.all (checkT table) = true := by decide +kernel
def pChunk40 : List TableRow := [(1281,10,[0,0,0,1,3,8,499]), (1282,3,[0,1,13,17,309]), (1283,3,[0,1,7,804]), (1284,2,[0,0,1,1,1,1,6,455]), (1285,5,[0,1,280,311]), (1286,5,[0,0,0,1,70,393]), (1287,3,[0,1,1,941]), (1288,2,[0,0,1,138,373]), (1289,3,[0,1,13,47,147]), (1290,5,[0,0,1,6,766]), (1291,2,[0,1,14,741]), (1292,2,[0,1,1,945]), (1293,2,[0,0,1,3,34,351]), (1294,7,[0,1,1058]), (1295,5,[0,1,1060]), (1296,5,[0,0,0,1,8,12,270]), (1297,3,[0,1,5,835]), (1298,2,[0,0,1,9,34,167]), (1299,3,[0,1,1,1,1,7,26,40]), (1300,2,[0,1,1,8,14,296]), (1301,2,[0,1,1066]), (1302,3,[0,1,4,852]), (1303,3,[0,1,1067]), (1304,3,[0,1,94,543]), (1305,3,[0,1,1,1,1,43,231]), (1306,3,[0,1,13,755]), (1307,2,[0,0,1,6,60,155]), (1308,2,[0,1,1,949]), (1309,5,[0,0,0,0,1,97,260]), (1310,3,[0,1,92,548]), (1311,6,[0,0,1,1,1,11,514]), (1312,6,[0,1,186,425])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk40_ok : pChunk40.all (checkT table) = true := by decide +kernel
def pChunk41 : List TableRow := [(1313,2,[0,1,1,951]), (1314,2,[0,1,11,16,353]), (1315,3,[0,1,5,839]), (1316,2,[0,0,1,989]), (1317,5,[0,0,0,1,10,668]), (1318,6,[0,1,15,19,277]), (1319,3,[0,1,9,65,165]), (1320,3,[0,1,3,15,576]), (1321,3,[0,1,1,4,773]), (1322,5,[0,0,0,1,209,211]), (1323,3,[0,1,36,643]), (1324,3,[0,1,10,84,126]), (1325,3,[0,1,189,426]), (1326,3,[0,1,1075]), (1327,3,[0,1,9,38,245]), (1328,2,[0,1,27,684]), (1329,2,[0,1,8,25,349]), (1330,3,[0,1,1078]), (1331,3,[0,1,21,706]), (1332,3,[0,1,102,535]), (1333,2,[0,1,1080]), (1334,5,[0,1,1,1,5,675]), (1335,3,[0,1,1,1,6,651]), (1336,10,[0,1,1,3,24,372]), (1337,2,[0,1,252,362]), (1338,10,[0,0,0,0,1,1,63,193]), (1339,2,[0,0,1,1,903]), (1340,5,[0,1,1,6,39,176]), (1341,2,[0,1,1,958]), (1342,2,[0,1,1081]), (1343,7,[0,0,0,0,0,0,1,7,530]), (1344,5,[0,1,296,326])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk41_ok : pChunk41.all (checkT table) = true := by decide +kernel
def pChunk42 : List TableRow := [(1345,3,[0,1,1082]), (1346,3,[0,1,1083]), (1347,2,[0,1,1,959]), (1348,3,[0,1,3,39,443]), (1349,3,[0,1,19,719]), (1350,11,[0,1,20,36,150]), (1351,5,[0,1,9,785]), (1352,3,[0,1,6,49,288]), (1353,3,[0,1,5,16,506]), (1354,3,[0,1,1087]), (1355,3,[0,1,18,727]), (1356,5,[0,1,38,646]), (1357,29,[0,1,275,345]), (1358,3,[0,1,249,372]), (1359,3,[0,1,1089]), (1360,3,[0,1,1,27,592]), (1361,2,[0,0,1,1,7,686]), (1362,2,[0,1,4,862]), (1363,2,[0,0,1,8,759]), (1364,3,[0,1,1,1,3,7,18,33]), (1365,6,[0,1,5,854]), (1366,6,[0,1,1,966]), (1367,2,[0,1,1,1,17,552]), (1368,2,[0,1,1093]), (1369,5,[0,1,10,40,246]), (1370,5,[0,0,0,0,0,1,3,4,457]), (1371,19,[0,1,11,777]), (1372,5,[0,0,0,1,5,8,463]), (1373,5,[0,1,3,11,617]), (1374,3,[0,1,6,833]), (1375,5,[0,0,0,1,11,667]), (1376,2,[0,0,1,4,13,497])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk42_ok : pChunk42.all (checkT table) = true := by decide +kernel
def pChunk43 : List TableRow := [(1377,2,[0,1,9,795]), (1378,5,[0,0,0,0,1,898]), (1379,2,[0,0,1,18,676]), (1380,5,[0,1,8,10,18,53]), (1381,7,[0,0,0,1,1,4,7,360]), (1382,2,[0,0,1,1,1,1,753]), (1383,2,[0,1,1098]), (1384,5,[0,0,0,1,4,25,284]), (1385,3,[0,1,1,5,9,474]), (1386,2,[0,0,1,182,366]), (1387,3,[0,1,3,3,763]), (1388,3,[0,1,5,6,633]), (1389,6,[0,1,1,79,468]), (1390,3,[0,1,1100]), (1391,5,[0,0,0,0,0,1,845]), (1392,3,[0,1,1,3,6,10,175]), (1393,2,[0,1,3,910]), (1394,3,[0,1,3,911]), (1395,3,[0,1,6,10,568]), (1396,6,[0,1,7,10,560]), (1397,2,[0,0,1,124,452]), (1398,2,[0,1,10,798]), (1399,2,[0,1,1107]), (1400,5,[0,1,1,3,5,5,8,37]), (1401,2,[0,0,1,1,7,696]), (1402,5,[0,0,1,6,791]), (1403,5,[0,1,6,91,218]), (1404,6,[0,1,1,983]), (1405,2,[0,1,33,64,64]), (1406,2,[0,1,25,709]), (1407,5,[0,0,1,4,8,576]), (1408,5,[0,1,3,3,42,200])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk43_ok : pChunk43.all (checkT table) = true := by decide +kernel
def pChunk44 : List TableRow := [(1409,7,[0,0,0,1,955]), (1410,2,[0,1,8,820]), (1411,5,[0,1,1,1,109,271]), (1412,17,[0,1,8,9,551]), (1413,5,[0,1,1112]), (1414,5,[0,0,0,1,4,778]), (1415,2,[0,0,1,1,121,317]), (1416,2,[0,1,1113]), (1417,3,[0,1,3,9,34,89]), (1418,2,[0,1,1115]), (1419,2,[0,0,1,1,3,8,15,58]), (1420,6,[0,1,1,1,12,602]), (1421,3,[0,1,324,336]), (1422,5,[0,0,0,0,0,1,857]), (1423,3,[0,1,1,3,14,509]), (1424,2,[0,0,1,1,924]), (1425,3,[0,1,12,17,388]), (1426,2,[0,1,6,850]), (1427,2,[0,1,89,585]), (1428,3,[0,1,11,790]), (1429,2,[0,1,21,736]), (1430,7,[0,0,0,1,188,285]), (1431,2,[0,0,1,11,744]), (1432,3,[0,1,14,26,302]), (1433,3,[0,1,1118]), (1434,3,[0,1,1,122,413]), (1435,3,[0,1,128,546]), (1436,3,[0,1,169,503]), (1437,2,[0,1,7,99,196]), (1438,2,[0,0,1,8,11,23,24]), (1439,3,[0,1,1119]), (1440,3,[0,1,3,6,36,131])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk44_ok : pChunk44.all (checkT table) = true := by decide +kernel
def pChunk45 : List TableRow := [(1441,3,[0,1,3,12,624]), (1442,3,[0,1,5,874]), (1443,2,[0,1,1120]), (1444,2,[0,1,3,10,12,219]), (1445,3,[0,1,198,470]), (1446,2,[0,1,1121]), (1447,2,[0,1,30,30,147]), (1448,3,[0,1,1,1,3,3,12,134]), (1449,5,[0,1,1122]), (1450,2,[0,1,1124]), (1451,2,[0,1,3,12,626]), (1452,3,[0,1,5,10,600]), (1453,3,[0,1,3,4,12,359]), (1454,2,[0,1,21,739]), (1455,2,[0,1,31,695]), (1456,3,[0,1,1126]), (1457,2,[0,1,1,3,8,12,129]), (1458,2,[0,1,146,522]), (1459,3,[0,1,7,24,438]), (1460,2,[0,1,6,855]), (1461,3,[0,1,5,5,6,8,49]), (1462,5,[0,1,6,40,374]), (1463,2,[0,0,1,1,1,853]), (1464,5,[0,1,5,12,580]), (1465,2,[0,0,1,9,12,407]), (1466,7,[0,0,0,0,0,0,0,1,760]), (1467,3,[0,1,1,13,701]), (1468,2,[0,0,1,24,669]), (1469,2,[0,1,22,743]), (1470,3,[0,1,4,893]), (1471,2,[0,0,1,6,8,551]), (1472,2,[0,1,1132])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk45_ok : pChunk45.all (checkT table) = true := by decide +kernel
def pChunk46 : List TableRow := [(1473,2,[0,1,1133]), (1474,2,[0,0,1,257,321]), (1475,5,[0,0,0,0,1,11,630]), (1476,3,[0,1,9,23,397]), (1477,2,[0,0,1,1046]), (1478,3,[0,1,54,642]), (1479,5,[0,1,1135]), (1480,5,[0,0,0,0,1,4,737]), (1481,5,[0,0,0,0,1,4,4,8,126]), (1482,3,[0,1,1,75,507]), (1483,29,[0,1,30,707]), (1484,2,[0,1,3,923]), (1485,2,[0,1,5,97,267]), (1486,5,[0,0,0,1,976]), (1487,3,[0,1,11,28,341]), (1488,3,[0,1,1,1001]), (1489,5,[0,0,1,6,9,526]), (1490,5,[0,0,1,3,18,533]), (1491,3,[0,1,1,5,69,182]), (1492,3,[0,1,4,6,7,14,25]), (1493,6,[0,1,1,1,1,3,3,6,128]), (1494,2,[0,0,1,43,612]), (1495,2,[0,1,29,41,136]), (1496,6,[0,1,194,489]), (1497,11,[0,0,0,1,3,822]), (1498,3,[0,1,1,17,681]), (1499,2,[0,1,6,860]), (1500,2,[0,0,1,5,828]), (1501,5,[0,1,3,8,29,151]), (1502,7,[0,0,0,0,1,4,4,532]), (1503,5,[0,0,0,1,1,1,12,21,34]), (1504,6,[0,0,1,1,3,78,159])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk46_ok : pChunk46.all (checkT table) = true := by decide +kernel
def pChunk47 : List TableRow := [(1505,2,[0,1,318,374]), (1506,7,[0,1,235,448]), (1507,3,[0,1,1138]), (1508,2,[0,1,12,40,263]), (1509,3,[0,1,4,900]), (1510,3,[0,1,5,886]), (1511,3,[0,1,6,7,629]), (1512,10,[0,0,0,0,1,24,563]), (1513,2,[0,1,1140]), (1514,3,[0,1,20,762]), (1515,6,[0,1,1144]), (1516,2,[0,1,208,487]), (1517,5,[0,1,29,728]), (1518,14,[0,1,7,21,494]), (1519,2,[0,1,12,805]), (1520,2,[0,1,10,821]), (1521,2,[0,1,6,141,184]), (1522,2,[0,0,1,1,946]), (1523,3,[0,1,1145]), (1524,11,[0,0,0,1,183,330]), (1525,3,[0,1,1146]), (1526,5,[0,1,4,33,498]), (1527,5,[0,0,0,1,12,697]), (1528,2,[0,1,5,897]), (1529,5,[0,0,1,9,781]), (1530,14,[0,1,1,54,570]), (1531,5,[0,0,0,1,988]), (1532,3,[0,1,11,11,510]), (1533,5,[0,0,1,88,557]), (1534,6,[0,1,4,909]), (1535,6,[0,1,1,9,9,10,54]), (1536,3,[0,1,9,11,540])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk47_ok : pChunk47.all (checkT table) = true := by decide +kernel
def pChunk48 : List TableRow := [(1537,2,[0,1,1151]), (1538,6,[0,1,177,528]), (1539,2,[0,1,8,21,482]), (1540,10,[0,0,0,1,45,572]), (1541,5,[0,1,36,708]), (1542,17,[0,1,1,1027]), (1543,2,[0,0,1,48,621]), (1544,5,[0,0,0,0,1,24,576]), (1545,2,[0,0,1,36,650]), (1546,5,[0,1,345,367]), (1547,11,[0,1,1158]), (1548,3,[0,1,1159]), (1549,2,[0,1,1160]), (1550,3,[0,1,1,13,730]), (1551,2,[0,1,1,1,123,317]), (1552,2,[0,0,1,10,13,16,33]), (1553,3,[0,1,1163]), (1554,5,[0,1,35,717]), (1555,5,[0,0,0,0,0,0,1,832]), (1556,2,[0,0,1,21,712]), (1557,5,[0,0,0,0,0,0,0,0,0,0,0,1,9,128]), (1558,3,[0,1,5,6,688]), (1559,3,[0,1,5,122,269]), (1560,2,[0,1,1,201,370]), (1561,5,[0,0,0,0,1,4,765]), (1562,5,[0,0,0,0,1,1,1,779]), (1563,2,[0,1,1166]), (1564,3,[0,1,5,906]), (1565,3,[0,1,6,11,599]), (1566,5,[0,0,0,1,41,587]), (1567,2,[0,1,66,656]), (1568,2,[0,0,1,8,814])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk48_ok : pChunk48.all (checkT table) = true := by decide +kernel
def pChunk49 : List TableRow := [(1569,5,[0,1,17,787]), (1570,10,[0,0,0,0,0,1,59,375]), (1571,3,[0,1,12,16,461]), (1572,2,[0,1,18,783]), (1573,3,[0,1,3,5,764]), (1574,3,[0,1,7,879]), (1575,6,[0,1,1,4,4,8,15,15]), (1576,2,[0,0,1,1,1,29,484]), (1577,2,[0,1,1169]), (1578,2,[0,1,1170]), (1579,2,[0,1,3,954]), (1580,2,[0,1,1,3,3,3,32,38]), (1581,3,[0,1,1171]), (1582,3,[0,1,255,471]), (1583,3,[0,1,3,193,266]), (1584,2,[0,1,205,518]), (1585,2,[0,1,3,10,694]), (1586,2,[0,1,1,106,502]), (1587,6,[0,1,1,1,3,78,151]), (1588,5,[0,1,1,3,40,401]), (1589,2,[0,1,38,715]), (1590,2,[0,1,3,75,449]), (1591,3,[0,1,8,866]), (1592,2,[0,1,12,77,202]), (1593,3,[0,1,3,4,22,331]), (1594,2,[0,1,1,1,60,460]), (1595,3,[0,1,1,1047]), (1596,5,[0,0,0,1,152,403]), (1597,5,[0,1,101,614]), (1598,3,[0,1,5,913]), (1599,3,[0,1,3,6,16,323]), (1600,2,[0,1,6,894])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk49_ok : pChunk49.all (checkT table) = true := by decide +kernel
def pChunk50 : List TableRow := [(1601,2,[0,1,18,64,178]), (1602,5,[0,1,1180]), (1603,2,[0,1,3,7,740]), (1604,3,[0,1,1,3,877]), (1605,7,[0,0,0,1,1,4,742]), (1606,2,[0,0,1,4,7,7,10,26]), (1607,2,[0,0,1,3,908]), (1608,2,[0,1,1,21,54,80]), (1609,2,[0,1,261,476]), (1610,5,[0,1,7,885]), (1611,3,[0,1,1,3,5,682]), (1612,11,[0,0,0,0,1,3,806]), (1613,6,[0,1,3,3,8,15,82]), (1614,2,[0,0,1,1103]), (1615,5,[0,1,4,5,72,93]), (1616,2,[0,1,3,35,566]), (1617,2,[0,1,1,1052]), (1618,3,[0,1,3,18,632]), (1619,13,[0,0,0,1,3,4,672]), (1620,2,[0,1,11,11,541]), (1621,2,[0,0,1,1,3,12,516]), (1622,5,[0,1,1,3,25,492]), (1623,11,[0,0,1,3,3,3,22,87]), (1624,3,[0,1,3,7,27,229]), (1625,5,[0,0,0,0,1,1,3,724]), (1626,2,[0,1,4,9,670]), (1627,2,[0,1,21,100,107]), (1628,2,[0,1,1191]), (1629,2,[0,1,1,4,846]), (1630,2,[0,0,1,1108]), (1631,3,[0,1,5,917]), (1632,3,[0,1,1193])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk50_ok : pChunk50.all (checkT table) = true := by decide +kernel
def pChunk51 : List TableRow := [(1633,5,[0,1,1,7,810]), (1634,3,[0,1,9,858]), (1635,3,[0,1,6,100,294]), (1636,2,[0,1,4,44,493]), (1637,3,[0,1,1,1,10,30,129]), (1638,5,[0,0,0,0,1,953]), (1639,3,[0,1,157,573]), (1640,3,[0,1,1196]), (1641,2,[0,1,1,1,1,859]), (1642,3,[0,1,1,5,12,527]), (1643,2,[0,1,4,11,649]), (1644,3,[0,1,1198]), (1645,13,[0,1,19,56,196]), (1646,2,[0,1,216,525]), (1647,2,[0,1,10,23,466]), (1648,5,[0,1,1200]), (1649,2,[0,1,1201]), (1650,12,[0,1,1,4,7,20,106]), (1651,5,[0,0,0,0,1,13,21,157]), (1652,3,[0,1,1204]), (1653,5,[0,1,8,92,272]), (1654,3,[0,1,4,20,595]), (1655,2,[0,1,16,813]), (1656,3,[0,1,149,582]), (1657,5,[0,0,0,1,1,1,843]), (1658,2,[0,1,7,9,625]), (1659,3,[0,1,94,636]), (1660,5,[0,1,8,880]), (1661,2,[0,1,6,28,519]), (1662,5,[0,0,1,1,986]), (1663,10,[0,1,4,12,645]), (1664,5,[0,1,1211])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk51_ok : pChunk51.all (checkT table) = true := by decide +kernel
def pChunk52 : List TableRow := [(1665,2,[0,1,1212]), (1666,2,[0,1,1213]), (1667,2,[0,1,22,38,248]), (1668,2,[0,0,1,4,94,282]), (1669,2,[0,0,1,1123]), (1670,3,[0,1,5,5,733]), (1671,5,[0,0,0,1,5,45,295]), (1672,3,[0,1,130,605]), (1673,2,[0,1,1219]), (1674,2,[0,1,1,1074]), (1675,5,[0,1,1,1,6,745]), (1676,5,[0,0,0,1,1037]), (1677,2,[0,0,1,1128]), (1678,2,[0,1,13,13,16,59]), (1679,5,[0,0,0,0,1,166,320]), (1680,2,[0,0,1,15,770]), (1681,5,[0,1,37,72,97]), (1682,2,[0,0,1,1,1,904])]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem pChunk52_ok : pChunk52.all (checkT table) = true := by decide +kernel
def chunks : List (List TableRow) := [pChunk0, pChunk1, pChunk2, pChunk3, pChunk4, pChunk5, pChunk6, pChunk7, pChunk8, pChunk9, pChunk10, pChunk11, pChunk12, pChunk13, pChunk14, pChunk15, pChunk16, pChunk17, pChunk18, pChunk19, pChunk20, pChunk21, pChunk22, pChunk23, pChunk24, pChunk25, pChunk26, pChunk27, pChunk28, pChunk29, pChunk30, pChunk31, pChunk32, pChunk33, pChunk34, pChunk35, pChunk36, pChunk37, pChunk38, pChunk39, pChunk40, pChunk41, pChunk42, pChunk43, pChunk44, pChunk45, pChunk46, pChunk47, pChunk48, pChunk49, pChunk50, pChunk51, pChunk52]
def rows := chunks.flatten
theorem chunksChecked : chunks.all (fun c => c.all (checkT table)) = true := by
  simp only [chunks,List.all_cons,List.all_nil,pChunk0_ok, pChunk1_ok, pChunk2_ok, pChunk3_ok, pChunk4_ok, pChunk5_ok, pChunk6_ok, pChunk7_ok, pChunk8_ok, pChunk9_ok, pChunk10_ok, pChunk11_ok, pChunk12_ok, pChunk13_ok, pChunk14_ok, pChunk15_ok, pChunk16_ok, pChunk17_ok, pChunk18_ok, pChunk19_ok, pChunk20_ok, pChunk21_ok, pChunk22_ok, pChunk23_ok, pChunk24_ok, pChunk25_ok, pChunk26_ok, pChunk27_ok, pChunk28_ok, pChunk29_ok, pChunk30_ok, pChunk31_ok, pChunk32_ok, pChunk33_ok, pChunk34_ok, pChunk35_ok, pChunk36_ok, pChunk37_ok, pChunk38_ok, pChunk39_ok, pChunk40_ok, pChunk41_ok, pChunk42_ok, pChunk43_ok, pChunk44_ok, pChunk45_ok, pChunk46_ok, pChunk47_ok, pChunk48_ok, pChunk49_ok, pChunk50_ok, pChunk51_ok, pChunk52_ok,Bool.and_true]
theorem rowIndices : rows.map Prod.fst = List.range' 1 1682 := by decide +kernel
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
end A216468Primes

namespace A216468Blocks
open APPeriodic A216468Certificate GenericLucasCertificate A216468TableCore A216468Primes Finset
def rules : List Regel := [(7,1,0), (7,2,0), (7,3,0), (7,4,0), (7,5,0), (7,6,0), (11,1,6), (11,2,3), (11,3,2), (11,4,7), (11,5,10), (11,6,1), (13,1,8), (13,2,4), (13,3,7), (13,4,2), (13,5,12), (13,6,10), (17,1,6), (17,2,3), (17,3,2), (17,4,10), (17,5,8), (17,6,1), (19,1,8), (19,2,4), (19,3,9), (19,4,2), (19,5,13), (19,6,14), (23,1,22), (23,2,11), (23,3,15), (23,4,17), (23,5,9), (23,6,19), (29,1,22), (29,2,11), (29,3,17), (29,4,20), (29,5,16), (29,6,23), (31,1,7), (31,2,19), (31,3,23), (31,4,25), (31,5,20), (31,6,27), (37,1,1), (37,2,19), (37,3,25), (37,4,28), (37,5,15), (37,6,31), (41,1,23), (41,2,32), (41,3,35), (41,4,16), (41,5,21), (41,6,38), (43,1,27), (43,2,35), (43,3,9), (43,4,39), (43,5,14), (43,6,26), (47,1,17), (47,2,32), (47,3,37), (47,4,16), (47,5,41), (47,6,42), (53,1,51), (53,2,52), (53,3,17), (53,4,26), (53,5,42), (53,6,35), (59,1,45), (59,2,52), (59,3,15), (59,4,26), (59,5,9), (59,6,37), (61,1,14), (61,2,7), (61,3,25), (61,4,34), (61,5,15), (61,6,43), (67,1,2), (67,2,1), (67,3,23), (67,4,34), (67,5,54), (67,6,45), (71,1,40), (71,2,20), (71,3,37), (71,4,10), (71,5,8), (71,6,54), (73,1,46), (73,2,23), (73,3,64), (73,4,48), (73,5,53), (73,6,32), (79,1,34), (79,2,17), (79,3,64), (79,4,48), (79,5,70), (79,6,32), (83,1,80), (83,2,40), (83,3,82), (83,4,20), (83,5,16), (83,6,41), (89,1,68), (89,2,34), (89,3,82), (89,4,17), (89,5,67), (89,6,41), (97,1,3), (97,2,50), (97,3,1), (97,4,25), (97,5,20), (97,6,49), (101,1,57), (101,2,79), (101,3,19), (101,4,90), (101,5,72), (101,6,60), (103,1,65), (103,2,84), (103,3,56), (103,4,42), (103,5,13), (103,6,28), (107,1,39), (107,2,73), (107,3,13), (107,4,90), (107,5,72), (107,6,60), (109,1,47), (109,2,78), (109,3,52), (109,4,39), (109,5,53), (109,6,26), (113,1,109), (113,2,111), (113,3,74), (113,4,112), (113,5,67), (113,6,37), (127,1,4), (127,2,2), (127,3,86), (127,4,1), (127,5,77), (127,6,43), (131,1,74), (131,2,37), (131,3,112), (131,4,84), (131,5,41), (131,6,56), (137,1,50), (137,2,25), (137,3,108), (137,4,81), (137,5,10), (137,6,54), (139,1,60), (139,2,30), (139,3,20), (139,4,15), (139,5,12), (139,6,10), (149,1,114), (149,2,57), (149,3,38), (149,4,103), (149,5,142), (149,6,19), (151,1,35), (151,2,93), (151,3,62), (151,4,122), (151,5,7), (151,6,31), (157,1,5), (157,2,81), (157,3,54), (157,4,119), (157,5,1), (157,6,27), (163,1,103), (163,2,133), (163,3,143), (163,4,148), (163,5,151), (163,6,153), (167,1,61), (167,2,114), (167,3,76), (167,4,57), (167,5,79), (167,6,38), (173,1,167), (173,2,170), (173,3,171), (173,4,85), (173,5,68), (173,6,172), (179,1,137), (179,2,158), (179,3,165), (179,4,79), (179,5,99), (179,6,172), (181,1,42), (181,2,21), (181,3,14), (181,4,101), (181,5,117), (181,6,7), (191,1,108), (191,2,54), (191,3,36), (191,4,27), (191,5,98), (191,6,18), (193,1,122), (193,2,61), (193,3,105), (193,4,127), (193,5,63), (193,6,149), (197,1,72), (197,2,36), (197,3,24), (197,4,18), (197,5,172), (197,6,12), (199,1,86), (199,2,43), (199,3,95), (199,4,121), (199,5,57), (199,6,147), (211,1,49), (211,2,130), (211,3,157), (211,4,65), (211,5,52), (211,6,184), (223,1,141), (223,2,182), (223,3,47), (223,4,91), (223,5,162), (223,6,135), (227,1,83), (227,2,155), (227,3,179), (227,4,191), (227,5,62), (227,6,203), (229,1,99), (229,2,164), (229,3,33), (229,4,82), (229,5,203), (229,6,131), (233,1,225), (233,2,229), (233,3,75), (233,4,231), (233,5,45), (233,6,154), (239,1,183), (239,2,211), (239,3,61), (239,4,225), (239,5,180), (239,6,150), (241,1,56), (241,2,28), (241,3,99), (241,4,14), (241,5,204), (241,6,170), (251,1,142), (251,2,71), (251,3,131), (251,4,161), (251,5,179), (251,6,191), (257,1,94), (257,2,47), (257,3,117), (257,4,152), (257,5,173), (257,6,187), (263,1,254), (263,2,127), (263,3,260), (263,4,195), (263,5,156), (263,6,130), (269,1,206), (269,2,103), (269,3,248), (269,4,186), (269,5,95), (269,6,124), (271,1,63), (271,2,167), (271,3,21), (271,4,219), (271,5,121), (271,6,146), (277,1,9), (277,2,143), (277,3,3), (277,4,210), (277,5,168), (277,6,140), (281,1,159), (281,2,220), (281,3,53), (281,4,110), (281,5,88), (281,6,167), (283,1,179), (283,2,231), (283,3,154), (283,4,257), (283,5,149), (283,6,77), (293,1,283), (293,2,288), (293,3,192), (293,4,144), (293,5,291), (293,6,96), (307,1,10), (307,2,5), (307,3,208), (307,4,156), (307,5,2), (307,6,104), (311,1,176), (311,2,88), (311,3,266), (311,4,44), (311,5,284), (311,6,133), (313,1,198), (313,2,99), (313,3,66), (313,4,206), (313,5,290), (313,6,33)]

def row0 : List Row := [(4,2,0,0), (91,2,0,0), (114,2,0,0), (304,2,0,0), (472,2,0,0), (667,2,0,0), (707,1,98,12079627064954915508), (2119,2,0,0), (2303,0,6,641), (2556,2,0,0), (2714,0,6,397), (3913,2,0,0), (4077,2,0,0), (4474,1,144,29702284623220452168), (4968,0,2,397), (6060,0,2,359), (6148,2,0,0), (6153,2,0,0), (6322,1,91,31144105325023146856), (7847,0,3,571), (7901,1,74,31828986883210990459), (8176,0,4,401), (8683,0,6,317), (8697,0,1,457), (9160,1,1013,28333049710793945980), (9173,0,3,353), (9611,0,1,457), (9633,0,1,389), (9914,0,2,367), (10293,0,5,317), (10399,2,0,0), (10493,0,2,733), (10790,0,1,523), (11250,2,0,0), (11466,0,3,919), (12159,0,1,601), (12646,1,1710,25234450064873364370), (13207,0,5,439), (13395,0,2,491), (14513,0,5,409), (15179,0,3,401), (15223,0,3,787), (15465,0,3,317), (15605,0,2,349), (15920,1,627,33126657195390084009), (16364,0,2,673)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover0 : cover 1 16384 rules row0 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid0 : row0.all (validRowT A216468Primes.table 1) = true := by decide +kernel
theorem seg0 (m : ℕ) (hlo : 1 ≤ m) (hhi : m < 16385) : Done m := by
  have hj : m-1 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 1 16384 rules row0 cover0 valid0 (m-1) hj
  have he : 1+(m-1)=m := by omega
  rwa [he] at h

def row1 : List Row := [(245,1,411,33379034799517033391), (773,1,452,33487173984316126128), (960,0,2,503), (1132,0,4,587), (3144,0,6,557), (3254,0,1,431), (3310,0,1,349), (4039,0,2,823), (4260,0,1,661), (5542,0,1,557), (5656,0,6,1901), (6240,1,605,34316241150880398282), (6786,0,1,619), (7210,1,442,34676687519497483217), (7364,0,3,421), (8770,0,1,461), (8835,0,4,1621), (9451,0,3,347), (9595,0,1,743), (9605,0,6,1669), (9646,0,1,383), (9663,0,1,881), (10063,0,3,1117), (10911,0,2,563), (11113,0,4,1093), (12179,0,3,769), (13144,0,1,449), (13804,0,3,859), (14090,0,4,1361), (14787,0,4,487), (15266,0,1,613), (15557,0,1,701), (15718,0,6,2099), (16098,0,5,1201)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover1 : cover 16385 16384 rules row1 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid1 : row1.all (validRowT A216468Primes.table 16385) = true := by decide +kernel
theorem seg1 (m : ℕ) (hlo : 16385 ≤ m) (hhi : m < 32769) : Done m := by
  have hj : m-16385 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 16385 16384 rules row1 cover1 valid1 (m-16385) hj
  have he : 16385+(m-16385)=m := by omega
  rwa [he] at h

def row2 : List Row := [(686,0,1,659), (819,0,3,463), (1049,1,3343,32874649371019232228), (1593,0,2,1291), (1835,0,2,643), (2017,0,3,1543), (2149,0,1,887), (2519,0,1,353), (2615,0,3,1117), (2704,0,4,509), (2891,0,4,1069), (2986,0,3,1187), (3514,0,1,569), (3832,0,4,2063), (3870,0,5,353), (4013,0,6,653), (4672,0,1,673), (4749,0,1,827), (4932,0,1,643), (6182,1,1485,35722085866628166655), (6268,0,3,919), (6567,1,816,36298793021251519490), (6939,0,6,1153), (7770,0,2,769), (8382,1,1797,35758149865211687940), (8954,2,0,0), (9347,1,2472,35361674716759710727), (10613,0,4,1429), (10784,0,5,409), (11242,0,2,701), (11393,0,3,1307), (11455,0,2,349), (11957,0,4,317), (12428,0,4,761), (13002,0,2,617), (13017,0,1,823), (13153,0,2,769), (13369,0,1,739), (13373,0,1,449), (14751,0,2,883), (15488,0,2,491), (15834,0,2,1567), (15966,0,2,1597), (16285,0,1,347)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover2 : cover 32769 16384 rules row2 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid2 : row2.all (validRowT A216468Primes.table 32769) = true := by decide +kernel
theorem seg2 (m : ℕ) (hlo : 32769 ≤ m) (hhi : m < 49153) : Done m := by
  have hj : m-32769 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 32769 16384 rules row2 cover2 valid2 (m-32769) hj
  have he : 32769+(m-32769)=m := by omega
  rwa [he] at h

def row3 : List Row := [(1181,0,1,557), (1246,0,4,2311), (1631,1,6747,29775944189162269711), (1664,0,5,1951), (1727,0,1,997), (1810,0,2,457), (2254,0,4,331), (2390,0,3,1789), (2475,0,4,1499), (2811,0,1,431), (2874,0,3,359), (3146,0,2,613), (3773,0,3,487), (4197,0,1,593), (4945,0,2,1451), (5107,0,2,443), (5203,0,1,661), (5235,0,3,457), (5473,0,1,439), (5536,0,2,367), (5565,0,1,547), (6142,0,5,523), (6155,0,1,541), (6383,0,1,389), (6648,0,1,409), (7198,0,2,1051), (7200,1,3459,36154801124607585319), (7777,0,2,1171), (7923,0,4,2203), (8014,0,1,947), (8095,0,4,1613), (8209,0,6,709), (8256,0,1,1109), (8414,0,1,431), (8641,1,1144,38065048921219103797), (9155,0,3,1187), (9202,0,2,1283), (9306,0,2,401), (9321,0,1,569), (9683,0,2,881), (9917,0,2,953), (10379,0,1,1091), (10582,0,1,383), (11388,0,2,1553), (12400,0,1,911), (12704,0,1,449), (12925,0,2,1783), (13006,0,1,1187), (13250,0,4,691), (13453,0,3,1429), (13754,1,8399,30136408270270661673), (13871,0,1,587), (14647,0,6,2393), (15021,0,2,1493), (15063,0,2,457), (15260,2,0,0), (15362,0,1,853), (15393,0,3,503), (15553,1,4372,36407213921688187965), (16170,1,4249,36623457098324345918), (16225,0,2,1607)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover3 : cover 49153 16384 rules row3 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid3 : row3.all (validRowT A216468Primes.table 49153) = true := by decide +kernel
theorem seg3 (m : ℕ) (hlo : 49153 ≤ m) (hhi : m < 65537) : Done m := by
  have hj : m-49153 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 49153 16384 rules row3 cover3 valid3 (m-49153) hj
  have he : 49153+(m-49153)=m := by omega
  rwa [he] at h

def row4 : List Row := [(878,0,1,563), (1403,0,1,571), (1695,0,3,571), (1739,0,3,383), (1743,0,2,1499), (2319,0,2,1223), (2436,0,3,619), (2579,0,3,2069), (3108,0,1,1021), (3925,0,2,619), (4123,0,3,433), (4146,2,0,0), (4247,1,3888,37416372219467138120), (4508,0,2,331), (4707,0,3,1319), (4937,0,2,397), (5017,0,3,2267), (5462,0,2,1201), (5488,0,2,347), (5773,0,3,2477), (6788,0,2,1427), (6814,1,7133,35073620528949464132), (6973,0,1,421), (7034,0,1,499), (7126,0,3,2423), (7948,0,3,613), (8447,0,3,683), (8564,0,5,2437), (8732,0,3,421), (8832,0,2,1831), (9499,0,1,421), (10022,1,4071,37812900247585836110), (10214,1,4623,37524529048021251149), (10253,0,1,683), (10383,0,3,499), (11138,0,1,919), (11658,0,2,1087), (11727,0,6,433), (12024,0,1,499), (12255,0,4,433), (12508,0,1,811), (12736,0,3,761), (12963,0,1,1069), (14107,0,1,653), (14565,0,1,821), (15137,0,1,601), (15211,0,3,2663), (15311,0,3,467), (15893,0,3,1871), (16325,0,1,1427)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover4 : cover 65537 16384 rules row4 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid4 : row4.all (validRowT A216468Primes.table 65537) = true := by decide +kernel
theorem seg4 (m : ℕ) (hlo : 65537 ≤ m) (hhi : m < 81921) : Done m := by
  have hj : m-65537 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 65537 16384 rules row4 cover4 valid4 (m-65537) hj
  have he : 65537+(m-65537)=m := by omega
  rwa [he] at h

def row5 : List Row := [(232,1,1810,39615079202360054877), (302,0,1,1051), (1167,0,1,739), (1800,0,5,823), (1893,0,3,2281), (2185,0,4,431), (2556,0,6,2081), (2952,0,1,677), (3377,0,1,937), (3399,0,3,1877), (6282,0,1,1103), (7023,0,1,353), (7205,0,2,1747), (7470,0,1,541), (8354,0,4,733), (8536,0,2,347), (9080,0,1,337), (9313,0,3,1117), (9621,0,1,617), (9878,0,2,1559), (10198,0,3,1223), (10411,0,3,2797), (10505,0,1,331), (10743,0,1,853), (11216,0,3,787), (12035,0,3,367), (12101,0,3,1489), (12225,1,3102,39831375215746829422), (12254,0,1,1013), (12875,0,4,389), (12899,0,3,1499), (12980,0,1,863), (13388,0,1,587), (13959,0,1,1693), (14212,0,2,1319), (14971,0,1,1409), (16105,0,4,1117), (16269,0,3,2887), (16320,0,1,467)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover5 : cover 81921 16384 rules row5 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid5 : row5.all (validRowT A216468Primes.table 81921) = true := by decide +kernel
theorem seg5 (m : ℕ) (hlo : 81921 ≤ m) (hhi : m < 98305) : Done m := by
  have hj : m-81921 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 81921 16384 rules row5 cover5 valid5 (m-81921) hj
  have he : 81921+(m-81921)=m := by omega
  rwa [he] at h

def row6 : List Row := [(435,0,4,331), (901,0,6,3851), (1099,0,1,439), (1366,0,3,883), (1982,0,2,761), (2008,0,3,397), (2211,0,2,1601), (2529,0,3,853), (2723,0,5,2897), (4120,0,1,1307), (4396,0,2,463), (4450,0,3,569), (5423,0,3,1399), (5623,0,2,379), (5929,0,1,487), (6397,0,2,1213), (6566,0,5,541), (6585,0,2,719), (6764,0,3,1553), (6787,0,6,613), (6904,0,6,1811), (7193,0,1,619), (7427,0,3,619), (7750,0,4,1151), (7820,0,5,907), (7898,0,1,1423), (8096,0,4,733), (8197,0,1,643), (8623,0,4,3467), (8987,0,3,2333), (9203,0,3,739), (9335,0,3,1097), (9405,0,1,743), (10644,0,3,953), (11260,0,3,509), (11494,0,3,1087), (11849,0,3,563), (11901,0,1,787), (12157,0,4,3323), (12590,0,3,491), (12767,0,2,479), (13015,0,2,431), (13662,0,1,397), (13834,0,1,1471), (13959,0,4,823), (14137,0,6,2477), (14333,0,2,1549), (15099,0,2,1217)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover6 : cover 98305 16384 rules row6 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid6 : row6.all (validRowT A216468Primes.table 98305) = true := by decide +kernel
theorem seg6 (m : ℕ) (hlo : 98305 ≤ m) (hhi : m < 114689) : Done m := by
  have hj : m-98305 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 98305 16384 rules row6 cover6 valid6 (m-98305) hj
  have he : 98305+(m-98305)=m := by omega
  rwa [he] at h

def row7 : List Row := [(325,0,6,1327), (808,0,3,2719), (1454,0,3,1879), (1607,0,3,491), (1636,0,3,2381), (1722,0,2,2411), (2062,0,1,433), (2129,0,1,1039), (2411,0,6,433), (3026,0,1,1697), (3152,1,7516,39471052138532285565), (3577,0,1,443), (4383,0,3,2269), (4643,0,1,389), (5772,0,3,2377), (6550,0,5,419), (7213,0,1,757), (7455,0,3,727), (7878,0,3,487), (8075,0,3,389), (8157,0,2,1061), (8354,0,1,1447), (8736,1,3643,41056917530729516169), (8764,0,3,2777), (9818,0,4,2239), (9930,0,1,1597), (10980,0,1,607), (11050,0,3,3061), (11292,0,2,617), (11331,0,5,1601), (11375,0,1,449), (11888,0,1,701), (12365,0,6,757), (12504,0,2,587), (12688,0,4,421), (12743,0,2,1949), (12850,1,5452,40732552761484510346), (12959,0,2,619), (13388,0,2,677), (13549,0,5,1093), (14137,0,6,2539), (14246,0,2,2243), (14592,0,1,349), (14822,0,4,3217), (15043,0,1,823), (15790,0,5,617), (15951,0,1,997), (16193,0,3,397)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover7 : cover 114689 16384 rules row7 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid7 : row7.all (validRowT A216468Primes.table 114689) = true := by decide +kernel
theorem seg7 (m : ℕ) (hlo : 114689 ≤ m) (hhi : m < 131073) : Done m := by
  have hj : m-114689 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 114689 16384 rules row7 cover7 valid7 (m-114689) hj
  have he : 114689+(m-114689)=m := by omega
  rwa [he] at h

def row8 : List Row := [(63,0,2,647), (399,0,1,709), (1463,0,2,1601), (1662,0,2,1663), (2065,0,2,347), (2071,0,1,419), (2156,0,1,1811), (3444,0,2,1061), (4099,0,4,3449), (4309,0,4,1663), (5705,0,2,569), (6608,0,2,557), (6860,0,3,811), (7081,0,1,727), (7263,0,1,631), (7481,0,5,857), (7549,0,1,541), (8844,0,1,839), (9463,0,1,983), (9577,0,4,379), (9691,0,4,1193), (10017,0,6,1621), (10021,0,2,2543), (10142,0,1,1579), (10799,0,2,331), (11256,0,3,3019), (11451,0,3,983), (11880,0,1,353), (12114,0,3,2129), (12244,0,3,431), (12411,0,2,2029), (12603,0,1,1361), (12965,0,1,419), (13142,0,2,2153), (13423,0,1,1481), (13713,0,2,1231), (13852,0,2,419), (13971,0,3,1871), (14322,0,1,389), (14369,1,191,42642906205764527270), (14952,0,3,1997), (15000,0,4,331), (15386,0,1,647), (15565,0,5,769), (15671,0,3,2393), (15986,0,1,383)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover8 : cover 131073 16384 rules row8 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid8 : row8.all (validRowT A216468Primes.table 131073) = true := by decide +kernel
theorem seg8 (m : ℕ) (hlo : 131073 ≤ m) (hhi : m < 147457) : Done m := by
  have hj : m-131073 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 131073 16384 rules row8 cover8 valid8 (m-131073) hj
  have he : 131073+(m-131073)=m := by omega
  rwa [he] at h

def row9 : List Row := [(39,0,5,1259), (255,0,2,347), (388,0,2,1543), (392,1,3510,41958059892107697310), (592,0,2,1439), (1081,0,2,463), (1576,0,2,2521), (1723,0,2,1229), (2592,0,2,1907), (2715,0,2,2887), (2990,0,2,2213), (3406,0,1,991), (3515,0,2,431), (3903,0,3,1487), (3933,0,4,2687), (4292,0,1,1693), (4396,0,2,383), (4948,0,3,2857), (5608,0,1,1987), (6442,0,2,2069), (7410,0,2,1153), (7665,0,2,2683), (8175,0,1,751), (8297,0,2,2857), (8549,0,1,409), (9066,0,1,373), (9139,0,1,449), (9807,0,3,709), (9843,0,2,349), (10002,0,5,3187), (10452,0,2,1069), (10888,0,1,853), (10962,1,5860,41669794323006559407), (11174,0,3,2539), (11916,0,4,421), (14251,0,1,1279), (14276,0,1,389), (14331,0,1,2141), (14732,0,1,599), (15403,0,2,727), (15585,0,1,1171)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover9 : cover 147457 16384 rules row9 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid9 : row9.all (validRowT A216468Primes.table 147457) = true := by decide +kernel
theorem seg9 (m : ℕ) (hlo : 147457 ≤ m) (hhi : m < 163841) : Done m := by
  have hj : m-147457 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 147457 16384 rules row9 cover9 valid9 (m-147457) hj
  have he : 147457+(m-147457)=m := by omega
  rwa [he] at h

def row10 : List Row := [(103,0,1,1163), (1376,0,1,1831), (2198,0,1,1499), (2334,0,2,359), (2516,0,2,563), (2754,0,1,739), (2824,0,4,449), (3716,0,5,347), (4041,0,1,443), (4661,0,2,619), (5677,0,5,431), (6520,0,1,1061), (6685,0,3,907), (7812,0,2,2027), (7900,0,2,419), (9117,0,1,353), (10110,0,2,1439), (11064,0,2,1877), (11155,0,3,661), (11317,0,1,751), (12362,0,1,1831), (12955,0,2,503), (13059,0,2,367), (13142,0,1,761), (13939,1,8580,41705875931006350533), (14192,0,1,1303), (14455,1,5020,42571042271894310088), (15232,0,1,401), (15287,1,2584,43616211774472606924), (15577,0,2,431), (15690,0,2,373), (15963,0,1,643), (16366,1,4282,43147643813250874571)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover10 : cover 163841 16384 rules row10 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid10 : row10.all (validRowT A216468Primes.table 163841) = true := by decide +kernel
theorem seg10 (m : ℕ) (hlo : 163841 ≤ m) (hhi : m < 180225) : Done m := by
  have hj : m-163841 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 163841 16384 rules row10 cover10 valid10 (m-163841) hj
  have he : 163841+(m-163841)=m := by omega
  rwa [he] at h

def row11 : List Row := [(205,0,1,1201), (268,0,1,359), (1000,1,662,44337086902324075732), (1104,0,1,419), (1169,0,6,569), (1407,0,1,2131), (1412,0,3,2267), (1526,0,1,1153), (1620,0,4,2111), (1924,0,3,2711), (2490,0,1,463), (2813,0,1,677), (3099,0,2,607), (3341,0,1,991), (4485,0,1,2351), (4623,0,2,709), (4627,0,6,1123), (5041,0,3,503), (5866,0,2,389), (6009,0,1,643), (6057,0,2,1907), (6310,0,2,337), (6432,0,3,1901), (7114,0,3,577), (7246,0,5,1487), (7400,0,3,809), (7545,0,3,3557), (8304,0,3,479), (8609,0,3,919), (8676,0,1,709), (10394,0,4,3779), (11136,0,1,443), (11733,0,1,373), (12290,0,2,331), (12389,0,2,379), (12654,0,3,3677), (13252,0,2,2887), (13307,0,3,647), (13650,0,6,373), (13813,0,1,1733), (13936,0,5,1667), (14022,0,2,569), (14882,1,7990,42462938331647208661), (14934,0,6,5387), (15272,0,3,4007), (15535,0,3,3617), (15756,0,2,3251), (16255,0,1,1579)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover11 : cover 180225 16384 rules row11 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid11 : row11.all (validRowT A216468Primes.table 180225) = true := by decide +kernel
theorem seg11 (m : ℕ) (hlo : 180225 ≤ m) (hhi : m < 196609) : Done m := by
  have hj : m-180225 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 180225 16384 rules row11 cover11 valid11 (m-180225) hj
  have he : 180225+(m-180225)=m := by omega
  rwa [he] at h

def row12 : List Row := [(97,0,3,1753), (944,0,1,373), (2227,0,1,1571), (2357,0,4,601), (3838,0,1,929), (3951,0,1,2333), (4293,1,23882,36336230190153018569), (4556,0,2,373), (4735,0,2,571), (4853,0,1,683), (4920,0,1,401), (5076,0,1,1171), (5700,0,1,643), (5942,0,2,1093), (6599,0,2,601), (7221,0,4,577), (7302,0,3,3511), (7353,0,1,1451), (7419,0,1,719), (8051,0,2,397), (8406,0,2,3163), (8648,0,3,509), (8952,0,4,577), (9333,0,2,701), (10156,0,1,641), (10167,0,2,2017), (10565,0,3,757), (11153,0,3,443), (11553,0,5,421), (11992,0,2,467), (12132,0,1,1871), (12795,0,1,1213), (12809,0,2,487), (12983,0,4,3391), (13029,0,2,1657), (13770,0,4,1033), (13775,0,1,2281), (14529,0,5,673), (15354,0,2,1091), (15465,0,4,983), (16316,0,2,2237)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover12 : cover 196609 16384 rules row12 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid12 : row12.all (validRowT A216468Primes.table 196609) = true := by decide +kernel
theorem seg12 (m : ℕ) (hlo : 196609 ≤ m) (hhi : m < 212993) : Done m := by
  have hj : m-196609 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 196609 16384 rules row12 cover12 valid12 (m-196609) hj
  have he : 196609+(m-196609)=m := by omega
  rwa [he] at h

def row13 : List Row := [(60,0,3,2927), (415,0,3,571), (459,0,1,1033), (862,0,3,397), (910,0,1,331), (1611,0,1,937), (2392,0,1,997), (2846,0,2,1223), (3047,0,2,2593), (3099,0,4,2897), (3382,0,6,1433), (3473,0,1,1723), (3679,0,3,4157), (4911,0,1,941), (5438,0,3,3251), (5537,0,2,607), (7015,0,5,2857), (7106,0,1,1223), (8426,0,1,359), (9937,0,1,467), (10311,0,1,653), (10334,0,4,857), (10828,0,4,4567), (10833,0,6,337), (10928,0,1,397), (11445,0,2,521), (11471,0,2,881), (11907,0,2,797), (12269,0,4,2239), (13095,0,1,431), (13524,0,1,2089), (13715,0,6,479), (14019,0,6,2399), (14627,0,4,941), (14991,0,3,2269)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover13 : cover 212993 16384 rules row13 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid13 : row13.all (validRowT A216468Primes.table 212993) = true := by decide +kernel
theorem seg13 (m : ℕ) (hlo : 212993 ≤ m) (hhi : m < 229377) : Done m := by
  have hj : m-212993 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 212993 16384 rules row13 cover13 valid13 (m-212993) hj
  have he : 212993+(m-212993)=m := by omega
  rwa [he] at h

def row14 : List Row := [(292,0,2,1451), (521,0,4,3373), (901,0,1,2003), (1521,0,5,5051), (1821,0,1,1861), (1958,0,2,631), (2167,0,2,1447), (3042,0,1,2593), (3094,0,5,1283), (3867,0,2,397), (4117,0,1,1499), (4333,0,4,1181), (4520,0,1,1733), (4623,0,1,383), (5390,0,4,4481), (5525,0,1,1103), (5910,0,1,2551), (6163,0,2,2851), (6171,0,1,509), (6834,0,1,487), (7208,0,1,337), (7704,1,4593,44697568481095648483), (8001,0,2,983), (8547,0,1,2287), (9108,0,3,1787), (10629,0,2,1997), (11597,0,1,1913), (11721,1,17866,41597912934531906780), (11886,0,5,487), (12062,0,1,1487), (12491,0,2,3491), (13734,0,2,1453), (14009,0,5,2099), (14196,0,1,719), (14267,0,1,701), (14436,0,2,1229), (14469,0,1,1217), (14886,0,3,1117), (14911,0,2,2591), (15279,0,1,2081), (16350,0,2,1783)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover14 : cover 229377 16384 rules row14 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid14 : row14.all (validRowT A216468Primes.table 229377) = true := by decide +kernel
theorem seg14 (m : ℕ) (hlo : 229377 ≤ m) (hhi : m < 245761) : Done m := by
  have hj : m-229377 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 229377 16384 rules row14 cover14 valid14 (m-229377) hj
  have he : 229377+(m-229377)=m := by omega
  rwa [he] at h

def row15 : List Row := [(20,0,1,1831), (1175,0,4,383), (1237,0,4,541), (1634,0,2,2383), (2030,0,2,1151), (2344,0,3,461), (2964,0,2,503), (3701,0,3,4253), (4399,1,3850,44913864485858921709), (4817,0,2,569), (4962,0,1,443), (4988,0,1,1783), (5103,0,1,587), (5215,0,3,523), (6275,0,1,653), (6279,0,4,613), (6346,0,1,1867), (6689,0,4,5501), (6825,0,1,1373), (6983,0,3,353), (7573,0,1,769), (7706,0,4,3727), (8194,0,3,3583), (8350,0,3,379), (8355,0,1,1229), (8394,1,1980,45274310845886070000), (8655,0,6,5387), (9796,0,2,607), (11065,0,5,2543), (11215,0,4,4673), (11395,0,3,577), (11592,0,3,2621), (11611,0,5,607), (12138,0,2,601), (12464,0,1,571), (13595,0,1,467), (13668,0,5,1759), (13969,0,2,631), (14950,0,1,1949), (15519,0,2,3613), (15680,0,2,1327), (16003,0,2,1019)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover15 : cover 245761 16384 rules row15 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid15 : row15.all (validRowT A216468Primes.table 245761) = true := by decide +kernel
theorem seg15 (m : ℕ) (hlo : 245761 ≤ m) (hhi : m < 262145) : Done m := by
  have hj : m-245761 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 245761 16384 rules row15 cover15 valid15 (m-245761) hj
  have he : 245761+(m-245761)=m := by omega
  rwa [he] at h

def row16 : List Row := [(807,0,4,1877), (1639,0,2,613), (1761,0,5,1933), (2592,0,2,3923), (2783,0,1,839), (2865,0,2,613), (3030,0,1,1657), (3326,1,5808,44949910900858916083), (3909,0,2,1789), (3989,0,3,1039), (4031,0,3,3413), (4594,0,3,3331), (5021,0,3,977), (5296,0,3,883), (6362,0,1,1949), (7122,0,3,503), (7975,0,1,1291), (8217,0,1,1783), (8606,0,2,761), (9153,0,2,691), (10003,0,1,2549), (10088,0,6,2939), (10411,1,243,45923128405486206208), (11092,0,1,2311), (11433,1,1771,45706850027281304829), (12082,0,1,1609), (12541,0,5,4451), (13050,0,4,379), (14032,0,2,337), (14118,0,1,787), (14235,0,3,3461), (14272,0,1,443), (14818,0,1,1423), (14916,0,1,1303), (15598,0,5,2029), (15767,0,1,1009), (15954,0,5,4271), (16001,0,3,4549), (16298,0,1,1453)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover16 : cover 262145 16384 rules row16 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid16 : row16.all (validRowT A216468Primes.table 262145) = true := by decide +kernel
theorem seg16 (m : ℕ) (hlo : 262145 ≤ m) (hhi : m < 278529) : Done m := by
  have hj : m-262145 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 262145 16384 rules row16 cover16 valid16 (m-262145) hj
  have he : 262145+(m-262145)=m := by omega
  rwa [he] at h

def row17 : List Row := [(54,0,1,1061), (116,0,1,503), (282,0,1,383), (486,0,3,2011), (854,0,4,3907), (1133,0,1,739), (1188,0,3,421), (1572,0,1,1487), (1682,0,4,431), (1869,0,1,349), (2488,0,3,859), (2607,0,3,4793), (2719,0,6,4049), (2800,0,1,353), (2833,0,1,2843), (3225,0,1,1187), (3619,0,2,2141), (3637,0,1,503), (3717,0,1,317), (4120,0,4,5791), (4494,0,1,433), (4785,0,1,1237), (4806,0,2,587), (5631,0,2,2153), (6457,0,1,929), (6468,0,1,1129), (6577,0,2,641), (6687,0,3,2843), (6710,0,1,1277), (7014,0,2,547), (7381,0,3,1693), (7711,0,2,1061), (7849,0,1,421), (8312,0,6,947), (9099,0,4,1543), (9328,0,3,1373), (9445,1,73,46247545985674263816), (9536,0,2,1187), (9807,0,2,2789), (9851,0,1,1567), (10555,0,5,1367), (10680,0,1,701), (11156,0,3,359), (12056,0,4,5179), (14091,0,4,317), (14245,0,2,2287), (14691,0,1,1439), (15160,0,1,347), (15362,0,1,1459)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover17 : cover 278529 16384 rules row17 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid17 : row17.all (validRowT A216468Primes.table 278529) = true := by decide +kernel
theorem seg17 (m : ℕ) (hlo : 278529 ≤ m) (hhi : m < 294913) : Done m := by
  have hj : m-278529 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 278529 16384 rules row17 cover17 valid17 (m-278529) hj
  have he : 278529+(m-278529)=m := by omega
  rwa [he] at h

def row18 : List Row := [(1,0,6,601), (287,0,1,673), (534,0,1,367), (2961,0,1,1087), (3152,0,1,431), (3352,0,1,661), (3869,0,1,1867), (3944,0,5,1301), (3962,1,19021,43832806966750057729), (5197,0,1,1009), (5858,0,2,2251), (5981,0,1,2213), (6183,0,3,1289), (6679,0,1,1213), (7320,0,1,2273), (7779,0,1,811), (8427,0,1,1741), (9010,0,4,1201), (9264,0,4,5639), (9352,0,2,683), (9586,0,1,2803), (10011,0,2,2617), (10081,0,3,2657), (10458,0,4,613), (10694,0,2,3853), (11079,0,3,2089), (11567,0,3,1303), (11864,0,3,1091), (12139,0,2,3259), (13323,0,3,4547), (13569,0,1,397), (14108,0,2,1553), (14526,0,4,1823), (14602,0,2,541), (14994,0,3,571), (15065,0,5,2539), (16260,0,1,1697), (16281,0,1,617), (16310,0,3,491), (16351,0,2,1063)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover18 : cover 294913 16384 rules row18 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid18 : row18.all (validRowT A216468Primes.table 294913) = true := by decide +kernel
theorem seg18 (m : ℕ) (hlo : 294913 ≤ m) (hhi : m < 311297) : Done m := by
  have hj : m-294913 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 294913 16384 rules row18 cover18 valid18 (m-294913) hj
  have he : 294913+(m-294913)=m := by omega
  rwa [he] at h

def row19 : List Row := [(964,0,1,2099), (1070,0,2,457), (1174,0,1,2609), (1320,0,3,4229), (1416,0,2,383), (1510,0,1,661), (2588,0,5,3371), (3113,0,3,863), (3754,0,1,1699), (3758,0,5,967), (3798,0,2,1229), (4133,0,3,349), (4313,0,1,2683), (4357,0,1,733), (4664,0,3,3251), (4885,0,1,331), (4950,0,1,419), (5259,0,4,3853), (5272,0,1,1093), (5743,0,3,521), (7872,0,3,1123), (7934,0,1,1559), (8308,0,4,1039), (8592,0,1,797), (9504,0,4,911), (9650,0,1,1201), (9676,0,2,4013), (9757,0,3,317), (10274,0,1,353), (10809,0,4,953), (10891,0,1,317), (10901,0,3,1931), (11304,0,4,349), (11894,0,5,683), (12739,0,3,997), (13361,0,4,1013), (13907,0,1,3067), (14345,0,2,1571), (14554,0,3,733), (14787,0,2,1871), (14869,0,2,353), (15048,0,1,1831), (15957,0,2,4229), (16270,0,4,557), (16342,0,2,1009)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover19 : cover 311297 16384 rules row19 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid19 : row19.all (validRowT A216468Primes.table 311297) = true := by decide +kernel
theorem seg19 (m : ℕ) (hlo : 311297 ≤ m) (hhi : m < 327681) : Done m := by
  have hj : m-311297 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 311297 16384 rules row19 cover19 valid19 (m-311297) hj
  have he : 311297+(m-311297)=m := by omega
  rwa [he] at h

def row20 : List Row := [(156,1,503,47076613135054468383), (179,0,1,1429), (266,0,2,587), (526,0,4,347), (1043,0,2,2161), (1516,0,2,883), (1817,0,1,2129), (2753,0,2,337), (2983,0,1,659), (3401,0,2,877), (3694,0,2,719), (3824,0,3,4001), (3848,0,6,1783), (3900,0,6,1367), (4285,0,1,1103), (4326,0,3,461), (5382,0,1,331), (6833,0,2,331), (6939,0,1,661), (7615,0,1,691), (7707,0,3,1973), (7912,0,1,1151), (8083,0,1,911), (8484,0,2,587), (8523,0,1,2297), (9093,0,2,4409), (9323,0,1,619), (9477,0,3,983), (9973,0,3,2999), (10233,0,6,1237), (10364,0,5,3833), (10767,1,918,47509169934426533169), (10985,0,2,443), (11524,0,3,5279), (11750,0,5,3701), (11905,0,3,359), (12059,0,1,1657), (12139,0,3,2003), (12249,0,2,607), (12283,0,3,521), (13203,0,1,1367), (13609,0,1,599), (14306,0,1,463), (15101,0,2,4051), (16029,0,5,379), (16091,0,1,2719), (16206,0,1,701)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover20 : cover 327681 16384 rules row20 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid20 : row20.all (validRowT A216468Primes.table 327681) = true := by decide +kernel
theorem seg20 (m : ℕ) (hlo : 327681 ≤ m) (hhi : m < 344065) : Done m := by
  have hj : m-327681 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 327681 16384 rules row20 cover20 valid20 (m-327681) hj
  have he : 327681+(m-327681)=m := by omega
  rwa [he] at h

def row21 : List Row := [(284,0,1,1123), (353,0,1,2953), (574,0,1,443), (1031,0,3,3877), (1163,0,1,463), (1489,0,2,2053), (1533,0,3,4363), (1541,1,5200,46680155596010376499), (1593,0,3,1291), (1702,1,7432,46463859608418585904), (2000,0,2,1571), (2191,0,2,1321), (2377,0,4,613), (2620,0,1,467), (2880,0,2,2393), (3456,0,3,751), (3742,0,2,317), (4635,0,2,487), (4756,0,3,521), (4830,0,6,1549), (5009,0,2,1823), (5420,0,3,2557), (6140,0,1,2731), (6389,0,2,2069), (6576,0,1,2063), (6637,0,1,1193), (6762,0,1,857), (7115,0,2,751), (7313,0,3,739), (9314,0,4,457), (9359,0,1,2689), (9733,0,1,491), (9770,0,2,1997), (9772,0,3,587), (10025,0,1,2663), (10550,1,946,48194086676986469701), (10619,0,5,349), (11910,0,2,1091), (11998,0,2,433), (12097,0,2,2551), (12736,0,3,1433), (12786,1,7199,46644109215416296763), (14000,0,1,2557), (14172,0,2,379), (14423,0,2,2129), (14837,0,1,937), (15071,0,3,4229), (16053,0,5,389), (16376,0,2,617)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover21 : cover 344065 16384 rules row21 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid21 : row21.all (validRowT A216468Primes.table 344065) = true := by decide +kernel
theorem seg21 (m : ℕ) (hlo : 344065 ≤ m) (hhi : m < 360449) : Done m := by
  have hj : m-344065 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 344065 16384 rules row21 cover21 valid21 (m-344065) hj
  have he : 344065+(m-344065)=m := by omega
  rwa [he] at h

def row22 : List Row := [(557,0,5,4871), (663,0,2,359), (767,1,8619,46535987622803254591), (934,0,1,2377), (1734,0,1,911), (2148,0,2,3089), (2192,0,1,823), (2659,0,1,887), (2780,0,3,587), (2923,0,2,421), (2988,0,3,3209), (3435,0,3,1709), (3781,1,12,48770793831614016846), (4154,0,1,383), (4337,0,4,1901), (4414,0,6,1579), (5202,0,1,1637), (5811,0,2,2609), (5855,0,3,1549), (5878,0,2,659), (5900,0,1,613), (6219,0,1,1543), (6258,0,2,1669), (6695,0,1,1399), (7308,0,1,1741), (7972,0,4,6353), (8803,0,3,1493), (8851,0,3,751), (10728,0,5,881), (11590,0,4,1489), (12521,0,1,1427), (14099,1,6452,47401224384025343312), (14274,0,3,1667), (14469,0,2,337), (14656,0,5,431), (15579,0,1,929), (15590,0,2,1531), (15751,0,2,991), (15826,0,1,347), (16265,0,1,1187)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover22 : cover 360449 16384 rules row22 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid22 : row22.all (validRowT A216468Primes.table 360449) = true := by decide +kernel
theorem seg22 (m : ℕ) (hlo : 360449 ≤ m) (hhi : m < 376833) : Done m := by
  have hj : m-360449 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 360449 16384 rules row22 cover22 valid22 (m-360449) hj
  have he : 360449+(m-360449)=m := by omega
  rwa [he] at h

def row23 : List Row := [(945,0,3,1783), (1303,0,2,3517), (1990,0,4,1307), (2027,0,4,709), (2044,0,3,601), (2577,0,5,5477), (2650,0,5,1153), (3041,0,3,1091), (3045,0,2,433), (3173,0,1,563), (3452,0,1,1123), (4124,0,2,2447), (4559,0,2,733), (4783,0,4,1031), (4787,0,5,3119), (5268,0,1,317), (5866,0,1,2851), (5953,0,3,4423), (6020,0,1,881), (6283,0,4,983), (6759,0,2,829), (6789,0,1,1061), (7281,0,4,4493), (7395,0,1,409), (7720,0,6,1291), (8266,0,3,2903), (8464,0,1,347), (8901,0,1,421), (9117,0,2,2293), (9320,0,1,1997), (9338,0,1,2999), (9480,0,2,1319), (9606,0,5,5851), (9866,0,4,1109), (10375,0,5,347), (10466,0,1,3361), (11014,0,1,811), (11599,0,3,439), (11714,0,1,1847), (11850,1,15719,46211622870771701073), (12153,0,4,5179), (13742,0,2,3767), (15204,1,9050,47365248415133504854), (15421,0,3,1487), (15689,0,1,3061), (15744,0,4,997), (15952,0,1,673), (16059,0,1,541)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover23 : cover 376833 16384 rules row23 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid23 : row23.all (validRowT A216468Primes.table 376833) = true := by decide +kernel
theorem seg23 (m : ℕ) (hlo : 376833 ≤ m) (hhi : m < 393217) : Done m := by
  have hj : m-376833 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 376833 16384 rules row23 cover23 valid23 (m-376833) hj
  have he : 376833+(m-376833)=m := by omega
  rwa [he] at h

def row24 : List Row := [(840,0,3,1091), (1760,0,1,773), (2062,0,5,2833), (2252,0,3,4177), (3058,0,5,3491), (4118,0,1,433), (4870,0,1,947), (5593,0,2,1933), (6050,0,1,1187), (6092,0,2,401), (6341,0,3,1063), (6572,0,3,941), (7059,0,1,2207), (7181,0,1,1459), (7280,0,1,3331), (7433,0,2,823), (7565,1,1791,49347571406558924130), (7852,0,4,1627), (8871,0,5,401), (9222,0,3,3463), (9240,0,2,937), (9537,0,2,3089), (9721,0,2,3559), (10525,0,1,613), (11499,0,1,947), (11528,0,5,977), (11944,0,1,2459), (12155,1,9823,47797734802794921311), (12329,0,2,4759), (12628,0,1,2309), (12648,1,883,49744064172970954090), (12743,0,1,1601), (12856,0,1,379), (13029,0,1,431), (13627,0,6,991), (13655,0,1,1409), (13736,0,3,479), (13827,0,3,631), (14091,0,3,1373), (14528,0,4,6473), (14557,0,1,1609), (15332,0,2,1693), (16211,0,4,6571)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover24 : cover 393217 16384 rules row24 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid24 : row24.all (validRowT A216468Primes.table 393217) = true := by decide +kernel
theorem seg24 (m : ℕ) (hlo : 393217 ≤ m) (hhi : m < 409601) : Done m := by
  have hj : m-393217 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 393217 16384 rules row24 cover24 valid24 (m-393217) hj
  have he : 393217+(m-393217)=m := by omega
  rwa [he] at h

def row25 : List Row := [(880,0,1,1373), (1319,0,4,1487), (2050,0,2,337), (2063,0,1,953), (2833,0,2,379), (3134,0,2,769), (4450,0,2,3929), (4637,0,5,6011), (5654,0,2,1423), (5697,0,1,2081), (5825,0,3,5107), (5858,0,1,577), (6027,0,3,2999), (6207,0,1,1451), (6644,0,3,719), (7110,0,3,1451), (7167,0,2,389), (7231,0,1,547), (7505,0,3,1289), (7600,0,4,317), (9158,0,1,367), (13074,0,3,1531), (13456,0,2,1249), (14325,0,1,1091), (14717,0,3,349), (14832,0,1,3433), (15125,0,2,1481), (16290,0,2,4733)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover25 : cover 409601 16384 rules row25 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid25 : row25.all (validRowT A216468Primes.table 409601) = true := by decide +kernel
theorem seg25 (m : ℕ) (hlo : 409601 ≤ m) (hhi : m < 425985) : Done m := by
  have hj : m-409601 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 409601 16384 rules row25 cover25 valid25 (m-409601) hj
  have he : 409601+(m-409601)=m := by omega
  rwa [he] at h

def row26 : List Row := [(754,0,2,863), (1076,0,1,2089), (1304,0,2,409), (1854,0,3,599), (2293,0,2,761), (2634,0,1,2239), (2755,0,3,2267), (3015,0,4,4561), (3133,0,3,2393), (3294,0,4,2791), (3393,0,3,701), (4409,0,1,491), (7085,0,1,881), (7225,0,1,2707), (7974,0,4,503), (8068,0,2,619), (8361,0,1,499), (8493,0,1,827), (8850,0,2,503), (8982,0,4,5531), (9477,0,1,2963), (9481,0,4,1069), (9494,0,2,941), (10184,0,5,7417), (10218,0,1,2281), (10774,0,1,1663), (11281,0,1,2593), (11544,0,2,3511), (12154,0,1,383), (12241,0,1,3593), (13749,0,2,2423), (14360,0,2,2551), (14416,0,1,2971), (15306,0,1,1399), (15654,0,1,587), (15742,0,1,421), (16099,0,2,349)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover26 : cover 425985 16384 rules row26 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid26 : row26.all (validRowT A216468Primes.table 425985) = true := by decide +kernel
theorem seg26 (m : ℕ) (hlo : 425985 ≤ m) (hhi : m < 442369) : Done m := by
  have hj : m-425985 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 425985 16384 rules row26 cover26 valid26 (m-425985) hj
  have he : 425985+(m-425985)=m := by omega
  rwa [he] at h

def row27 : List Row := [(786,0,1,577), (1189,0,2,4217), (1925,0,5,877), (2156,0,4,409), (2526,0,2,503), (2916,0,2,409), (3212,0,6,2207), (3701,0,1,1063), (3971,0,3,3529), (4327,0,3,1483), (4811,0,3,419), (5122,0,4,6173), (5188,0,1,467), (5802,0,3,317), (5809,1,16412,47581738054252715376), (6088,0,1,1021), (6582,0,3,683), (6644,0,4,353), (7018,0,2,1723), (7891,0,1,557), (7938,0,4,1951), (8493,0,2,359), (8658,0,1,433), (9542,0,2,643), (10323,0,3,1471), (10439,0,5,521), (10824,0,1,1031), (10829,0,3,1289), (10850,0,6,1151), (11766,0,2,4657), (13515,0,3,3541), (13680,0,1,1567), (13942,0,1,439), (14124,0,2,877), (14161,0,1,1553), (14217,0,2,809), (15224,0,1,811), (15372,0,3,757), (15385,0,1,397), (15548,0,1,2063), (15643,0,3,761), (15983,0,4,383), (16287,0,2,2243)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover27 : cover 442369 16384 rules row27 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid27 : row27.all (validRowT A216468Primes.table 442369) = true := by decide +kernel
theorem seg27 (m : ℕ) (hlo : 442369 ≤ m) (hhi : m < 458753) : Done m := by
  have hj : m-442369 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 442369 16384 rules row27 cover27 valid27 (m-442369) hj
  have he : 442369+(m-442369)=m := by omega
  rwa [he] at h

def row28 : List Row := [(88,0,2,1627), (330,0,2,823), (722,0,2,4259), (893,1,19900,46932973374348684660), (1045,0,6,1277), (1162,0,2,3671), (1590,0,1,653), (2321,0,2,1543), (2376,0,2,997), (2444,0,2,487), (2870,0,1,941), (3090,0,3,5087), (3629,0,1,3467), (3915,0,6,2251), (4638,0,3,2753), (5040,0,1,2609), (5660,0,1,347), (6687,0,1,2969), (7347,0,6,347), (8615,0,1,739), (8667,0,2,1181), (9317,0,3,5573), (9495,0,4,859), (9577,0,3,439), (9635,1,11841,49311665875164312959), (10153,1,3785,50428963340545697159), (10350,0,3,3167), (10592,0,4,739), (11398,0,2,1871), (11414,0,3,4483), (11457,0,1,389), (11671,0,1,2113), (12220,0,3,547), (12586,0,3,359), (12685,0,3,701), (12958,0,2,1931), (13217,0,2,797), (14060,0,1,3301), (14933,0,1,2861), (15389,0,3,5903), (15960,1,3564,50573131356736079242)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover28 : cover 458753 16384 rules row28 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid28 : row28.all (validRowT A216468Primes.table 458753) = true := by decide +kernel
theorem seg28 (m : ℕ) (hlo : 458753 ≤ m) (hhi : m < 475137) : Done m := by
  have hj : m-458753 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 458753 16384 rules row28 cover28 valid28 (m-458753) hj
  have he : 458753+(m-458753)=m := by omega
  rwa [he] at h

def row29 : List Row := [(239,0,1,829), (588,0,2,467), (622,0,2,3389), (1040,0,1,2753), (1688,0,6,6991), (1751,0,2,2039), (2125,0,1,2531), (2184,0,1,653), (2234,0,2,1753), (2351,0,4,3613), (2609,0,3,2341), (2967,0,1,359), (3294,0,2,1559), (3396,0,1,3221), (3471,0,3,3023), (4126,0,2,1297), (4802,0,3,401), (4933,0,4,631), (5725,0,2,467), (5788,0,2,2423), (6418,0,1,587), (6539,0,2,2063), (7200,0,3,2927), (7915,0,1,1367), (7969,0,2,5351), (8076,0,1,821), (8443,0,2,1583), (8747,0,3,5737), (8784,0,1,3733), (8830,0,5,2347), (9259,0,2,607), (10463,0,1,641), (10700,0,2,1033), (10881,0,3,823), (11085,0,1,1453), (11380,0,4,487), (11501,0,5,947), (11635,0,3,881), (11716,0,5,3319), (12281,0,3,337), (12304,0,1,607), (12372,0,1,449), (12377,0,2,443), (12537,0,6,379), (12762,0,2,757), (12821,0,1,449), (13824,0,1,2801), (14119,0,1,809), (14257,0,2,617), (14339,0,5,1907), (15193,0,1,1979), (16381,0,2,3557)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover29 : cover 475137 16384 rules row29 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid29 : row29.all (validRowT A216468Primes.table 475137) = true := by decide +kernel
theorem seg29 (m : ℕ) (hlo : 475137 ≤ m) (hhi : m < 491521) : Done m := by
  have hj : m-475137 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 475137 16384 rules row29 cover29 valid29 (m-475137) hj
  have he : 475137+(m-475137)=m := by omega
  rwa [he] at h

def row30 : List Row := [(616,0,1,1109), (646,0,4,937), (850,0,1,1031), (865,0,2,2647), (1052,1,2395,51221984092122568094), (1507,0,1,433), (2508,0,2,1429), (2698,0,2,3607), (3278,1,8743,50284830577484653975), (3455,0,5,2909), (3626,0,5,433), (3637,0,5,7603), (4104,0,1,2269), (4551,0,1,1933), (4731,0,6,4013), (4741,0,2,1627), (5030,0,2,571), (5111,0,3,3917), (5838,1,16657,49203614685684571534), (5877,0,3,2029), (6050,0,2,1427), (6161,0,1,1109), (6964,0,3,2621), (7799,0,2,349), (8308,0,3,463), (8499,0,2,479), (8730,0,5,1237), (8847,0,1,647), (9263,0,3,2917), (9512,0,3,6491), (9716,0,1,1697), (9801,1,1394,51942912065289416113), (9835,0,2,2039), (10139,1,2706,51474326494697573807), (10249,1,9988,50248784205472103840), (10464,0,5,367), (10623,0,2,1409), (11122,1,1860,51798761675657409970), (11150,0,2,2141), (11887,0,3,3923), (12169,0,2,3011), (12793,0,1,1609), (13010,0,1,467), (14132,1,3366,51438315315642852787), (14721,0,3,5347), (15550,0,2,1289), (15771,0,2,947), (16316,0,3,1423)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover30 : cover 491521 16384 rules row30 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid30 : row30.all (validRowT A216468Primes.table 491521) = true := by decide +kernel
theorem seg30 (m : ℕ) (hlo : 491521 ≤ m) (hhi : m < 507905) : Done m := by
  have hj : m-491521 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 491521 16384 rules row30 cover30 valid30 (m-491521) hj
  have he : 491521+(m-491521)=m := by omega
  rwa [he] at h

def row31 : List Row := [(744,0,1,1531), (931,0,1,881), (1279,0,4,991), (1362,0,2,3229), (1657,1,4422,51366187318509405621), (1934,0,1,1087), (3604,0,1,1153), (3853,0,1,1423), (3918,0,1,761), (4010,0,3,2143), (4259,0,4,7349), (4321,0,2,3533), (4352,0,2,4423), (4678,0,1,653), (5645,0,4,1117), (5946,0,5,1753), (6464,0,4,4391), (6675,1,35873,45779330392541334923), (7637,0,1,757), (8026,0,1,1861), (8806,0,3,967), (8906,0,3,1117), (9082,0,3,569), (10016,0,2,3547), (10111,0,4,347), (11185,0,2,727), (11688,0,1,3259), (11794,0,2,5261), (12498,0,2,1427), (12733,0,4,5437), (12967,0,5,6691), (13902,0,1,787), (13983,0,3,439), (14446,0,4,2371), (14522,0,3,3527), (14544,0,3,1277), (15138,0,4,911), (15384,0,1,3527), (15447,0,1,1033), (15780,0,3,3433), (16216,0,5,4973)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover31 : cover 507905 16384 rules row31 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid31 : row31.all (validRowT A216468Primes.table 507905) = true := by decide +kernel
theorem seg31 (m : ℕ) (hlo : 507905 ≤ m) (hhi : m < 524289) : Done m := by
  have hj : m-507905 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 507905 16384 rules row31 cover31 valid31 (m-507905) hj
  have he : 507905+(m-507905)=m := by omega
  rwa [he] at h

def row32 : List Row := [(301,0,3,1987), (574,0,6,349), (617,0,1,811), (943,0,4,1013), (1262,0,1,3923), (1288,0,2,1997), (1384,0,1,439), (1406,0,6,1367), (1827,0,3,701), (1923,0,3,6229), (2047,0,1,317), (2417,0,1,3347), (2620,0,3,2251), (2682,0,1,661), (3148,0,1,487), (3213,0,1,1279), (3774,0,2,2557), (4486,1,667,52699851191724400060), (5069,0,1,3727), (5106,0,3,3539), (7196,0,4,883), (7737,0,3,571), (8534,0,1,977), (8672,0,3,947), (8842,0,1,761), (9127,0,1,1153), (9439,0,4,541), (9561,0,6,6709), (9637,0,1,421), (9660,0,6,3793), (10965,0,3,4201), (11056,0,1,1061), (11257,0,1,431), (11922,0,2,5527), (11936,0,1,661), (12087,0,1,409), (12746,0,5,1279), (12882,0,2,4721), (12973,0,1,349), (13131,0,3,1061), (14276,0,5,5851), (14440,0,1,1471), (14947,0,2,2687), (14962,0,1,383), (16145,0,2,1291)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover32 : cover 524289 16384 rules row32 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid32 : row32.all (validRowT A216468Primes.table 524289) = true := by decide +kernel
theorem seg32 (m : ℕ) (hlo : 524289 ≤ m) (hhi : m < 540673) : Done m := by
  have hj : m-524289 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 524289 16384 rules row32 cover32 valid32 (m-524289) hj
  have he : 524289+(m-524289)=m := by omega
  rwa [he] at h

def row33 : List Row := [(843,0,3,4787), (1027,0,2,3259), (1588,0,5,2903), (1742,0,2,389), (1921,0,2,2027), (3050,0,1,2111), (3222,1,771,52988222382711645637), (3627,0,1,397), (3858,0,3,727), (5276,0,2,1433), (5899,0,6,709), (6333,0,2,953), (6549,0,6,8747), (6758,0,3,5711), (7065,0,6,1873), (7355,0,5,4729), (7407,0,2,401), (7780,0,3,4111), (8045,0,3,4621), (8510,0,1,1129), (9050,0,2,439), (9376,0,1,419), (9750,0,2,1889), (10064,0,2,5231), (10190,0,2,443), (10926,0,2,919), (11118,0,2,1451), (11377,0,3,3793), (11976,0,1,373), (12114,0,5,743), (12137,0,1,3463), (12451,0,5,617), (12847,0,1,2671), (13548,0,5,2267), (13549,0,1,487), (13691,0,5,7541), (15168,0,5,449), (15608,0,3,3413)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover33 : cover 540673 16384 rules row33 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid33 : row33.all (validRowT A216468Primes.table 540673) = true := by decide +kernel
theorem seg33 (m : ℕ) (hlo : 540673 ≤ m) (hhi : m < 557057) : Done m := by
  have hj : m-540673 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 540673 16384 rules row33 cover33 valid33 (m-540673) hj
  have he : 540673+(m-540673)=m := by omega
  rwa [he] at h

def row34 : List Row := [(438,0,6,491), (509,0,4,1129), (960,0,3,2551), (1330,0,2,397), (1572,0,5,8501), (2290,0,3,5227), (2323,0,3,1231), (2664,0,2,1571), (2968,0,4,1709), (3093,0,3,2003), (3189,0,2,1039), (3423,1,3441,52952246413815606737), (3712,0,2,397), (4570,0,1,401), (4647,0,5,739), (4960,0,1,577), (4975,0,2,839), (5828,0,2,3923), (6680,0,1,379), (6855,0,1,743), (7373,0,1,3067), (7747,0,1,1699), (8079,0,2,397), (8153,0,2,2477), (8241,0,2,5791), (8418,0,2,499), (8989,0,6,4283), (9003,0,1,1601), (10565,0,1,2113), (10675,0,1,3863), (10680,0,2,691), (11124,0,1,1319), (11230,0,2,457), (11724,0,3,5479), (13264,0,4,367), (13271,0,2,2963), (13700,0,2,2837), (13994,0,3,941), (14369,0,1,563), (14475,0,2,2557), (14844,0,1,461), (14896,0,1,587), (15178,0,2,593), (15344,0,2,1831), (15986,0,1,431), (16085,0,1,3613), (16230,0,2,1493), (16241,1,3170,53456878373625054682), (16345,0,1,1453)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover34 : cover 557057 16384 rules row34 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid34 : row34.all (validRowT A216468Primes.table 557057) = true := by decide +kernel
theorem seg34 (m : ℕ) (hlo : 557057 ≤ m) (hhi : m < 573441) : Done m := by
  have hj : m-557057 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 557057 16384 rules row34 cover34 valid34 (m-557057) hj
  have he : 557057+(m-557057)=m := by omega
  rwa [he] at h

def row35 : List Row := [(262,0,2,1459), (338,0,1,4019), (1017,0,2,3511), (1155,0,1,337), (1549,0,2,577), (2530,0,1,2531), (2706,0,1,347), (2941,0,2,991), (2959,0,1,2287), (3036,0,3,2677), (3495,0,1,367), (4266,0,5,409), (5086,0,2,2591), (6136,0,2,2273), (6455,0,4,673), (6693,0,1,3511), (7122,0,4,1427), (8034,0,3,769), (8104,0,3,773), (8327,0,5,5701), (8650,0,2,353), (8661,0,1,797), (9251,0,2,3767), (9732,0,3,5813), (10208,0,1,1019), (11247,0,2,593), (11341,0,1,2441), (11473,0,1,1579), (11984,0,2,541), (12097,0,3,4129), (12111,0,2,757), (12119,1,4829,53492959964403002848), (12560,0,1,1361), (13132,0,1,1999), (13601,1,6779,53060438435352731103), (14056,0,1,1709), (14227,0,5,2633), (14536,0,3,1367), (15030,0,3,1871)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover35 : cover 573441 16384 rules row35 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid35 : row35.all (validRowT A216468Primes.table 573441) = true := by decide +kernel
theorem seg35 (m : ℕ) (hlo : 573441 ≤ m) (hhi : m < 589825) : Done m := by
  have hj : m-573441 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 573441 16384 rules row35 cover35 valid35 (m-573441) hj
  have he : 573441+(m-573441)=m := by omega
  rwa [he] at h

def row36 : List Row := [(3,0,3,601), (358,0,4,443), (1480,0,5,8933), (1576,1,1494,54249846305677325799), (1610,0,1,823), (1671,0,4,881), (1694,0,2,2897), (1814,0,2,1231), (2408,0,2,1201), (2596,0,1,3779), (2640,0,5,2069), (2936,0,3,2029), (3955,0,1,617), (4150,0,2,379), (4730,0,2,523), (4800,0,1,1087), (4876,0,3,577), (5009,0,4,1699), (5698,0,1,499), (5745,0,3,2707), (5818,0,4,6173), (5918,0,1,827), (5957,0,5,4457), (6291,0,1,3643), (6478,0,3,617), (7032,0,1,457), (7759,0,3,449), (8063,0,1,1949), (8298,0,1,2689), (8771,0,4,6389), (8800,0,3,2767), (8825,0,1,907), (9166,0,5,691), (9218,0,1,911), (9371,0,2,641), (9408,0,1,883), (10035,0,1,3739), (10357,0,5,401), (10401,0,1,3637), (10687,0,2,751), (10780,0,2,701), (11465,0,1,1427), (11763,0,2,347), (12704,0,1,401), (12881,0,4,1319), (13012,0,2,503), (14134,1,8601,53276716830737505768), (14556,0,1,1229), (14600,0,4,1049), (15183,0,3,383), (16085,0,3,1163), (16202,0,2,397)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover36 : cover 589825 16384 rules row36 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid36 : row36.all (validRowT A216468Primes.table 589825) = true := by decide +kernel
theorem seg36 (m : ℕ) (hlo : 589825 ≤ m) (hhi : m < 606209) : Done m := by
  have hj : m-589825 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 589825 16384 rules row36 cover36 valid36 (m-589825) hj
  have he : 589825+(m-589825)=m := by omega
  rwa [he] at h

def row37 : List Row := [(350,0,4,467), (441,0,6,1009), (1043,0,6,7879), (1403,0,3,647), (2113,0,4,2357), (2542,0,1,541), (2573,0,3,1543), (3019,0,2,1409), (3151,0,1,941), (3639,0,1,2617), (4784,0,3,881), (5275,0,2,1109), (6386,0,1,439), (6799,0,1,479), (6975,0,3,5557), (7896,0,2,1753), (8102,0,4,8179), (8135,0,3,5581), (8185,0,5,547), (8229,0,2,4019), (8273,0,1,4231), (9370,0,3,463), (10836,0,1,487), (10907,0,3,491), (10998,0,1,2857), (11089,0,1,509), (11372,0,1,547), (11757,0,1,919), (11791,0,6,2579), (12453,0,2,2399), (12622,0,1,2063), (12810,0,3,3461), (13099,0,2,2179), (13133,0,3,2089), (13419,0,5,1801), (13540,0,1,3769), (14661,0,2,727), (15324,0,1,563), (15376,0,5,1409), (15464,0,3,571), (15938,1,468,54646356672873727473), (16158,0,1,1277)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover37 : cover 606209 16384 rules row37 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid37 : row37.all (validRowT A216468Primes.table 606209) = true := by decide +kernel
theorem seg37 (m : ℕ) (hlo : 606209 ≤ m) (hhi : m < 622593) : Done m := by
  have hj : m-606209 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 606209 16384 rules row37 cover37 valid37 (m-606209) hj
  have he : 606209+(m-606209)=m := by omega
  rwa [he] at h

def row38 : List Row := [(760,0,1,857), (914,0,2,3271), (1013,0,2,1913), (1083,0,3,809), (1930,0,2,433), (2068,0,1,977), (2614,0,1,1759), (2713,0,4,1129), (3173,0,1,2969), (3201,0,2,331), (3602,0,1,1907), (4140,0,5,1367), (4163,0,6,2311), (4228,0,1,757), (4242,0,2,1259), (5659,0,3,2003), (5768,0,3,1373), (6101,0,2,1451), (6369,0,2,3739), (6418,0,1,2801), (6831,0,2,1033), (6964,0,4,809), (7305,0,2,1697), (7630,0,3,3547), (7635,0,2,3037), (7866,0,1,4219), (8328,0,1,3881), (8488,0,1,2591), (8796,0,1,2459), (8826,0,1,1229), (9093,0,4,601), (9277,0,2,4909), (9476,0,1,1217), (9967,0,1,337), (10003,0,1,859), (10076,0,2,769), (10549,0,1,3253), (10908,0,2,5437), (11188,0,1,1997), (12145,0,1,2377), (12497,0,6,10399), (12507,0,2,1579), (13432,0,1,853), (14249,0,2,6007), (14256,0,4,2089), (14304,0,1,2137), (15671,0,2,2377), (15874,0,4,317), (16232,0,2,4129)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover38 : cover 622593 16384 rules row38 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid38 : row38.all (validRowT A216468Primes.table 622593) = true := by decide +kernel
theorem seg38 (m : ℕ) (hlo : 622593 ≤ m) (hhi : m < 638977) : Done m := by
  have hj : m-622593 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 622593 16384 rules row38 cover38 valid38 (m-622593) hj
  have he : 622593+(m-622593)=m := by omega
  rwa [he] at h

def row39 : List Row := [(57,0,1,2137), (385,0,1,877), (1349,0,5,569), (1832,0,1,2347), (1991,0,6,6949), (2651,0,5,839), (2760,0,2,839), (3093,0,3,1487), (3431,0,2,2633), (3817,0,1,4241), (4069,0,1,2207), (4242,0,1,1291), (4773,0,1,937), (4784,0,1,449), (4818,0,4,1733), (4924,0,3,809), (6426,0,3,1049), (6541,0,5,1597), (7061,0,1,389), (7402,0,1,3373), (7904,0,1,557), (8315,1,20777,52627828936828472818), (8345,0,5,7193), (8637,0,4,1031), (9390,0,1,467), (9646,0,5,5107), (9840,0,5,4099), (10012,0,1,811), (10241,0,1,2591), (10592,0,1,2399), (11039,0,1,4157), (11270,0,1,809), (11418,0,1,2243), (11556,0,6,4523), (11637,0,2,5189), (12683,0,2,1747), (12778,0,2,4003), (12909,0,2,1721), (12971,0,2,5573), (13628,0,2,331), (14362,0,2,3877), (14604,0,1,3163), (15136,0,3,1811), (15930,0,1,677)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover39 : cover 638977 16384 rules row39 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid39 : row39.all (validRowT A216468Primes.table 638977) = true := by decide +kernel
theorem seg39 (m : ℕ) (hlo : 638977 ≤ m) (hhi : m < 655361) : Done m := by
  have hj : m-638977 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 638977 16384 rules row39 cover39 valid39 (m-638977) hj
  have he : 638977+(m-638977)=m := by omega
  rwa [he] at h

def row40 : List Row := [(1751,0,1,331), (2216,0,1,863), (2476,0,3,1039), (2697,0,1,3631), (2873,0,1,3271), (4507,0,4,1667), (5611,0,6,5099), (6305,0,5,751), (6579,0,1,1259), (6800,0,4,2411), (6998,0,5,3203), (7151,0,1,2861), (7697,0,3,1783), (8196,0,1,827), (8289,0,2,3163), (8571,0,1,389), (8630,0,6,353), (8794,0,4,593), (8948,0,3,1489), (9088,0,4,6563), (9556,0,4,1951), (11409,0,2,859), (11701,0,1,1277), (11860,0,1,2477), (11973,0,2,421), (12751,0,1,937), (13492,0,2,751), (14779,0,3,1619), (15045,0,1,2063), (15515,0,6,5939), (15973,0,6,389), (15991,0,2,607)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover40 : cover 655361 16384 rules row40 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid40 : row40.all (validRowT A216468Primes.table 655361) = true := by decide +kernel
theorem seg40 (m : ℕ) (hlo : 655361 ≤ m) (hhi : m < 671745) : Done m := by
  have hj : m-655361 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 655361 16384 rules row40 cover40 valid40 (m-655361) hj
  have he : 655361+(m-655361)=m := by omega
  rwa [he] at h

def row41 : List Row := [(41,0,3,3517), (282,0,2,419), (525,0,1,509), (663,0,2,2593), (1521,0,2,467), (1603,0,1,941), (1981,0,2,1009), (2735,0,1,3833), (3312,0,1,1097), (4214,0,1,691), (5464,0,4,4967), (5794,0,2,1301), (6249,0,1,577), (6535,0,1,383), (6757,0,3,2287), (7246,0,1,3391), (7586,0,1,491), (7601,0,1,947), (8000,0,4,887), (8187,0,3,1033), (8803,0,1,587), (9214,0,5,3137), (9237,0,1,1279), (9291,0,2,2399), (9577,0,1,3617), (10579,0,2,5851), (10890,0,2,673), (11260,0,4,1873), (11507,0,4,631), (12229,0,1,769), (12398,0,5,659), (13472,0,2,487), (14253,0,2,2851), (14443,0,6,457), (14798,0,3,1409), (15093,0,2,503), (15139,0,3,739), (15357,0,6,457), (15818,0,4,5689), (16364,0,1,1117)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover41 : cover 671745 16384 rules row41 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid41 : row41.all (validRowT A216468Primes.table 671745) = true := by decide +kernel
theorem seg41 (m : ℕ) (hlo : 671745 ≤ m) (hhi : m < 688129) : Done m := by
  have hj : m-671745 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 671745 16384 rules row41 cover41 valid41 (m-671745) hj
  have he : 671745+(m-671745)=m := by omega
  rwa [he] at h

def row42 : List Row := [(18,0,1,487), (999,0,1,1579), (1004,0,2,2269), (1634,0,1,947), (2037,0,3,1223), (2627,0,5,2687), (3274,0,1,2143), (3489,0,3,733), (3666,0,2,5351), (4348,0,3,571), (4706,0,2,743), (5140,0,2,367), (5300,0,1,2621), (5408,0,3,439), (6903,0,2,439), (8450,0,3,883), (9139,0,4,5209), (9335,0,1,827), (10019,0,1,1823), (10195,0,1,3967), (10255,0,3,1373), (10349,0,3,509), (10687,0,1,499), (11761,0,1,977), (12147,0,3,1307), (12569,0,3,1493), (13031,0,4,331), (13291,0,1,1237), (13323,0,2,6163), (13349,0,4,9029), (14357,0,3,347), (15106,0,3,1123), (15600,0,3,1901), (15743,0,1,1217), (15865,0,4,1523), (16212,0,1,337)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover42 : cover 688129 16384 rules row42 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid42 : row42.all (validRowT A216468Primes.table 688129) = true := by decide +kernel
theorem seg42 (m : ℕ) (hlo : 688129 ≤ m) (hhi : m < 704513) : Done m := by
  have hj : m-688129 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 688129 16384 rules row42 cover42 valid42 (m-688129) hj
  have he : 688129+(m-688129)=m := by omega
  rwa [he] at h

def row43 : List Row := [(118,0,4,5807), (119,0,1,1381), (1868,0,1,523), (3000,0,6,4513), (3034,0,2,359), (3095,0,5,8837), (3158,0,1,1543), (3192,0,1,2311), (3363,0,1,967), (3788,0,1,823), (3907,0,3,1289), (4156,0,2,661), (4534,0,1,859), (4578,0,1,1439), (4877,0,2,1459), (5080,0,2,607), (5248,0,2,569), (5267,0,3,439), (5820,0,3,383), (5860,0,1,1213), (7357,0,4,3533), (7510,0,5,2543), (7588,0,2,1549), (8449,0,3,3167), (9066,1,14097,54610451107115177480), (9076,0,2,409), (9398,0,1,1871), (9453,0,3,6857), (10077,0,1,1319), (11096,0,2,3557), (11254,0,5,1429), (11332,0,2,563), (11441,0,2,587), (11551,0,4,631), (11712,0,1,353), (12058,0,2,3467), (12401,0,6,1321), (12520,0,2,5441), (12729,0,1,1787), (12775,0,3,3877), (12867,0,1,751), (13223,0,2,1447), (13285,0,2,3407), (13545,0,3,1559), (13597,0,1,691), (13649,0,4,691), (16369,0,1,617)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover43 : cover 704513 16384 rules row43 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid43 : row43.all (validRowT A216468Primes.table 704513) = true := by decide +kernel
theorem seg43 (m : ℕ) (hlo : 704513 ≤ m) (hhi : m < 720897) : Done m := by
  have hj : m-704513 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 704513 16384 rules row43 cover43 valid43 (m-704513) hj
  have he : 704513+(m-704513)=m := by omega
  rwa [he] at h

def row44 : List Row := [(18,0,6,7103), (102,0,4,4933), (367,0,4,457), (920,0,1,2689), (1262,0,1,379), (1836,0,1,617), (1869,1,12610,54970844664797607435), (2083,0,2,983), (2584,0,1,1439), (2683,0,3,409), (3167,0,6,397), (3450,0,3,347), (3711,0,3,1831), (5180,0,3,2953), (5474,0,6,3391), (5712,0,2,877), (5783,0,1,317), (5977,0,2,523), (6310,0,2,1523), (6453,0,1,601), (7125,0,2,4513), (7169,0,1,1187), (7314,0,1,1021), (7868,0,2,1637), (8045,0,1,337), (8247,0,3,3229), (8315,0,1,349), (8390,0,1,1201), (9041,0,3,6991), (9342,0,3,1759), (9435,0,1,1697), (9677,0,2,3167), (9976,0,1,3347), (10975,0,1,953), (11355,0,1,1381), (12140,0,5,3433), (12228,0,2,4691), (13889,0,3,5749), (13908,0,2,3533), (14615,0,3,2011), (14935,0,1,877), (15012,0,1,653), (15278,0,3,6911), (16118,0,1,881), (16167,0,1,389)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover44 : cover 720897 16384 rules row44 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid44 : row44.all (validRowT A216468Primes.table 720897) = true := by decide +kernel
theorem seg44 (m : ℕ) (hlo : 720897 ≤ m) (hhi : m < 737281) : Done m := by
  have hj : m-720897 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 720897 16384 rules row44 cover44 valid44 (m-720897) hj
  have he : 720897+(m-720897)=m := by omega
  rwa [he] at h

def row45 : List Row := [(14,0,1,2281), (3166,0,2,3463), (3915,0,5,1873), (4172,0,3,1259), (4955,0,3,653), (5675,0,1,2609), (6059,0,4,8219), (6104,0,1,1103), (6720,0,1,541), (7347,0,2,577), (7417,0,3,4139), (8105,0,3,1499), (8127,0,2,2557), (8285,0,1,509), (9349,0,1,607), (9359,0,1,1873), (10163,0,1,1303), (10904,0,2,3851), (11091,0,4,2879), (11629,1,17241,54898769495766099472), (11652,0,1,1163), (11816,0,1,3221), (12135,0,4,353), (13786,0,3,499), (14028,0,4,547), (14250,0,2,353), (14336,0,2,4447), (14371,1,16083,55006891088387534355), (14731,0,5,1993), (15490,0,1,331), (15680,0,5,1523), (16036,0,1,449), (16345,0,1,2879), (16355,0,4,401)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover45 : cover 737281 16384 rules row45 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid45 : row45.all (validRowT A216468Primes.table 737281) = true := by decide +kernel
theorem seg45 (m : ℕ) (hlo : 737281 ≤ m) (hhi : m < 753665) : Done m := by
  have hj : m-737281 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 737281 16384 rules row45 cover45 valid45 (m-737281) hj
  have he : 737281+(m-737281)=m := by omega
  rwa [he] at h

def row46 : List Row := [(71,0,1,1021), (374,0,1,3581), (653,0,2,641), (1027,0,1,683), (1116,0,1,3767), (1809,0,3,1559), (1813,0,3,331), (1870,0,3,3089), (2143,0,2,379), (2374,0,4,499), (3243,0,3,6911), (3799,0,3,331), (4514,0,1,349), (4548,0,2,1889), (4573,0,2,353), (4727,0,6,757), (5808,0,1,683), (6807,0,1,2819), (6820,0,2,433), (7334,0,5,1249), (8673,0,2,6359), (8976,0,1,1499), (8981,0,3,2143), (9119,0,1,733), (9410,0,5,1051), (9856,0,5,617), (9982,0,3,5449), (10103,0,1,1013), (10208,0,2,2141), (10579,0,3,349), (10905,0,3,883), (11191,0,5,1223), (11352,0,3,1987), (11390,0,1,421), (12230,0,1,2551), (12350,0,2,1103), (12483,0,2,1613), (13076,0,2,3863), (13622,0,4,1259), (13847,0,4,601), (14033,0,3,1979), (14085,0,1,557), (14118,0,2,6211), (14679,0,3,491), (14700,0,1,4049)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover46 : cover 753665 16384 rules row46 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid46 : row46.all (validRowT A216468Primes.table 753665) = true := by decide +kernel
theorem seg46 (m : ℕ) (hlo : 753665 ≤ m) (hhi : m < 770049) : Done m := by
  have hj : m-753665 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 753665 16384 rules row46 cover46 valid46 (m-753665) hj
  have he : 753665+(m-753665)=m := by omega
  rwa [he] at h

def row47 : List Row := [(303,0,4,1237), (594,0,3,4297), (2089,0,5,2963), (2173,0,4,1951), (2204,0,1,2467), (2547,0,1,431), (2749,0,3,1787), (3347,0,2,769), (3592,0,6,389), (3938,0,3,4549), (4359,0,1,389), (4663,0,1,2269), (4960,0,3,347), (5048,1,117,56412630165031554594), (5302,0,2,1279), (5471,0,2,419), (5690,0,3,5437), (6221,0,1,739), (6320,0,2,3109), (6897,0,1,1297), (7149,0,3,397), (7156,0,5,5273), (8657,0,1,353), (8683,0,5,463), (8800,0,2,1847), (9089,0,5,1823), (9265,0,1,2153), (9767,0,4,467), (9882,0,1,773), (10196,0,3,811), (10394,0,1,2131), (10487,0,1,3361), (10641,0,1,571), (11208,0,1,2203), (11693,0,1,641), (12205,0,1,1559), (12419,0,2,4013), (12528,0,1,389), (12895,0,1,1987), (13298,0,6,2269), (13357,0,2,349), (14025,0,4,487), (14207,0,6,2039), (14372,0,1,421), (14449,0,4,691), (14744,0,2,421), (15271,0,1,887)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover47 : cover 770049 16384 rules row47 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid47 : row47.all (validRowT A216468Primes.table 770049) = true := by decide +kernel
theorem seg47 (m : ℕ) (hlo : 770049 ≤ m) (hhi : m < 786433) : Done m := by
  have hj : m-770049 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 770049 16384 rules row47 cover47 valid47 (m-770049) hj
  have he : 770049+(m-770049)=m := by omega
  rwa [he] at h

def row48 : List Row := [(221,0,2,1759), (254,0,6,1787), (445,0,1,439), (1318,0,4,5557), (1337,0,3,1543), (1381,0,1,3527), (1989,0,3,941), (2520,0,1,677), (3229,0,2,347), (3554,0,1,659), (3738,0,1,463), (3859,0,2,5209), (4509,1,2190,56628908560428920366), (4758,0,3,5659), (4956,0,1,1151), (4977,0,1,1459), (5917,0,2,1423), (6456,0,1,719), (6609,0,2,3041), (6843,1,26411,54574475146834253338), (6962,1,8891,55980108618784630312), (7074,0,2,2269), (7166,0,1,3011), (7200,0,4,1499), (8128,0,2,367), (8273,0,1,3217), (8552,0,1,743), (8751,0,2,571), (9417,0,3,991), (9862,0,3,2063), (10338,0,2,5507), (10558,0,5,1283), (10675,0,4,7691), (10691,0,2,1123), (10990,0,1,479), (11369,0,2,2711), (11559,0,3,6679), (11677,0,2,3221), (11934,0,2,929), (12831,0,1,4637), (12838,0,4,1303), (13278,0,1,4241), (13484,0,1,2053), (13579,0,1,827), (13876,0,1,347), (13957,0,2,701), (15269,0,3,6211), (15472,0,1,727), (16099,0,1,2239)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover48 : cover 786433 16384 rules row48 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid48 : row48.all (validRowT A216468Primes.table 786433) = true := by decide +kernel
theorem seg48 (m : ℕ) (hlo : 786433 ≤ m) (hhi : m < 802817) : Done m := by
  have hj : m-786433 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 786433 16384 rules row48 cover48 valid48 (m-786433) hj
  have he : 786433+(m-786433)=m := by omega
  rwa [he] at h

def row49 : List Row := [(280,0,2,823), (807,0,4,317), (1270,0,2,3847), (1382,0,5,5399), (2128,0,1,349), (2370,0,2,353), (2689,0,2,487), (2724,0,3,2459), (3092,0,4,9199), (3106,0,1,397), (3131,1,3634,56701106969298181686), (3147,0,2,1321), (3150,0,2,6247), (4085,0,1,347), (4301,0,3,853), (4928,0,4,317), (5017,0,2,491), (5588,0,3,2273), (5710,0,1,373), (5716,0,6,5683), (6594,0,1,967), (7476,0,2,1823), (7690,0,2,4663), (8141,0,3,659), (8262,0,2,503), (9702,0,2,1787), (10032,0,3,5953), (11249,0,3,653), (11477,0,5,431), (11649,0,1,3343), (12236,0,1,3767), (12673,0,2,6473), (12822,0,1,877), (12959,0,5,2711), (13105,0,5,2843), (13300,0,1,3301), (13765,0,2,419), (14465,0,2,2341), (15570,0,2,5009)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover49 : cover 802817 16384 rules row49 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid49 : row49.all (validRowT A216468Primes.table 802817) = true := by decide +kernel
theorem seg49 (m : ℕ) (hlo : 802817 ≤ m) (hhi : m < 819201) : Done m := by
  have hj : m-802817 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 802817 16384 rules row49 cover49 valid49 (m-802817) hj
  have he : 802817+(m-802817)=m := by omega
  rwa [he] at h

def row50 : List Row := [(21,0,2,1201), (33,0,3,2711), (293,0,4,1129), (395,1,16222,55727819061550202421), (876,0,1,607), (1723,0,4,3011), (1814,0,1,967), (2441,0,1,4027), (2569,0,1,991), (2651,0,1,479), (3307,0,1,1597), (3795,0,1,1861), (4165,0,2,3889), (4176,0,2,6761), (4784,0,3,541), (5491,0,3,1973), (6588,0,3,3433), (6789,0,1,823), (7215,0,3,499), (7469,0,1,983), (7794,0,5,4229), (8663,0,2,3833), (8796,0,1,2591), (9675,0,1,599), (10023,0,1,3083), (10933,0,1,557), (11011,0,1,1657), (11304,0,1,683), (11824,0,1,859), (12045,0,1,2647), (12485,0,1,733), (12529,0,3,4057), (12667,0,1,4933), (13130,0,1,887), (13338,0,3,1999), (13504,0,3,659), (13712,0,2,2767), (13917,0,4,389), (14747,0,2,3463), (14845,0,4,431), (16192,0,1,2069), (16203,0,2,941)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover50 : cover 819201 16384 rules row50 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid50 : row50.all (validRowT A216468Primes.table 819201) = true := by decide +kernel
theorem seg50 (m : ℕ) (hlo : 819201 ≤ m) (hhi : m < 835585) : Done m := by
  have hj : m-819201 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 819201 16384 rules row50 cover50 valid50 (m-819201) hj
  have he : 819201+(m-819201)=m := by omega
  rwa [he] at h

def row51 : List Row := [(123,0,1,487), (547,0,1,3709), (776,0,1,1019), (948,0,1,3803), (996,0,1,971), (2250,0,1,2221), (2510,0,2,1087), (2656,0,1,439), (3258,0,5,2003), (3284,0,2,6043), (3319,0,1,1117), (3737,0,1,4079), (4467,0,2,809), (4468,0,1,2857), (5303,0,2,523), (5550,0,2,5711), (5854,0,1,4397), (5970,0,1,977), (6077,0,4,1549), (6729,0,5,9431), (7756,0,3,1321), (9307,0,3,1637), (9356,0,1,1931), (9652,0,1,1669), (9740,0,2,1319), (9902,0,2,4583), (10997,0,1,439), (11189,0,1,547), (11214,0,3,1361), (11270,0,1,1433), (12314,0,1,439), (12590,0,5,4007), (12611,0,3,3079), (12761,0,4,509), (12952,0,1,1699), (13051,0,2,2621), (13461,0,2,733), (13513,0,1,383), (14140,0,2,389), (14290,0,2,727), (15193,0,1,587), (15346,0,2,373), (16292,0,2,2617)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover51 : cover 835585 16384 rules row51 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid51 : row51.all (validRowT A216468Primes.table 835585) = true := by decide +kernel
theorem seg51 (m : ℕ) (hlo : 835585 ≤ m) (hhi : m < 851969) : Done m := by
  have hj : m-835585 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 835585 16384 rules row51 cover51 valid51 (m-835585) hj
  have he : 835585+(m-835585)=m := by omega
  rwa [he] at h

def row52 : List Row := [(143,0,1,701), (168,0,2,1109), (454,0,2,373), (597,0,1,719), (782,0,1,761), (1206,0,3,1367), (1328,0,3,317), (2186,0,5,6679), (2552,0,1,631), (2586,0,6,8999), (2599,0,2,571), (3587,0,6,383), (3752,0,3,4759), (4352,0,1,929), (5052,0,2,3319), (5101,0,1,541), (6050,0,1,1429), (6185,0,4,7649), (6443,0,1,3643), (6817,0,2,367), (7290,0,1,3917), (7674,0,1,1453), (7685,0,2,379), (8192,0,3,491), (9273,0,1,1229), (9368,0,2,1823), (9658,0,5,1993), (9680,0,1,2179), (10244,1,9872,57097634937283151432), (10820,0,3,2129), (10989,0,2,541), (11099,0,1,337), (11619,0,2,3167), (13278,0,2,3301), (14006,0,1,419), (14032,0,2,431), (14334,0,2,5347), (14902,0,2,499), (15111,0,5,1217), (15144,0,2,929), (15227,0,1,1289)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover52 : cover 851969 16384 rules row52 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid52 : row52.all (validRowT A216468Primes.table 851969) = true := by decide +kernel
theorem seg52 (m : ℕ) (hlo : 851969 ≤ m) (hhi : m < 868353) : Done m := by
  have hj : m-851969 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 851969 16384 rules row52 cover52 valid52 (m-851969) hj
  have he : 851969+(m-851969)=m := by omega
  rwa [he] at h

def row53 : List Row := [(344,0,1,3217), (750,0,1,719), (871,0,1,2969), (1197,0,1,3847), (1491,0,1,521), (1850,0,2,5051), (1857,0,1,1993), (1967,1,3905,57782446109521774165), (2632,1,1037,58323089265574200921), (3089,0,5,7127), (4028,0,5,2663), (4252,0,2,4651), (4296,0,1,1433), (4494,1,12610,56917420574858421837), (4678,0,3,1697), (5165,0,3,761), (6144,0,3,863), (6695,0,3,5419), (7146,0,1,2801), (8274,0,1,3643), (8367,0,3,1901), (8762,0,2,5839), (8875,0,3,7121), (8994,0,3,2437), (10127,0,2,2963), (10970,0,2,569), (11839,0,5,8273), (12169,0,3,1901), (12839,0,6,349), (12931,0,4,853), (12987,0,3,401), (13011,0,1,2663), (13638,0,1,607), (13929,0,1,3061), (14181,0,2,1877), (14483,0,1,1033), (15923,0,6,10271), (16217,0,2,421), (16326,0,4,7193)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover53 : cover 868353 16384 rules row53 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid53 : row53.all (validRowT A216468Primes.table 868353) = true := by decide +kernel
theorem seg53 (m : ℕ) (hlo : 868353 ≤ m) (hhi : m < 884737) : Done m := by
  have hj : m-868353 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 868353 16384 rules row53 cover53 valid53 (m-868353) hj
  have he : 868353+(m-868353)=m := by omega
  rwa [he] at h

def row54 : List Row := [(559,0,1,4481), (1538,1,29332,55475599898884300362), (2202,0,1,499), (2670,0,3,1123), (2791,0,2,3371), (3286,0,1,2207), (3709,0,3,2801), (3852,0,4,5413), (3972,0,1,1613), (4464,0,2,353), (5337,0,6,9623), (5399,0,1,331), (6773,0,2,3583), (7115,0,1,593), (7141,0,3,1181), (8192,0,1,953), (9011,0,1,571), (9484,0,2,1889), (9666,0,4,1619), (10337,0,2,443), (10352,0,1,3089), (10781,0,3,613), (12636,0,1,1259), (12724,0,2,5381), (12753,1,1456,58827738817573891687), (13176,0,6,1249), (13191,0,2,461), (13894,0,3,761), (15558,0,1,3163)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover54 : cover 884737 16384 rules row54 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid54 : row54.all (validRowT A216468Primes.table 884737) = true := by decide +kernel
theorem seg54 (m : ℕ) (hlo : 884737 ≤ m) (hhi : m < 901121) : Done m := by
  have hj : m-884737 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 884737 16384 rules row54 cover54 valid54 (m-884737) hj
  have he : 884737+(m-884737)=m := by omega
  rwa [he] at h

def row55 : List Row := [(648,0,6,2777), (1873,0,2,6131), (2028,0,1,5011), (2325,0,3,2089), (3220,0,1,2803), (3589,0,4,6257), (3750,0,3,2377), (4023,0,1,967), (4550,0,2,1217), (4568,0,1,653), (4925,0,3,383), (5723,0,4,3167), (5889,0,1,2711), (5980,0,1,1163), (6368,0,2,773), (6966,0,2,6803), (7116,0,2,6619), (8026,1,9944,57710423751458487913), (8027,0,1,1451), (8378,0,1,3463), (9457,0,4,7873), (9584,0,2,1493), (10141,0,5,1151), (10229,0,2,6653), (10491,0,3,7013), (10970,0,2,449), (11274,0,3,1129), (11711,0,1,2053), (11828,0,2,1223), (11939,0,2,4549), (12026,0,1,641), (12049,1,15543,57349906953946719846), (12075,0,1,1217), (13133,0,5,8009), (13456,0,2,6481), (15535,0,6,1693), (16367,0,2,337)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover55 : cover 901121 16384 rules row55 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid55 : row55.all (validRowT A216468Primes.table 901121) = true := by decide +kernel
theorem seg55 (m : ℕ) (hlo : 901121 ≤ m) (hhi : m < 917505) : Done m := by
  have hj : m-901121 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 901121 16384 rules row55 cover55 valid55 (m-901121) hj
  have he : 901121+(m-901121)=m := by omega
  rwa [he] at h

def row56 : List Row := [(439,0,1,593), (592,0,2,433), (714,1,1452,59260295591163561585), (1587,0,1,2459), (2209,0,1,367), (2518,0,4,2683), (2544,0,1,2857), (3298,0,1,2689), (4546,0,1,757), (5114,0,5,2549), (5769,0,1,2521), (5810,0,2,2099), (6280,0,2,6703), (6704,0,3,787), (6983,0,1,317), (7243,0,2,6029), (7302,0,4,3209), (7406,0,1,821), (7515,0,2,401), (7749,0,2,499), (8941,0,1,2731), (9102,0,2,1693), (10804,0,1,1123), (10823,0,2,331), (11042,1,9944,58215126080003726962), (11335,0,1,349), (11421,0,1,317), (11515,0,3,1249), (12253,0,1,3881), (13191,0,4,2447), (13664,0,2,1039), (14151,0,1,719), (16091,0,1,569), (16338,0,2,1777)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover56 : cover 917505 16384 rules row56 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid56 : row56.all (validRowT A216468Primes.table 917505) = true := by decide +kernel
theorem seg56 (m : ℕ) (hlo : 917505 ≤ m) (hhi : m < 933889) : Done m := by
  have hj : m-917505 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 917505 16384 rules row56 cover56 valid56 (m-917505) hj
  have he : 917505+(m-917505)=m := by omega
  rwa [he] at h

def row57 : List Row := [(588,0,2,4957), (752,0,2,3253), (999,0,1,2549), (1600,0,1,4019), (1669,0,2,4481), (2062,0,1,457), (2605,0,1,2311), (2684,0,1,571), (2926,0,1,619), (2930,0,1,2591), (3045,0,2,331), (3316,0,1,419), (3591,0,3,401), (4350,0,1,1063), (4646,0,2,383), (4673,0,2,2411), (5145,0,1,647), (6003,0,1,3461), (6142,0,1,443), (6839,0,2,773), (7634,0,2,4787), (8365,0,1,523), (8552,0,1,719), (8607,0,4,1481), (8789,0,2,941), (8991,0,2,1783), (9079,0,2,751), (9106,0,2,1151), (9233,0,5,631), (9259,0,2,2521), (10085,0,1,1663), (10788,0,1,3559), (10910,1,17065,57566238220420863603), (12416,0,3,503), (12930,0,1,499), (13604,0,2,4523), (13798,0,3,3847), (13942,0,1,1181), (14077,1,510,59548666773556676218), (14388,0,1,4253), (14454,0,2,5431), (14693,0,4,2467), (15114,0,1,337), (15140,0,1,4861), (16014,0,1,3761), (16152,0,2,3329), (16245,0,1,863), (16269,0,2,4457)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover57 : cover 933889 16384 rules row57 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid57 : row57.all (validRowT A216468Primes.table 933889) = true := by decide +kernel
theorem seg57 (m : ℕ) (hlo : 933889 ≤ m) (hhi : m < 950273) : Done m := by
  have hj : m-933889 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 933889 16384 rules row57 cover57 valid57 (m-933889) hj
  have he : 933889+(m-933889)=m := by omega
  rwa [he] at h

def row58 : List Row := [(345,0,3,479), (384,0,1,1949), (807,0,5,479), (1011,0,5,10151), (1081,0,3,3571), (1557,0,2,3529), (1957,0,2,1087), (2786,0,1,1291), (2827,0,5,11177), (2963,0,2,5903), (2992,0,1,2663), (3798,0,3,1303), (3886,0,2,3253), (4084,0,3,461), (4322,0,2,6967), (6016,0,3,4657), (6551,0,3,569), (6764,0,1,4723), (6793,0,1,911), (6944,0,3,947), (8012,0,1,887), (8220,0,1,823), (8436,0,3,907), (9019,0,1,1997), (9177,0,1,337), (9713,0,1,4519), (9936,0,3,467), (9983,0,4,1949), (11109,0,1,509), (11208,0,1,463), (11286,0,1,4637), (12055,0,1,487), (12198,0,1,1097), (12555,0,1,829), (12760,0,4,641), (12968,0,4,479), (13831,0,2,569), (14882,0,2,619), (15326,0,2,1429), (15591,0,1,433)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover58 : cover 950273 16384 rules row58 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid58 : row58.all (validRowT A216468Primes.table 950273) = true := by decide +kernel
theorem seg58 (m : ℕ) (hlo : 950273 ≤ m) (hhi : m < 966657) : Done m := by
  have hj : m-950273 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 950273 16384 rules row58 cover58 valid58 (m-950273) hj
  have he : 950273+(m-950273)=m := by omega
  rwa [he] at h

def row59 : List Row := [(461,0,1,1423), (1094,0,1,379), (1381,0,2,337), (1446,0,5,1567), (2173,0,2,2371), (2239,0,4,2593), (2415,0,4,3851), (2564,0,3,5179), (3122,0,3,1753), (3427,0,2,601), (3936,0,1,563), (4058,0,1,2203), (4519,0,3,2953), (5912,0,1,683), (6066,0,2,719), (6082,0,2,401), (6155,0,2,3539), (6198,0,1,827), (6282,0,4,4793), (6389,0,2,877), (7397,0,4,4337), (8733,0,1,433), (9074,0,3,337), (9821,0,1,2111), (11273,0,4,2203), (11489,0,4,1171), (12831,0,2,769), (12964,0,1,1459), (13058,0,4,1657), (13374,0,3,7307), (13744,0,1,479), (14774,0,2,383), (15192,0,4,1663), (15559,0,2,7351), (15959,0,3,557), (15992,0,3,2791), (16105,0,1,1627), (16377,0,2,349)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover59 : cover 966657 16384 rules row59 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid59 : row59.all (validRowT A216468Primes.table 966657) = true := by decide +kernel
theorem seg59 (m : ℕ) (hlo : 966657 ≤ m) (hhi : m < 983041) : Done m := by
  have hj : m-966657 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 966657 16384 rules row59 cover59 valid59 (m-966657) hj
  have he : 966657+(m-966657)=m := by omega
  rwa [he] at h

def row60 : List Row := [(269,0,2,2399), (440,0,4,7187), (1060,0,3,1061), (1101,0,1,1229), (1441,0,1,1021), (1683,0,2,379), (1710,0,3,3607), (2086,0,4,2749), (2240,0,1,2551), (2277,0,2,4909), (3261,0,3,631), (3569,0,2,6317), (3971,0,1,599), (4247,0,2,1931), (5131,0,1,2953), (5251,0,3,9133), (6307,0,1,1637), (6337,0,1,2657), (6541,0,2,1187), (6805,0,2,1091), (6912,0,2,1453), (7022,0,6,4283), (8261,0,1,1493), (8771,0,1,1223), (8903,0,3,3217), (9024,0,4,953), (9278,0,1,1489), (10061,0,1,571), (10828,0,2,479), (10879,0,4,509), (12151,0,2,443), (12309,0,3,3517), (12794,0,3,431), (13002,0,1,1783), (13761,0,2,5351), (14142,0,3,9103), (14337,0,2,1627), (14569,0,2,379), (14839,0,5,9803), (15108,1,43673,55547780870270305913), (15165,0,2,7243), (15169,0,3,593), (15305,0,5,4339), (15994,0,1,331), (16053,0,3,331)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover60 : cover 983041 16384 rules row60 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid60 : row60.all (validRowT A216468Primes.table 983041) = true := by decide +kernel
theorem seg60 (m : ℕ) (hlo : 983041 ≤ m) (hhi : m < 999425) : Done m := by
  have hj : m-983041 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 983041 16384 rules row60 cover60 valid60 (m-983041) hj
  have he : 983041+(m-983041)=m := by omega
  rwa [he] at h

def row61 : List Row := [(681,0,2,1553), (1760,0,3,3061), (2559,0,1,1831), (2958,0,4,317), (3240,0,5,7883), (3434,0,2,1097), (4267,0,4,10531), (5286,0,4,397), (5865,0,1,569), (6193,0,1,3229), (7795,0,1,1997), (7985,0,6,2251), (8179,0,2,2441), (9687,0,1,3461), (10901,0,2,433), (11050,0,2,4583), (11640,0,2,5231), (11715,0,2,443), (12058,0,3,877), (12363,1,7770,59801009167537550985), (12426,0,1,2663), (12514,0,2,2293), (13408,0,1,1847), (13746,0,5,563), (14318,0,1,3253), (14927,0,1,3529), (14944,0,2,383)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover61 : cover 999425 16384 rules row61 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid61 : row61.all (validRowT A216468Primes.table 999425) = true := by decide +kernel
theorem seg61 (m : ℕ) (hlo : 999425 ≤ m) (hhi : m < 1015809) : Done m := by
  have hj : m-999425 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 999425 16384 rules row61 cover61 valid61 (m-999425) hj
  have he : 999425+(m-999425)=m := by omega
  rwa [he] at h

def row62 : List Row := [(259,0,4,1693), (753,0,1,1051), (943,0,6,907), (1182,0,2,2239), (2081,0,3,683), (2146,0,2,5059), (2503,0,2,4597), (2590,0,1,359), (2609,0,1,1097), (2708,0,2,4567), (3253,0,5,1367), (3812,0,3,487), (4236,0,2,1861), (4912,0,1,1301), (5116,0,1,1429), (5396,0,1,2741), (5461,0,1,653), (6056,0,1,421), (7166,0,1,3559), (7783,0,5,499), (7947,0,1,4421), (8098,0,1,4019), (8251,0,1,521), (8849,0,2,1831), (8878,0,2,787), (8992,0,2,1693), (9081,0,3,461), (9374,0,1,401), (10095,0,1,2341), (10862,0,3,8609), (11233,0,1,3001), (11270,0,1,577), (11309,0,1,1367), (11412,0,3,643), (11540,0,2,1237), (12413,0,2,7703), (13623,0,1,2179), (13960,0,4,2621), (14174,0,5,1483), (14203,0,3,2969), (14704,0,3,911), (14957,0,1,3673), (15780,1,10219,59837055582529150605), (16006,0,2,569), (16010,0,1,5039), (16340,0,1,5347)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover62 : cover 1015809 16384 rules row62 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid62 : row62.all (validRowT A216468Primes.table 1015809) = true := by decide +kernel
theorem seg62 (m : ℕ) (hlo : 1015809 ≤ m) (hhi : m < 1032193) : Done m := by
  have hj : m-1015809 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 1015809 16384 rules row62 cover62 valid62 (m-1015809) hj
  have he : 1015809+(m-1015809)=m := by omega
  rwa [he] at h

def row63 : List Row := [(88,0,2,6733), (341,0,1,1951), (855,0,3,1151), (1404,0,5,3529), (1892,0,3,2111), (2002,0,1,359), (2179,0,1,701), (2324,0,6,4273), (2493,0,2,349), (2696,0,1,877), (4378,0,3,547), (4397,0,2,577), (5203,0,2,601), (6282,0,2,823), (6776,0,5,487), (6876,0,2,2843), (7436,0,5,887), (7459,0,2,2039), (8580,0,1,433), (8801,0,1,809), (9342,0,3,8467), (9516,0,1,487), (9606,0,3,727), (9753,0,1,2549), (10447,0,1,1451), (10451,1,8925,60017305172300822160), (11502,0,1,431), (12661,0,2,1709), (12779,0,2,1117), (12870,0,1,571), (13203,0,3,503), (13255,0,2,461), (13868,0,2,719), (13900,0,4,3271), (13967,0,5,2267), (15852,0,1,353)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover63 : cover 1032193 16384 rules row63 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid63 : row63.all (validRowT A216468Primes.table 1032193) = true := by decide +kernel
theorem seg63 (m : ℕ) (hlo : 1032193 ≤ m) (hhi : m < 1048577) : Done m := by
  have hj : m-1032193 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 1032193 16384 rules row63 cover63 valid63 (m-1032193) hj
  have he : 1032193+(m-1032193)=m := by omega
  rwa [he] at h

def row64 : List Row := [(568,0,5,4093), (931,0,2,457), (1399,0,1,563), (1426,0,1,2081), (2159,0,1,577), (2401,0,2,4339), (3934,0,2,4273), (4187,0,1,1601), (5745,0,5,1307), (5859,0,5,2609), (6353,0,1,5563), (6397,0,1,331), (7544,0,2,2677), (7593,0,1,769), (7731,0,2,3533), (7791,0,1,677), (7918,0,1,977), (8498,0,1,2713), (8963,0,2,1759), (9236,0,1,613), (9374,0,2,733), (9792,0,1,2971), (10039,0,2,2351), (10052,0,2,379), (10445,0,2,1297), (10921,0,1,2903), (11014,0,4,9491), (11729,0,2,677), (11938,0,4,1823), (12393,0,1,443), (12502,0,6,1019), (12832,0,1,1231), (12850,0,4,499), (12965,0,4,359), (13445,0,3,631), (14127,0,2,3001), (14395,0,1,4363), (14512,0,1,1511), (14930,0,2,3191), (15365,0,1,4049), (15876,0,2,389), (16201,0,1,373), (16371,0,1,619)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover64 : cover 1048577 16384 rules row64 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid64 : row64.all (validRowT A216468Primes.table 1048577) = true := by decide +kernel
theorem seg64 (m : ℕ) (hlo : 1048577 ≤ m) (hhi : m < 1064961) : Done m := by
  have hj : m-1048577 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 1048577 16384 rules row64 cover64 valid64 (m-1048577) hj
  have he : 1048577+(m-1048577)=m := by omega
  rwa [he] at h

def row65 : List Row := [(353,0,3,7433), (961,0,2,5821), (988,0,1,4409), (1126,0,4,467), (2384,0,2,647), (3011,0,2,787), (3606,0,1,967), (4151,0,1,1051), (4503,0,1,2551), (4844,0,3,3187), (4892,0,1,1867), (5288,1,13439,59981293984660360850), (5460,0,1,823), (5592,0,3,1321), (5761,0,1,397), (6157,0,2,1697), (6359,0,2,331), (6630,0,1,547), (6777,0,1,1171), (7020,0,1,2083), (7284,0,1,2371), (7841,0,1,3517), (7867,0,2,1109), (7899,0,4,1187), (8042,0,1,431), (8611,0,1,2699), (8754,0,1,3491), (8962,0,1,3719), (9827,0,5,467), (9981,0,1,3691), (10100,0,2,1087), (10165,0,2,6949), (10473,0,1,4463), (10803,0,2,5987), (11375,0,4,1489), (11848,0,1,2633), (11899,0,1,2377), (12053,0,1,1663), (12256,0,1,3709), (12659,0,5,3271), (12982,0,1,509), (13268,0,1,911), (13446,0,3,2999), (13619,0,2,2837), (14104,0,4,1787), (14403,0,3,2939), (14429,0,3,2699), (14620,0,2,4483), (15056,0,1,4603), (15379,0,1,1663), (15420,0,6,1867), (15589,0,1,5231), (15899,0,1,3221)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover65 : cover 1064961 16384 rules row65 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid65 : row65.all (validRowT A216468Primes.table 1064961) = true := by decide +kernel
theorem seg65 (m : ℕ) (hlo : 1064961 ≤ m) (hhi : m < 1081345) : Done m := by
  have hj : m-1064961 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 1064961 16384 rules row65 cover65 valid65 (m-1064961) hj
  have he : 1064961+(m-1064961)=m := by omega
  rwa [he] at h

def row66 : List Row := [(212,0,3,4639), (294,0,1,733), (602,0,3,599), (763,0,1,3539), (1844,0,1,1949), (2149,0,1,383), (3204,0,2,4513), (3524,0,1,3373), (4099,0,3,8623), (4330,0,2,2203), (5078,0,1,1801), (5200,0,1,5233), (5448,0,4,2357), (5617,0,3,347), (6872,0,3,1051), (6885,0,6,823), (7143,0,3,4271), (7314,0,3,877), (7410,0,1,1879), (7468,0,2,4799), (7671,0,4,10709), (7930,0,3,3623), (8073,0,4,6529), (8342,0,1,587), (9277,0,2,983), (9881,0,2,883), (9992,0,5,1447), (11048,0,2,4481), (11227,0,2,1789), (11228,0,1,937), (11388,0,1,433), (13149,0,1,3889), (13243,0,1,577), (13435,0,3,1381), (13606,0,1,2441), (14010,0,3,353), (14480,0,3,3593), (14860,0,3,5189), (14941,0,1,2203), (14985,0,1,569), (15062,0,3,1999), (15315,0,1,2659), (15608,0,5,5101), (15627,0,2,811), (15822,0,2,827)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover66 : cover 1081345 16384 rules row66 = fullMask 16384 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid66 : row66.all (validRowT A216468Primes.table 1081345) = true := by decide +kernel
theorem seg66 (m : ℕ) (hlo : 1081345 ≤ m) (hhi : m < 1097729) : Done m := by
  have hj : m-1081345 < 16384 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 1081345 16384 rules row66 cover66 valid66 (m-1081345) hj
  have he : 1081345+(m-1081345)=m := by omega
  rwa [he] at h

def row67 : List Row := [(478,0,2,1861), (1070,0,3,937), (2425,0,2,2243), (3034,0,1,439), (3195,0,1,691), (3408,0,2,2333), (3764,0,2,853), (3948,0,4,743), (4567,0,1,379), (5179,0,1,739), (5469,0,1,919), (6041,0,4,8311)]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem cover67 : cover 1097729 6176 rules row67 = fullMask 6176 := by decide +kernel
set_option maxRecDepth 22000 in
set_option maxHeartbeats 50000000 in
theorem valid67 : row67.all (validRowT A216468Primes.table 1097729) = true := by decide +kernel
theorem seg67 (m : ℕ) (hlo : 1097729 ≤ m) (hhi : m < 1103905) : Done m := by
  have hj : m-1097729 < 6176 := by omega
  have h := block_soundT A216468Primes.table A216468Primes.allPrimes 1097729 6176 rules row67 cover67 valid67 (m-1097729) hj
  have he : 1097729+(m-1097729)=m := by omega
  rwa [he] at h

theorem allDone (m : ℕ) (hlo : 1 ≤ m) (hhi : m ≤ 1103904) : Done m := by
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
  by_cases h64 : m < 1064961
  · exact seg64 m (by omega) h64
  by_cases h65 : m < 1081345
  · exact seg65 m (by omega) h65
  by_cases h66 : m < 1097729
  · exact seg66 m (by omega) h66
  exact seg67 m (by omega) (by omega)
end A216468Blocks

end A216468Finite

theorem OMA.solution : OMA.R_oeis_a216468_R2_H1_R1.H2 := by
  intro m hm hprime hex
  have hb := Finset.mem_Icc.mp hm
  exact A216468Finite.A216468Certificate.done_imp m
    (A216468Finite.A216468Blocks.allDone m hb.1 hb.2) hprime hex
