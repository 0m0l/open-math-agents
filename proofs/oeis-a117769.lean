import OMAStatements.S_oeis_a117769

-- Source: proofs/oeis-a117770.lean
/-!
The product, when positive, can only be one of seven smooth Fibonacci numbers.
The last five digits, together with a Lucas period of 150000 modulo 10^5 * Q,
leave 375 distinct pairs of a digit product and a residue modulo Q, where
Q = 458723083203 divides 10^30 - 1. Each remaining digit different from one
adds a single shifted contribution to the residue (decimal period 30).
Bit masks modulo four divisors of Q prune impossible partial sums.
Both the cycle scan and the digit-word search are checked by kernel reduction.

The smoothness argument, decimal bridge, cycle scan, bit rotations, and
sorted factor search are adapted from proofs/oeis-a117770.lean (OEIS A117770),
which in turn notes adaptation from OEIS A117769 PR #193426.
For Lucas numbers, the single modulus Q (decimal period 30) suffices with
no second modulus required.
-/

namespace SmoothFib

def allowed (p : ℕ) : Prop := p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7

instance (p : ℕ) : Decidable (allowed p) := by unfold allowed; infer_instance

def smooth (a : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ a → allowed p

private theorem divides_fib120 {p : ℕ} (h : allowed p) : p ∣ Nat.fib 120 := by
  rcases h with rfl | rfl | rfl | rfl
  · exact (by decide : 2 ∣ Nat.fib 3).trans (Nat.fib_dvd 3 120 (by decide))
  · exact (by decide : 3 ∣ Nat.fib 4).trans (Nat.fib_dvd 4 120 (by decide))
  · exact (by decide : 5 ∣ Nat.fib 5).trans (Nat.fib_dvd 5 120 (by decide))
  · exact (by decide : 7 ∣ Nat.fib 8).trans (Nat.fib_dvd 8 120 (by decide))

private theorem index_prime {n p : ℕ} (s : smooth (Nat.fib n)) (pp : p.Prime)
    (pn : p ∣ n) : p ∣ 120 := by
  by_contra no
  have cop : p.Coprime 120 := pp.coprime_iff_not_dvd.mpr no
  have hthree : 3 ≤ p := by
    have := pp.two_le
    by_contra! h
    have eq : p = 2 := by omega
    subst p
    exact no (by decide)
  have lower := Nat.fib_mono hthree
  change 2 ≤ Nat.fib p at lower
  obtain ⟨q, qp, qf⟩ := Nat.exists_prime_and_dvd (show Nat.fib p ≠ 1 by omega)
  have small := s q qp (qf.trans (Nat.fib_dvd p n pn))
  have bad := Nat.dvd_gcd qf (divides_fib120 small)
  rw [← Nat.fib_gcd, cop.gcd_eq_one, Nat.fib_one] at bad
  exact qp.not_dvd_one bad

private theorem prime120 {p : ℕ} (hp : p.Prime) (h : p ∣ 120) :
    p = 2 ∨ p = 3 ∨ p = 5 := by
  change p ∣ (2^3*3)*5 at h
  rcases hp.dvd_mul.mp h with h23 | h5
  · rcases hp.dvd_mul.mp h23 with h2 | h3
    · left
      exact (Nat.dvd_prime_two_le (by decide : Nat.Prime 2) hp.two_le).mp (hp.dvd_of_dvd_pow h2)
    · exact .inr (.inl ((Nat.dvd_prime_two_le (by decide : Nat.Prime 3) hp.two_le).mp h3))
  · exact .inr (.inr ((Nat.dvd_prime_two_le (by decide : Nat.Prime 5) hp.two_le).mp h5))

private theorem excludes {n d q : ℕ} (s : smooth (Nat.fib n)) (pq : q.Prime)
    (qbad : ¬ allowed q) (qf : q ∣ Nat.fib d) : ¬ d ∣ n := by
  intro dn
  exact qbad (s q pq (qf.trans (Nat.fib_dvd d n dn)))

set_option maxRecDepth 10000 in
theorem index_dvd_120 {n : ℕ} (s : smooth (Nat.fib n)) : n ∣ 120 := by
  have d16 := excludes s (by decide : Nat.Prime 47)
    (by decide : ¬ allowed 47) (by decide : 47 ∣ Nat.fib 16)
  have d9 := excludes s (by decide : Nat.Prime 17)
    (by decide : ¬ allowed 17) (by decide : 17 ∣ Nat.fib 9)
  have d25 := excludes s (by decide +kernel : Nat.Prime 3001)
    (by decide : ¬ allowed 3001) (by decide : 3001 ∣ Nat.fib 25)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd 120 n).mpr
  intro p k pp hpk
  cases k with
  | zero => simp
  | succ k =>
    have pn : p ∣ n := (dvd_mul_right p (p^k)).trans (by simpa [pow_succ, mul_comm] using hpk)
    rcases prime120 pp (index_prime s pp pn) with rfl | rfl | rfl
    · by_cases h : k+1 ≤ 3
      · exact (pow_dvd_pow 2 h).trans (by decide)
      · exact False.elim (d16 ((pow_dvd_pow 2 (by omega : 4 ≤ k+1)).trans hpk))
    · by_cases h : k+1 ≤ 1
      · exact (pow_dvd_pow 3 h).trans (by decide)
      · exact False.elim (d9 ((pow_dvd_pow 3 (by omega : 2 ≤ k+1)).trans hpk))
    · by_cases h : k+1 ≤ 1
      · exact (pow_dvd_pow 5 h).trans (by decide)
      · exact False.elim (d25 ((pow_dvd_pow 5 (by omega : 2 ≤ k+1)).trans hpk))

private theorem remaining : ∀ i : Fin 121, i.val ≠ 0 → i.val ∣ 120 →
    ¬ 10 ∣ i.val → ¬ 15 ∣ i.val → ¬ 24 ∣ i.val →
    i.val ∈ ([1,2,3,4,5,6,8,12] : List ℕ) := by decide +kernel

theorem positive_smooth_fib {n : ℕ} (pos : 0 < Nat.fib n) (s : smooth (Nat.fib n)) :
    Nat.fib n ∈ ([1,2,3,5,8,21,144] : List ℕ) := by
  have h := index_dvd_120 s
  have nle := Nat.le_of_dvd (by decide : 0 < 120) h
  have d10 := excludes s (by decide : Nat.Prime 11)
    (by decide : ¬ allowed 11) (by decide : 11 ∣ Nat.fib 10)
  have d15 := excludes s (by decide : Nat.Prime 61)
    (by decide : ¬ allowed 61) (by decide : 61 ∣ Nat.fib 15)
  have d24 := excludes s (by decide : Nat.Prime 23)
    (by decide : ¬ allowed 23) (by decide : 23 ∣ Nat.fib 24)
  have nz : n ≠ 0 := by rintro rfl; simp at pos
  have indices := remaining ⟨n, by omega⟩ nz h d10 d15 d24
  change n ∈ ([1,2,3,4,5,6,8,12] : List ℕ) at indices
  simp only [List.mem_cons, List.not_mem_nil, or_false] at indices
  rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end SmoothFib

namespace LucasDigitBridge

/-- Non-one digits and their original decimal positions, least significant first. -/
def exceptions (j : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: xs =>
    if a = 1 then exceptions (j+1) xs else (a,j) :: exceptions (j+1) xs

theorem exceptions_digits (ds : List ℕ) (j : ℕ) :
    ((exceptions j ds).map Prod.fst) = ds.filter (· != 1) := by
  induction ds generalizing j with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a = 1 <;> simp [exceptions, h, ih]

theorem exceptions_prod (ds : List ℕ) (j : ℕ) :
    ((exceptions j ds).map Prod.fst).prod = ds.prod := by
  induction ds generalizing j with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a = 1 <;> simp [exceptions, h, ih]

def contribution (p : ℕ × ℕ) : ℕ := (p.1-1)*10^p.2

theorem positional_balance (ds : List ℕ) (j : ℕ) (hz : 0 ∉ ds) :
    9*10^j * Nat.ofDigits 10 ds + 10^j =
      10^(j+ds.length) + 9*((exceptions j ds).map contribution).sum := by
  induction ds generalizing j with
  | nil => simp [exceptions, Nat.ofDigits]
  | cons a ds ih =>
    have ha : a ≠ 0 := by intro h; apply hz; simp [h]
    have hrest : 0 ∉ ds := by intro h; exact hz (List.mem_cons_of_mem _ h)
    have helper := ih (j+1) hrest
    rw [pow_succ 10 j] at helper
    simp only [Nat.ofDigits_cons, List.length_cons]
    rw [show j + (ds.length+1) = (j+1) + ds.length by omega]
    by_cases h : a = 1
    · subst a
      simp only [exceptions, if_true]
      nlinarith only [helper]
    · simp only [exceptions, if_neg h, List.map_cons, List.sum_cons, contribution]
      obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero ha
      rw [hu]
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
      nlinarith only [helper]

theorem folded_power (M K : ℕ) (h : (10 : ZMod M)^K = 1) (j : ℕ) :
    (10 : ZMod M)^j = 10^(j%K) := calc
  _ = (10:ZMod M)^(j%K + K*(j/K)) := by rw [Nat.mod_add_div]
  _ = _ := by rw [pow_add, pow_mul, h, one_pow, mul_one]

theorem modulus_period {M K : ℕ} (hm : M ∣ 10^K-1) : (10:ZMod M)^K = 1 := by
  have h := (ZMod.natCast_eq_zero_iff (10^K-1) M).2 hm
  have hp : 1 ≤ (10:ℕ)^K := Nat.pos_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
  rw [Nat.cast_sub hp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  exact sub_eq_zero.mp h

def foldedContribution (M K : ℕ) (p : ℕ × ℕ) : ZMod M :=
  ((p.1-1:ℕ):ZMod M)*10^(p.2%K)

theorem folded_sum (M K : ℕ) (hm : (10:ZMod M)^K = 1) (ps : List (ℕ × ℕ)) :
    (((ps.map contribution).sum:ℕ):ZMod M) = (ps.map (foldedContribution M K)).sum := by
  induction ps with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]
    congr 1
    simp only [contribution,foldedContribution,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [folded_power M K hm a.2]

theorem decimal_sparse {n M K : ℕ} {lo hi : List ℕ}
    (hd : Nat.digits 10 n = lo ++ hi) (hz : 0 ∉ Nat.digits 10 n) (hm : M ∣ 10^K - 1) :
    let exc := exceptions lo.length hi
    (9*(n:ZMod M) + 10^(lo.length % K) =
       9*((Nat.ofDigits 10 lo : ℕ):ZMod M) + 10^((lo.length+hi.length)%K) +
         9*(exc.map (foldedContribution M K)).sum) ∧
      (Nat.digits 10 n).prod = lo.prod * (exc.map Prod.fst).prod ∧
      ∀ p ∈ (exc.map Prod.fst), 2 ≤ p ∧ p ≤ 9 := by
  dsimp only
  have hhi : 0 ∉ hi := by intro h; apply hz; rw [hd]; exact List.mem_append_right _ h
  have hs := positional_balance hi lo.length hhi
  have hn : Nat.ofDigits 10 lo + 10^lo.length*Nat.ofDigits 10 hi = n := by
    rw [← Nat.ofDigits_append, ← hd, Nat.ofDigits_digits]
  have hbal : 9*n+10^lo.length =
      9*Nat.ofDigits 10 lo + 10^(lo.length+hi.length) +
        9*((exceptions lo.length hi).map contribution).sum := by
    rw [← hn]
    nlinarith only [hs]
  have hperiod := modulus_period hm
  constructor
  · have hcast := congrArg (fun r : ℕ => (r:ZMod M)) hbal
    push_cast at hcast
    rw [folded_power M K hperiod lo.length, folded_power M K hperiod (lo.length+hi.length)] at hcast
    rw [← folded_sum M K hperiod]
    push_cast
    exact hcast
  constructor
  · rw [hd, List.prod_append, exceptions_prod]
  · intro p hp
    rw [exceptions_digits] at hp
    obtain ⟨hmem, hnot⟩ := List.mem_filter.mp hp
    have hin : p ∈ Nat.digits 10 n := by rw [hd]; exact List.mem_append_right _ hmem
    have hp0 : p ≠ 0 := by rintro rfl; exact hz hin
    have hp1 : p ≠ 1 := by simpa using hnot
    have hlt := Nat.digits_lt_base (by decide : 1 < 10) hin
    omega

theorem suffix_digits (n d : ℕ) (hz : 0 ∉ Nat.digits 10 n) :
    Nat.digits 10 (n % 10^d) = (Nat.digits 10 n).take d := by
  rw [Nat.self_mod_pow_eq_ofDigits_take d n (by decide : 2 ≤ 10)]
  apply Nat.digits_ofDigits 10 (by decide)
  · intro v hv
    exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_of_mem_take hv)
  · intro hn he
    have ha := List.getLast_mem hn
    rw [he] at ha
    exact hz (List.mem_of_mem_take ha)

theorem split_at_suffix (n d : ℕ) (hz : 0 ∉ Nat.digits 10 n) :
    Nat.digits 10 n = Nat.digits 10 (n % 10^d) ++ (Nat.digits 10 n).drop d := by
  rw [suffix_digits n d hz, List.take_append_drop]

end LucasDigitBridge

namespace LucasAssembly

theorem suffix_length {n : ℕ} (large : 10000 ≤ n) (hz : 0 ∉ Nat.digits 10 n) :
    (Nat.digits 10 (n % 100000)).length = 5 := by
  have enough : 4 < (Nat.digits 10 n).length :=
    (Nat.lt_digits_length_iff (b := 10) (k := 4) (by decide) n).mpr large
  rw [show 100000 = 10^5 by decide, LucasDigitBridge.suffix_digits n 5 hz, List.length_take]
  omega

theorem suffix_prod {z : ℕ} (hl : (Nat.digits 10 z).length = 5) :
    (Nat.digits 10 z).prod = (z%10)*(z/10%10)*(z/100%10)*(z/1000%10)*(z/10000%10) := by
  have low : 10000 ≤ z := (Nat.lt_digits_length_iff (b := 10) (k := 4) (by decide) z).mp (by omega)
  have high : z < 100000 := (Nat.digits_length_le_iff (b := 10) (k := 5) (by decide) z).mp (by omega)
  rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : z ≠ 0),
    Nat.digits_eq_cons_digits_div (by decide) (by omega : z/10 ≠ 0)]
  simp only [Nat.div_div_eq_div_mul]
  rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : z/100 ≠ 0)]
  simp only [Nat.div_div_eq_div_mul]
  rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : z/1000 ≠ 0)]
  simp only [Nat.div_div_eq_div_mul]
  rw [Nat.digits_of_lt 10 (z/10000) (by omega) (by omega), Nat.mod_eq_of_lt (by omega : z/10000 < 10)]
  simp [mul_assoc]

theorem target_cast {q x z : ℕ} (zx : z ≤ x) :
    (((9*x+100000-9*z)%q : ℕ) : ZMod q) = 9*(x:ZMod q) + 100000 - 9*(z:ZMod q) := by
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega)]
  push_cast
  rfl

end LucasAssembly

namespace LucasSearch

def rot (m s b : ℕ) : ℕ := ((b <<< s) &&& ((1 <<< m)-1)) ||| (b >>> (m-s))

theorem rot_hit {m s b i : ℕ} (_hm : 0 < m) (hs : s < m) (hi : i < m)
    (hb : b.testBit i = true) : (rot m s b).testBit ((s+i)%m) = true := by
  unfold rot
  rw [Nat.testBit_or, Bool.or_eq_true]
  by_cases h : s+i < m
  · left
    rw [Nat.mod_eq_of_lt h, Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
      Nat.testBit_shiftLeft]
    simp [h, hb]
  · right
    have lo : m ≤ s+i := by omega
    have rem_lt : s+i-m < m := by omega
    rw [Nat.mod_eq_sub_mod lo, Nat.mod_eq_of_lt rem_lt, Nat.testBit_shiftRight,
      show m-s+(s+i-m)=i by omega]
    exact hb

def bits (f : ℕ → ℕ) : ℕ := (List.range 30).foldl (fun z i => z ||| f i) 0
def seed (m : ℕ) := bits fun i => 1 <<< (10^i%m)
def sweep (m d b : ℕ) := bits fun i => rot m ((9*(d-1)*10^i)%m) b
def mask (m : ℕ) : List ℕ → ℕ
  | [] => seed m
  | d :: ds => sweep m d (mask m ds)

def Q : ℕ := 458723083203

def possible (ds : List ℕ) (r : ℕ) : Bool :=
  (mask 306311 ds).testBit (r%306311) &&
  (mask 520801 ds).testBit (r%520801) &&
  (mask 468937 ds).testBit (r%468937) &&
  (mask 575267 ds).testBit (r%575267)

def check : List ℕ → ℕ → ℕ → Bool
  | [], _, r => (List.range 30).all fun j => 10^j%Q != r
  | d :: ds, lo, r =>
    !possible (d :: ds) r || (List.range 30).all fun j =>
      decide (j < lo) || check ds (if ds.head? == some d then j else 0)
        ((r+Q-(9*(d-1)*10^j)%Q)%Q)

def words : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, g, _ => if g == 1 then [[]] else []
  | n+1, g, lo => if g == 1 then [[]] else
    (List.range 10).flatMap fun d => if lo ≤ d ∧ g % d = 0 then
      (words n (g/d) d).map (d :: ·) else []

def good (g t : ℕ) := (words 7 g 2).all (fun ds => check ds 0 (t%Q))

end LucasSearch

namespace LucasFinite

def suffixProd (z : ℕ) : ℕ :=
  (z%10)*(z/10%10)*(z/100%10)*(z/1000%10)*(z/10000%10)

def targets : ℕ → List ℕ
  | 1 => [13600, 56800, 2252800, 2260000, 2396800, 114659200, 114673600, 485516800, 486042400, 1272332800, 1272800800, 8723807200, 8723814400, 8723879200, 8723900800, 36955043200, 36955050400, 56794786075, 56794850875, 56795009275, 56795218075, 71066995426, 71067463426, 77364607780, 77364614980, 96749272000, 96749336800, 96749524000, 100695206395, 101187255214, 108985685050, 108985692250, 108985829050, 114344147341, 140238257887, 140238725887, 155523493594, 157621119256, 157621184056, 157621371256, 200897810371, 200898335971, 202243422610, 202243681810, 256479370993, 271881065854, 271881137854, 271881382654, 294537451546, 294538099546, 294538149946, 295827233599, 295827298399, 295827485599, 303199487209, 303199494409, 303199559209, 303199580809, 323395945606, 343719770689, 343719799489, 343719864289, 343719914689, 358393894516, 358394391316, 358394578516, 358394607316, 358394650516, 358519470427, 359931411991, 359932059991, 359932110391, 398927831203, 398927896003, 398928054403, 398928263203, 409837751200, 409837780000, 409837844800, 409837895200, 410032385479, 410032414279, 410032479079, 410032529479, 440978069701, 441890594560, 441891242560, 441891292960, 449999173603, 455390576803, 458712635203, 458712707203, 458722189603, 458722261603, 458722304803, 458722362403, 458722506403, 458722614403, 458722672003, 458722700803, 458722744003, 458722765603, 458722780003, 458722801603, 458722808803, 458722816003, 458722902403, 458722981603, 458722988803, 458722996003, 458723003203, 458723010403, 458723017603, 458723039203, 458723060803, 458723068003, 458723082403]
  | 2 => [114587200, 485876800, 486157600, 1272080800, 1272728800, 1272793600, 46725765148, 46725772348, 56795146075, 56795210875, 56795398075, 71066743426, 71067391426, 71067456226, 96749423200, 96749452000, 96749516800, 96749567200, 114344327341, 140238005887, 140238653887, 140238718687, 157621270456, 157621299256, 157621364056, 157621414456, 200898170371, 200898451171, 202243602610, 202866999247, 206060046958, 271880921854, 271881173854, 271881245854, 295827384799, 295827413599, 295827478399, 295827528799, 323396377606, 323396392006, 343719763489, 358393930516, 358394182516, 358394571316, 358394643316, 358519902427, 358519916827, 368955547687, 368955554887, 380867255704, 398928191203, 398928256003, 398928443203, 409837744000, 410032378279, 435883595203, 440978249701, 455390756803, 458722045603, 458722297603, 458722340803, 458722362403, 458722369603, 458722592803, 458722664803, 458722895203, 458722909603, 458722924003, 458722960003, 458722981603, 458722988803, 458723010403, 458723039203, 458723053603, 458723075203]
  | 3 => [2432800, 2440000, 485689600, 1272692800, 56795369275, 71067355426, 101187435214, 108985865050, 108985872250, 140238617887, 200897983171, 253293148000, 271880734654, 271881101854, 271881317854, 294537991546, 323396305606, 343719511489, 343719950689, 358394045716, 358394362516, 358394434516, 358519830427, 359931951991, 398928414403, 409837492000, 409837931200, 410032126279, 410032565479, 441891134560, 458721858403, 458722225603, 458722412803, 458722441603, 458722456003, 458722772803, 458722844803, 458722852003, 458722902403, 458722974403, 458723082403]
  | 4 => [27092800, 485437600, 485941600, 486056800, 486150400, 56795297275, 56795326075, 56795390875, 56795441275, 96749416000, 157621263256, 200897731171, 200898235171, 200898350371, 200898443971, 253293328000, 271880914654, 271881382654, 295827377599, 357535646389, 358394225716, 396401582458, 398928342403, 398928371203, 398928436003, 398928486403, 458722038403, 458722506403, 458722636003, 458722888003, 458723039203, 458723082403]
  | 6 => [6400, 114767200, 1272620800, 71067283426, 96749164000, 96749603200, 140238545887, 157621011256, 157621450456, 253293508000, 271881094654, 271881281854, 271881353854, 295827125599, 295827564799, 343719943489, 358394218516, 358394405716, 358394470516, 358394542516, 409837924000, 410032558279, 458722218403, 458722405603, 458722477603, 458722628803, 458722636003, 458722816003, 458722844803, 458722880803, 458722902403, 458722952803, 458723075203]
  | 8 => [485984800, 56795290075, 200898278371, 271880662654, 271881310654, 271881375454, 319773588544, 358394657716, 398928335203, 458721786403, 458722434403, 458722499203, 458723068003]
  | 9 => [486049600, 56794858075, 96749344000, 157621191256, 200898343171, 294538171546, 295827305599, 343719871489, 358394398516, 358394614516, 359932131991, 398927903203, 409837852000, 410032486279, 441891314560, 458722772803, 458722808803, 458722816003, 458723024803, 458723082403]
  | 12 => [485977600, 486121600, 56795038075, 56795477275, 96749596000, 157621443256, 200898271171, 200898415171, 253293688000, 271881274654, 295827557599, 358394585716, 398928083203, 398928522403, 458722398403, 458722996003, 458723068003]
  | 18 => [1272800800, 56795218075, 71067463426, 96749524000, 140238725887, 157621371256, 295827485599, 358394578516, 358394650516, 398928263203, 458722988803, 458722996003, 458723060803, 458723082403]
  | 24 => [486164800, 56795470075, 200898458371, 271881202654, 319773768544, 398928515203, 458722326403]
  | 36 => [486157600, 56795398075, 200898451171, 398928443203]
  | 72 => [271881382654, 458722506403]
  | _ => []

def goals : List ℕ := [1,2,3,5,8,21,144]

def modulus : ℕ := 458723083203 * 100000

def step (s : ℕ × ℕ) : ℕ × ℕ := (s.2, (s.1+s.2)%modulus)

def rowOK (x : ℕ) : Bool :=
  let z := x % 100000
  let v := suffixProd z
  if v=0 ∨ 144 < v then true else
    let target := (9*x+100000-9*z)%458723083203
    goals.all fun g => g%v != 0 || (targets (g/v)).contains target

def run : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, s => s
  | n+1, s => run n (step s)

def scan : ℕ → ℕ × ℕ → ℕ × ℕ → Bool
  | 0, s, stop => s == stop
  | n+1, s, stop => rowOK s.1 && scan n (step s) stop

def Covers (n : ℕ) (s t : ℕ × ℕ) : Prop :=
  run n s = t ∧ ∀ i < n, rowOK (run i s).1 = true

theorem scan_sound (n : ℕ) (s t : ℕ × ℕ) (h : scan n s t = true) : Covers n s t := by
  induction n generalizing s with
  | zero =>
    have hst : s = t := by simpa [scan] using h
    exact ⟨hst, by omega⟩
  | succ n ih =>
    obtain ⟨hfirst,htail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hend, hrows⟩ := ih (step s) htail
    refine ⟨hend, ?_⟩
    intro i hil
    cases i with
    | zero => exact hfirst
    | succ i => exact hrows i (by omega)

theorem run_add (a b : ℕ) (s : ℕ × ℕ) :
    run (a+b) s = run b (run a s) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih => simpa only [Nat.succ_add,run] using ih (step s)

theorem combine (a b : ℕ) (s t u : ℕ × ℕ) (h1 : Covers a s t) (h2 : Covers b t u) :
    Covers (a+b) s u := by
  obtain ⟨ht,hr⟩ := h1
  obtain ⟨hu,hs⟩ := h2
  refine ⟨by rw [run_add,ht,hu], ?_⟩
  intro i hi
  by_cases h : i < a
  · exact hr i h
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (by omega : a ≤ i)
    rw [hj,run_add,ht]
    exact hs j (by omega)

theorem rowOK_mem {x g : ℕ} (hg : g ∈ goals) (hpos : 0 < suffixProd (x%100000))
    (hd : suffixProd (x%100000) ∣ g) (hrow : rowOK x = true) :
    (9*x+100000-9*(x%100000))%458723083203 ∈ targets (g/suffixProd (x%100000)) := by
  have hgr : g ≤ 144 ∧ 0 < g := by
    simp [goals] at hg
    omega
  have hle := Nat.le_of_dvd hgr.2 hd
  simp only [rowOK,if_neg (by omega : ¬(suffixProd (x%100000) = 0 ∨
    144 < suffixProd (x%100000)))] at hrow
  have hh := List.all_eq_true.mp hrow g hg
  simpa [Nat.mod_eq_zero_of_dvd hd] using hh

end LucasFinite

namespace LucasFinite
private def a0 : ℕ × ℕ := (2,1)
private def a1 : ℕ × ℕ := (44037415987503127,366978466586876)
private def a2 : ℕ × ℕ := (38532739217878127,44771373290861251)
private def a3 : ℕ × ℕ := (29361738777800002,41474167469845001)
private def a4 : ℕ × ℕ := (23003119072828127,29308770619156876)
private def a5 : ℕ × ℕ := (39564390072453127,476488804206251)
private def a6 : ℕ × ℕ := (13721375626200002,20622380309190001)
private def a7 : ℕ × ℕ := (39564390072453127,20738977940126876)
private def a8 : ℕ × ℕ := (23003119072828127,21217733445851251)
private def a9 : ℕ × ℕ := (29361738777800002,15410956300135001)
private def a10 : ℕ × ℕ := (38532739217878127,21284750919196876)
private def a11 : ℕ × ℕ := (44037415987503127,25321514192796251)
private def a12 : ℕ × ℕ := (2,27523384992180001)
private def a13 : ℕ × ℕ := (44037415987503127,27890363458766876)
private def a14 : ℕ × ℕ := (38532739217878127,26422449962741251)
private def a15 : ℕ × ℕ := (29361738777800002,23125244141725001)
private def a16 : ℕ × ℕ := (23003119072828127,10959847291036876)
private def a17 : ℕ × ℕ := (39564390072453127,27999873796386251)
private def a18 : ℕ × ℕ := (13721375626200002,2273456981070001)
private def a19 : ℕ × ℕ := (39564390072453127,2390054612006876)
private def a20 : ℕ × ℕ := (23003119072828127,2868810117731251)
private def a21 : ℕ × ℕ := (29361738777800002,42934341292315001)
private def a22 : ℕ × ℕ := (38532739217878127,2935827591076876)
private def a23 : ℕ × ℕ := (44037415987503127,6972590864676251)
private def a24 : ℕ × ℕ := (2,9174461664060001)
private def a25 : ℕ × ℕ := (44037415987503127,9541440130646876)
private def a26 : ℕ × ℕ := (38532739217878127,8073526634621251)
private def a27 : ℕ × ℕ := (29361738777800002,4776320813605001)
private def a28 : ℕ × ℕ := (23003119072828127,38483232283216876)
private def a29 : ℕ × ℕ := (39564390072453127,9650950468266251)
private def a30 : ℕ × ℕ := (13721375626200002,29796841973250001)
private def a31 : ℕ × ℕ := (39564390072453127,29913439604186876)
private def a32 : ℕ × ℕ := (23003119072828127,30392195109911251)
private def a33 : ℕ × ℕ := (29361738777800002,24585417964195001)
private def a34 : ℕ × ℕ := (38532739217878127,30459212583256876)
private def a35 : ℕ × ℕ := (44037415987503127,34495975856856251)
private def a36 : ℕ × ℕ := (2,36697846656240001)
private def a37 : ℕ × ℕ := (44037415987503127,37064825122826876)
private def a38 : ℕ × ℕ := (38532739217878127,35596911626801251)
private def a39 : ℕ × ℕ := (29361738777800002,32299705805785001)
private def a40 : ℕ × ℕ := (23003119072828127,20134308955096876)
private def a41 : ℕ × ℕ := (39564390072453127,37174335460446251)
private def a42 : ℕ × ℕ := (13721375626200002,11447918645130001)
private def a43 : ℕ × ℕ := (39564390072453127,11564516276066876)
private def a44 : ℕ × ℕ := (23003119072828127,12043271781791251)
private def a45 : ℕ × ℕ := (29361738777800002,6236494636075001)
private def a46 : ℕ × ℕ := (38532739217878127,12110289255136876)
private def a47 : ℕ × ℕ := (44037415987503127,16147052528736251)
private def a48 : ℕ × ℕ := (2,18348923328120001)
private def a49 : ℕ × ℕ := (44037415987503127,18715901794706876)
private def a50 : ℕ × ℕ := (38532739217878127,17247988298681251)
private def a51 : ℕ × ℕ := (29361738777800002,13950782477665001)
private def a52 : ℕ × ℕ := (23003119072828127,1785385626976876)
private def a53 : ℕ × ℕ := (39564390072453127,18825412132326251)
private def a54 : ℕ × ℕ := (13721375626200002,38971303637310001)
private def a55 : ℕ × ℕ := (39564390072453127,39087901268246876)
private def a56 : ℕ × ℕ := (23003119072828127,39566656773971251)
private def a57 : ℕ × ℕ := (29361738777800002,33759879628255001)
private def a58 : ℕ × ℕ := (38532739217878127,39633674247316876)
private def a59 : ℕ × ℕ := (44037415987503127,43670437520916251)
private def a60 : ℕ × ℕ := (2,1)
private def a61 : ℕ × ℕ := (44037415987503127,366978466586876)
private def a62 : ℕ × ℕ := (38532739217878127,44771373290861251)
private def a63 : ℕ × ℕ := (29361738777800002,41474167469845001)
private def a64 : ℕ × ℕ := (23003119072828127,29308770619156876)
private def a65 : ℕ × ℕ := (39564390072453127,476488804206251)
private def a66 : ℕ × ℕ := (13721375626200002,20622380309190001)
private def a67 : ℕ × ℕ := (39564390072453127,20738977940126876)
private def a68 : ℕ × ℕ := (23003119072828127,21217733445851251)
private def a69 : ℕ × ℕ := (29361738777800002,15410956300135001)
private def a70 : ℕ × ℕ := (38532739217878127,21284750919196876)
private def a71 : ℕ × ℕ := (44037415987503127,25321514192796251)
private def a72 : ℕ × ℕ := (2,27523384992180001)
private def a73 : ℕ × ℕ := (44037415987503127,27890363458766876)
private def a74 : ℕ × ℕ := (38532739217878127,26422449962741251)
private def a75 : ℕ × ℕ := (29361738777800002,23125244141725001)
private def a76 : ℕ × ℕ := (23003119072828127,10959847291036876)
private def a77 : ℕ × ℕ := (39564390072453127,27999873796386251)
private def a78 : ℕ × ℕ := (13721375626200002,2273456981070001)
private def a79 : ℕ × ℕ := (39564390072453127,2390054612006876)
private def a80 : ℕ × ℕ := (23003119072828127,2868810117731251)
private def a81 : ℕ × ℕ := (29361738777800002,42934341292315001)
private def a82 : ℕ × ℕ := (38532739217878127,2935827591076876)
private def a83 : ℕ × ℕ := (44037415987503127,6972590864676251)
private def a84 : ℕ × ℕ := (2,9174461664060001)
private def a85 : ℕ × ℕ := (44037415987503127,9541440130646876)
private def a86 : ℕ × ℕ := (38532739217878127,8073526634621251)
private def a87 : ℕ × ℕ := (29361738777800002,4776320813605001)
private def a88 : ℕ × ℕ := (23003119072828127,38483232283216876)
private def a89 : ℕ × ℕ := (39564390072453127,9650950468266251)
private def a90 : ℕ × ℕ := (13721375626200002,29796841973250001)
private def a91 : ℕ × ℕ := (39564390072453127,29913439604186876)
private def a92 : ℕ × ℕ := (23003119072828127,30392195109911251)
private def a93 : ℕ × ℕ := (29361738777800002,24585417964195001)
private def a94 : ℕ × ℕ := (38532739217878127,30459212583256876)
private def a95 : ℕ × ℕ := (44037415987503127,34495975856856251)
private def a96 : ℕ × ℕ := (2,36697846656240001)
private def a97 : ℕ × ℕ := (44037415987503127,37064825122826876)
private def a98 : ℕ × ℕ := (38532739217878127,35596911626801251)
private def a99 : ℕ × ℕ := (29361738777800002,32299705805785001)
private def a100 : ℕ × ℕ := (23003119072828127,20134308955096876)
private def a101 : ℕ × ℕ := (39564390072453127,37174335460446251)
private def a102 : ℕ × ℕ := (13721375626200002,11447918645130001)
private def a103 : ℕ × ℕ := (39564390072453127,11564516276066876)
private def a104 : ℕ × ℕ := (23003119072828127,12043271781791251)
private def a105 : ℕ × ℕ := (29361738777800002,6236494636075001)
private def a106 : ℕ × ℕ := (38532739217878127,12110289255136876)
private def a107 : ℕ × ℕ := (44037415987503127,16147052528736251)
private def a108 : ℕ × ℕ := (2,18348923328120001)
private def a109 : ℕ × ℕ := (44037415987503127,18715901794706876)
private def a110 : ℕ × ℕ := (38532739217878127,17247988298681251)
private def a111 : ℕ × ℕ := (29361738777800002,13950782477665001)
private def a112 : ℕ × ℕ := (23003119072828127,1785385626976876)
private def a113 : ℕ × ℕ := (39564390072453127,18825412132326251)
private def a114 : ℕ × ℕ := (13721375626200002,38971303637310001)
private def a115 : ℕ × ℕ := (39564390072453127,39087901268246876)
private def a116 : ℕ × ℕ := (23003119072828127,39566656773971251)
private def a117 : ℕ × ℕ := (29361738777800002,33759879628255001)
private def a118 : ℕ × ℕ := (38532739217878127,39633674247316876)
private def a119 : ℕ × ℕ := (44037415987503127,43670437520916251)
private def a120 : ℕ × ℕ := (2,1)
private def a121 : ℕ × ℕ := (44037415987503127,366978466586876)
private def a122 : ℕ × ℕ := (38532739217878127,44771373290861251)
private def a123 : ℕ × ℕ := (29361738777800002,41474167469845001)
private def a124 : ℕ × ℕ := (23003119072828127,29308770619156876)
private def a125 : ℕ × ℕ := (39564390072453127,476488804206251)
private def a126 : ℕ × ℕ := (13721375626200002,20622380309190001)
private def a127 : ℕ × ℕ := (39564390072453127,20738977940126876)
private def a128 : ℕ × ℕ := (23003119072828127,21217733445851251)
private def a129 : ℕ × ℕ := (29361738777800002,15410956300135001)
private def a130 : ℕ × ℕ := (38532739217878127,21284750919196876)
private def a131 : ℕ × ℕ := (44037415987503127,25321514192796251)
private def a132 : ℕ × ℕ := (2,27523384992180001)
private def a133 : ℕ × ℕ := (44037415987503127,27890363458766876)
private def a134 : ℕ × ℕ := (38532739217878127,26422449962741251)
private def a135 : ℕ × ℕ := (29361738777800002,23125244141725001)
private def a136 : ℕ × ℕ := (23003119072828127,10959847291036876)
private def a137 : ℕ × ℕ := (39564390072453127,27999873796386251)
private def a138 : ℕ × ℕ := (13721375626200002,2273456981070001)
private def a139 : ℕ × ℕ := (39564390072453127,2390054612006876)
private def a140 : ℕ × ℕ := (23003119072828127,2868810117731251)
private def a141 : ℕ × ℕ := (29361738777800002,42934341292315001)
private def a142 : ℕ × ℕ := (38532739217878127,2935827591076876)
private def a143 : ℕ × ℕ := (44037415987503127,6972590864676251)
private def a144 : ℕ × ℕ := (2,9174461664060001)
private def a145 : ℕ × ℕ := (44037415987503127,9541440130646876)
private def a146 : ℕ × ℕ := (38532739217878127,8073526634621251)
private def a147 : ℕ × ℕ := (29361738777800002,4776320813605001)
private def a148 : ℕ × ℕ := (23003119072828127,38483232283216876)
private def a149 : ℕ × ℕ := (39564390072453127,9650950468266251)
private def a150 : ℕ × ℕ := (13721375626200002,29796841973250001)
private def a151 : ℕ × ℕ := (39564390072453127,29913439604186876)
private def a152 : ℕ × ℕ := (23003119072828127,30392195109911251)
private def a153 : ℕ × ℕ := (29361738777800002,24585417964195001)
private def a154 : ℕ × ℕ := (38532739217878127,30459212583256876)
private def a155 : ℕ × ℕ := (44037415987503127,34495975856856251)
private def a156 : ℕ × ℕ := (2,36697846656240001)
private def a157 : ℕ × ℕ := (44037415987503127,37064825122826876)
private def a158 : ℕ × ℕ := (38532739217878127,35596911626801251)
private def a159 : ℕ × ℕ := (29361738777800002,32299705805785001)
private def a160 : ℕ × ℕ := (23003119072828127,20134308955096876)
private def a161 : ℕ × ℕ := (39564390072453127,37174335460446251)
private def a162 : ℕ × ℕ := (13721375626200002,11447918645130001)
private def a163 : ℕ × ℕ := (39564390072453127,11564516276066876)
private def a164 : ℕ × ℕ := (23003119072828127,12043271781791251)
private def a165 : ℕ × ℕ := (29361738777800002,6236494636075001)
private def a166 : ℕ × ℕ := (38532739217878127,12110289255136876)
private def a167 : ℕ × ℕ := (44037415987503127,16147052528736251)
private def a168 : ℕ × ℕ := (2,18348923328120001)
private def a169 : ℕ × ℕ := (44037415987503127,18715901794706876)
private def a170 : ℕ × ℕ := (38532739217878127,17247988298681251)
private def a171 : ℕ × ℕ := (29361738777800002,13950782477665001)
private def a172 : ℕ × ℕ := (23003119072828127,1785385626976876)
private def a173 : ℕ × ℕ := (39564390072453127,18825412132326251)
private def a174 : ℕ × ℕ := (13721375626200002,38971303637310001)
private def a175 : ℕ × ℕ := (39564390072453127,39087901268246876)
private def a176 : ℕ × ℕ := (23003119072828127,39566656773971251)
private def a177 : ℕ × ℕ := (29361738777800002,33759879628255001)
private def a178 : ℕ × ℕ := (38532739217878127,39633674247316876)
private def a179 : ℕ × ℕ := (44037415987503127,43670437520916251)
private def a180 : ℕ × ℕ := (2,1)
private def a181 : ℕ × ℕ := (44037415987503127,366978466586876)
private def a182 : ℕ × ℕ := (38532739217878127,44771373290861251)
private def a183 : ℕ × ℕ := (29361738777800002,41474167469845001)
private def a184 : ℕ × ℕ := (23003119072828127,29308770619156876)
private def a185 : ℕ × ℕ := (39564390072453127,476488804206251)
private def a186 : ℕ × ℕ := (13721375626200002,20622380309190001)
private def a187 : ℕ × ℕ := (39564390072453127,20738977940126876)
private def a188 : ℕ × ℕ := (23003119072828127,21217733445851251)
private def a189 : ℕ × ℕ := (29361738777800002,15410956300135001)
private def a190 : ℕ × ℕ := (38532739217878127,21284750919196876)
private def a191 : ℕ × ℕ := (44037415987503127,25321514192796251)
private def a192 : ℕ × ℕ := (2,27523384992180001)
private def a193 : ℕ × ℕ := (44037415987503127,27890363458766876)
private def a194 : ℕ × ℕ := (38532739217878127,26422449962741251)
private def a195 : ℕ × ℕ := (29361738777800002,23125244141725001)
private def a196 : ℕ × ℕ := (23003119072828127,10959847291036876)
private def a197 : ℕ × ℕ := (39564390072453127,27999873796386251)
private def a198 : ℕ × ℕ := (13721375626200002,2273456981070001)
private def a199 : ℕ × ℕ := (39564390072453127,2390054612006876)
private def a200 : ℕ × ℕ := (23003119072828127,2868810117731251)
private def a201 : ℕ × ℕ := (29361738777800002,42934341292315001)
private def a202 : ℕ × ℕ := (38532739217878127,2935827591076876)
private def a203 : ℕ × ℕ := (44037415987503127,6972590864676251)
private def a204 : ℕ × ℕ := (2,9174461664060001)
private def a205 : ℕ × ℕ := (44037415987503127,9541440130646876)
private def a206 : ℕ × ℕ := (38532739217878127,8073526634621251)
private def a207 : ℕ × ℕ := (29361738777800002,4776320813605001)
private def a208 : ℕ × ℕ := (23003119072828127,38483232283216876)
private def a209 : ℕ × ℕ := (39564390072453127,9650950468266251)
private def a210 : ℕ × ℕ := (13721375626200002,29796841973250001)
private def a211 : ℕ × ℕ := (39564390072453127,29913439604186876)
private def a212 : ℕ × ℕ := (23003119072828127,30392195109911251)
private def a213 : ℕ × ℕ := (29361738777800002,24585417964195001)
private def a214 : ℕ × ℕ := (38532739217878127,30459212583256876)
private def a215 : ℕ × ℕ := (44037415987503127,34495975856856251)
private def a216 : ℕ × ℕ := (2,36697846656240001)
private def a217 : ℕ × ℕ := (44037415987503127,37064825122826876)
private def a218 : ℕ × ℕ := (38532739217878127,35596911626801251)
private def a219 : ℕ × ℕ := (29361738777800002,32299705805785001)
private def a220 : ℕ × ℕ := (23003119072828127,20134308955096876)
private def a221 : ℕ × ℕ := (39564390072453127,37174335460446251)
private def a222 : ℕ × ℕ := (13721375626200002,11447918645130001)
private def a223 : ℕ × ℕ := (39564390072453127,11564516276066876)
private def a224 : ℕ × ℕ := (23003119072828127,12043271781791251)
private def a225 : ℕ × ℕ := (29361738777800002,6236494636075001)
private def a226 : ℕ × ℕ := (38532739217878127,12110289255136876)
private def a227 : ℕ × ℕ := (44037415987503127,16147052528736251)
private def a228 : ℕ × ℕ := (2,18348923328120001)
private def a229 : ℕ × ℕ := (44037415987503127,18715901794706876)
private def a230 : ℕ × ℕ := (38532739217878127,17247988298681251)
private def a231 : ℕ × ℕ := (29361738777800002,13950782477665001)
private def a232 : ℕ × ℕ := (23003119072828127,1785385626976876)
private def a233 : ℕ × ℕ := (39564390072453127,18825412132326251)
private def a234 : ℕ × ℕ := (13721375626200002,38971303637310001)
private def a235 : ℕ × ℕ := (39564390072453127,39087901268246876)
private def a236 : ℕ × ℕ := (23003119072828127,39566656773971251)
private def a237 : ℕ × ℕ := (29361738777800002,33759879628255001)
private def a238 : ℕ × ℕ := (38532739217878127,39633674247316876)
private def a239 : ℕ × ℕ := (44037415987503127,43670437520916251)
private def a240 : ℕ × ℕ := (2,1)
private def a241 : ℕ × ℕ := (44037415987503127,366978466586876)
private def a242 : ℕ × ℕ := (38532739217878127,44771373290861251)
private def a243 : ℕ × ℕ := (29361738777800002,41474167469845001)
private def a244 : ℕ × ℕ := (23003119072828127,29308770619156876)
private def a245 : ℕ × ℕ := (39564390072453127,476488804206251)
private def a246 : ℕ × ℕ := (13721375626200002,20622380309190001)
private def a247 : ℕ × ℕ := (39564390072453127,20738977940126876)
private def a248 : ℕ × ℕ := (23003119072828127,21217733445851251)
private def a249 : ℕ × ℕ := (29361738777800002,15410956300135001)
private def a250 : ℕ × ℕ := (38532739217878127,21284750919196876)
private def a251 : ℕ × ℕ := (44037415987503127,25321514192796251)
private def a252 : ℕ × ℕ := (2,27523384992180001)
private def a253 : ℕ × ℕ := (44037415987503127,27890363458766876)
private def a254 : ℕ × ℕ := (38532739217878127,26422449962741251)
private def a255 : ℕ × ℕ := (29361738777800002,23125244141725001)
private def a256 : ℕ × ℕ := (23003119072828127,10959847291036876)
private def a257 : ℕ × ℕ := (39564390072453127,27999873796386251)
private def a258 : ℕ × ℕ := (13721375626200002,2273456981070001)
private def a259 : ℕ × ℕ := (39564390072453127,2390054612006876)
private def a260 : ℕ × ℕ := (23003119072828127,2868810117731251)
private def a261 : ℕ × ℕ := (29361738777800002,42934341292315001)
private def a262 : ℕ × ℕ := (38532739217878127,2935827591076876)
private def a263 : ℕ × ℕ := (44037415987503127,6972590864676251)
private def a264 : ℕ × ℕ := (2,9174461664060001)
private def a265 : ℕ × ℕ := (44037415987503127,9541440130646876)
private def a266 : ℕ × ℕ := (38532739217878127,8073526634621251)
private def a267 : ℕ × ℕ := (29361738777800002,4776320813605001)
private def a268 : ℕ × ℕ := (23003119072828127,38483232283216876)
private def a269 : ℕ × ℕ := (39564390072453127,9650950468266251)
private def a270 : ℕ × ℕ := (13721375626200002,29796841973250001)
private def a271 : ℕ × ℕ := (39564390072453127,29913439604186876)
private def a272 : ℕ × ℕ := (23003119072828127,30392195109911251)
private def a273 : ℕ × ℕ := (29361738777800002,24585417964195001)
private def a274 : ℕ × ℕ := (38532739217878127,30459212583256876)
private def a275 : ℕ × ℕ := (44037415987503127,34495975856856251)
private def a276 : ℕ × ℕ := (2,36697846656240001)
private def a277 : ℕ × ℕ := (44037415987503127,37064825122826876)
private def a278 : ℕ × ℕ := (38532739217878127,35596911626801251)
private def a279 : ℕ × ℕ := (29361738777800002,32299705805785001)
private def a280 : ℕ × ℕ := (23003119072828127,20134308955096876)
private def a281 : ℕ × ℕ := (39564390072453127,37174335460446251)
private def a282 : ℕ × ℕ := (13721375626200002,11447918645130001)
private def a283 : ℕ × ℕ := (39564390072453127,11564516276066876)
private def a284 : ℕ × ℕ := (23003119072828127,12043271781791251)
private def a285 : ℕ × ℕ := (29361738777800002,6236494636075001)
private def a286 : ℕ × ℕ := (38532739217878127,12110289255136876)
private def a287 : ℕ × ℕ := (44037415987503127,16147052528736251)
private def a288 : ℕ × ℕ := (2,18348923328120001)
private def a289 : ℕ × ℕ := (44037415987503127,18715901794706876)
private def a290 : ℕ × ℕ := (38532739217878127,17247988298681251)
private def a291 : ℕ × ℕ := (29361738777800002,13950782477665001)
private def a292 : ℕ × ℕ := (23003119072828127,1785385626976876)
private def a293 : ℕ × ℕ := (39564390072453127,18825412132326251)
private def a294 : ℕ × ℕ := (13721375626200002,38971303637310001)
private def a295 : ℕ × ℕ := (39564390072453127,39087901268246876)
private def a296 : ℕ × ℕ := (23003119072828127,39566656773971251)
private def a297 : ℕ × ℕ := (29361738777800002,33759879628255001)
private def a298 : ℕ × ℕ := (38532739217878127,39633674247316876)
private def a299 : ℕ × ℕ := (44037415987503127,43670437520916251)
private def a300 : ℕ × ℕ := (2,1)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b0_1 : Covers 500 a0 a1 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b1_2 : Covers 500 a1 a2 :=
  scan_sound 500 _ _ (by rfl)
theorem b0_2 : Covers 1000 a0 a2 :=
  combine 500 500 _ _ _ b0_1 b1_2
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b2_3 : Covers 500 a2 a3 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b3_4 : Covers 500 a3 a4 :=
  scan_sound 500 _ _ (by rfl)
theorem b2_4 : Covers 1000 a2 a4 :=
  combine 500 500 _ _ _ b2_3 b3_4
theorem b0_4 : Covers 2000 a0 a4 :=
  combine 1000 1000 _ _ _ b0_2 b2_4
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b4_5 : Covers 500 a4 a5 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b5_6 : Covers 500 a5 a6 :=
  scan_sound 500 _ _ (by rfl)
theorem b4_6 : Covers 1000 a4 a6 :=
  combine 500 500 _ _ _ b4_5 b5_6
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b6_7 : Covers 500 a6 a7 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b7_8 : Covers 500 a7 a8 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b8_9 : Covers 500 a8 a9 :=
  scan_sound 500 _ _ (by rfl)
theorem b7_9 : Covers 1000 a7 a9 :=
  combine 500 500 _ _ _ b7_8 b8_9
theorem b6_9 : Covers 1500 a6 a9 :=
  combine 500 1000 _ _ _ b6_7 b7_9
theorem b4_9 : Covers 2500 a4 a9 :=
  combine 1000 1500 _ _ _ b4_6 b6_9
theorem b0_9 : Covers 4500 a0 a9 :=
  combine 2000 2500 _ _ _ b0_4 b4_9
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b9_10 : Covers 500 a9 a10 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b10_11 : Covers 500 a10 a11 :=
  scan_sound 500 _ _ (by rfl)
theorem b9_11 : Covers 1000 a9 a11 :=
  combine 500 500 _ _ _ b9_10 b10_11
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b11_12 : Covers 500 a11 a12 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b12_13 : Covers 500 a12 a13 :=
  scan_sound 500 _ _ (by rfl)
theorem b11_13 : Covers 1000 a11 a13 :=
  combine 500 500 _ _ _ b11_12 b12_13
theorem b9_13 : Covers 2000 a9 a13 :=
  combine 1000 1000 _ _ _ b9_11 b11_13
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b13_14 : Covers 500 a13 a14 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b14_15 : Covers 500 a14 a15 :=
  scan_sound 500 _ _ (by rfl)
theorem b13_15 : Covers 1000 a13 a15 :=
  combine 500 500 _ _ _ b13_14 b14_15
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b15_16 : Covers 500 a15 a16 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b16_17 : Covers 500 a16 a17 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b17_18 : Covers 500 a17 a18 :=
  scan_sound 500 _ _ (by rfl)
theorem b16_18 : Covers 1000 a16 a18 :=
  combine 500 500 _ _ _ b16_17 b17_18
theorem b15_18 : Covers 1500 a15 a18 :=
  combine 500 1000 _ _ _ b15_16 b16_18
theorem b13_18 : Covers 2500 a13 a18 :=
  combine 1000 1500 _ _ _ b13_15 b15_18
theorem b9_18 : Covers 4500 a9 a18 :=
  combine 2000 2500 _ _ _ b9_13 b13_18
theorem b0_18 : Covers 9000 a0 a18 :=
  combine 4500 4500 _ _ _ b0_9 b9_18
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b18_19 : Covers 500 a18 a19 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b19_20 : Covers 500 a19 a20 :=
  scan_sound 500 _ _ (by rfl)
theorem b18_20 : Covers 1000 a18 a20 :=
  combine 500 500 _ _ _ b18_19 b19_20
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b20_21 : Covers 500 a20 a21 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b21_22 : Covers 500 a21 a22 :=
  scan_sound 500 _ _ (by rfl)
theorem b20_22 : Covers 1000 a20 a22 :=
  combine 500 500 _ _ _ b20_21 b21_22
theorem b18_22 : Covers 2000 a18 a22 :=
  combine 1000 1000 _ _ _ b18_20 b20_22
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b22_23 : Covers 500 a22 a23 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b23_24 : Covers 500 a23 a24 :=
  scan_sound 500 _ _ (by rfl)
theorem b22_24 : Covers 1000 a22 a24 :=
  combine 500 500 _ _ _ b22_23 b23_24
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b24_25 : Covers 500 a24 a25 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b25_26 : Covers 500 a25 a26 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b26_27 : Covers 500 a26 a27 :=
  scan_sound 500 _ _ (by rfl)
theorem b25_27 : Covers 1000 a25 a27 :=
  combine 500 500 _ _ _ b25_26 b26_27
theorem b24_27 : Covers 1500 a24 a27 :=
  combine 500 1000 _ _ _ b24_25 b25_27
theorem b22_27 : Covers 2500 a22 a27 :=
  combine 1000 1500 _ _ _ b22_24 b24_27
theorem b18_27 : Covers 4500 a18 a27 :=
  combine 2000 2500 _ _ _ b18_22 b22_27
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b27_28 : Covers 500 a27 a28 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b28_29 : Covers 500 a28 a29 :=
  scan_sound 500 _ _ (by rfl)
theorem b27_29 : Covers 1000 a27 a29 :=
  combine 500 500 _ _ _ b27_28 b28_29
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b29_30 : Covers 500 a29 a30 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b30_31 : Covers 500 a30 a31 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b31_32 : Covers 500 a31 a32 :=
  scan_sound 500 _ _ (by rfl)
theorem b30_32 : Covers 1000 a30 a32 :=
  combine 500 500 _ _ _ b30_31 b31_32
theorem b29_32 : Covers 1500 a29 a32 :=
  combine 500 1000 _ _ _ b29_30 b30_32
theorem b27_32 : Covers 2500 a27 a32 :=
  combine 1000 1500 _ _ _ b27_29 b29_32
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b32_33 : Covers 500 a32 a33 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b33_34 : Covers 500 a33 a34 :=
  scan_sound 500 _ _ (by rfl)
theorem b32_34 : Covers 1000 a32 a34 :=
  combine 500 500 _ _ _ b32_33 b33_34
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b34_35 : Covers 500 a34 a35 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b35_36 : Covers 500 a35 a36 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b36_37 : Covers 500 a36 a37 :=
  scan_sound 500 _ _ (by rfl)
theorem b35_37 : Covers 1000 a35 a37 :=
  combine 500 500 _ _ _ b35_36 b36_37
theorem b34_37 : Covers 1500 a34 a37 :=
  combine 500 1000 _ _ _ b34_35 b35_37
theorem b32_37 : Covers 2500 a32 a37 :=
  combine 1000 1500 _ _ _ b32_34 b34_37
theorem b27_37 : Covers 5000 a27 a37 :=
  combine 2500 2500 _ _ _ b27_32 b32_37
theorem b18_37 : Covers 9500 a18 a37 :=
  combine 4500 5000 _ _ _ b18_27 b27_37
theorem b0_37 : Covers 18500 a0 a37 :=
  combine 9000 9500 _ _ _ b0_18 b18_37
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b37_38 : Covers 500 a37 a38 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b38_39 : Covers 500 a38 a39 :=
  scan_sound 500 _ _ (by rfl)
theorem b37_39 : Covers 1000 a37 a39 :=
  combine 500 500 _ _ _ b37_38 b38_39
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b39_40 : Covers 500 a39 a40 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b40_41 : Covers 500 a40 a41 :=
  scan_sound 500 _ _ (by rfl)
theorem b39_41 : Covers 1000 a39 a41 :=
  combine 500 500 _ _ _ b39_40 b40_41
theorem b37_41 : Covers 2000 a37 a41 :=
  combine 1000 1000 _ _ _ b37_39 b39_41
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b41_42 : Covers 500 a41 a42 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b42_43 : Covers 500 a42 a43 :=
  scan_sound 500 _ _ (by rfl)
theorem b41_43 : Covers 1000 a41 a43 :=
  combine 500 500 _ _ _ b41_42 b42_43
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b43_44 : Covers 500 a43 a44 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b44_45 : Covers 500 a44 a45 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b45_46 : Covers 500 a45 a46 :=
  scan_sound 500 _ _ (by rfl)
theorem b44_46 : Covers 1000 a44 a46 :=
  combine 500 500 _ _ _ b44_45 b45_46
theorem b43_46 : Covers 1500 a43 a46 :=
  combine 500 1000 _ _ _ b43_44 b44_46
theorem b41_46 : Covers 2500 a41 a46 :=
  combine 1000 1500 _ _ _ b41_43 b43_46
theorem b37_46 : Covers 4500 a37 a46 :=
  combine 2000 2500 _ _ _ b37_41 b41_46
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b46_47 : Covers 500 a46 a47 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b47_48 : Covers 500 a47 a48 :=
  scan_sound 500 _ _ (by rfl)
theorem b46_48 : Covers 1000 a46 a48 :=
  combine 500 500 _ _ _ b46_47 b47_48
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b48_49 : Covers 500 a48 a49 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b49_50 : Covers 500 a49 a50 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b50_51 : Covers 500 a50 a51 :=
  scan_sound 500 _ _ (by rfl)
theorem b49_51 : Covers 1000 a49 a51 :=
  combine 500 500 _ _ _ b49_50 b50_51
theorem b48_51 : Covers 1500 a48 a51 :=
  combine 500 1000 _ _ _ b48_49 b49_51
theorem b46_51 : Covers 2500 a46 a51 :=
  combine 1000 1500 _ _ _ b46_48 b48_51
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b51_52 : Covers 500 a51 a52 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b52_53 : Covers 500 a52 a53 :=
  scan_sound 500 _ _ (by rfl)
theorem b51_53 : Covers 1000 a51 a53 :=
  combine 500 500 _ _ _ b51_52 b52_53
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b53_54 : Covers 500 a53 a54 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b54_55 : Covers 500 a54 a55 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b55_56 : Covers 500 a55 a56 :=
  scan_sound 500 _ _ (by rfl)
theorem b54_56 : Covers 1000 a54 a56 :=
  combine 500 500 _ _ _ b54_55 b55_56
theorem b53_56 : Covers 1500 a53 a56 :=
  combine 500 1000 _ _ _ b53_54 b54_56
theorem b51_56 : Covers 2500 a51 a56 :=
  combine 1000 1500 _ _ _ b51_53 b53_56
theorem b46_56 : Covers 5000 a46 a56 :=
  combine 2500 2500 _ _ _ b46_51 b51_56
theorem b37_56 : Covers 9500 a37 a56 :=
  combine 4500 5000 _ _ _ b37_46 b46_56
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b56_57 : Covers 500 a56 a57 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b57_58 : Covers 500 a57 a58 :=
  scan_sound 500 _ _ (by rfl)
theorem b56_58 : Covers 1000 a56 a58 :=
  combine 500 500 _ _ _ b56_57 b57_58
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b58_59 : Covers 500 a58 a59 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b59_60 : Covers 500 a59 a60 :=
  scan_sound 500 _ _ (by rfl)
theorem b58_60 : Covers 1000 a58 a60 :=
  combine 500 500 _ _ _ b58_59 b59_60
theorem b56_60 : Covers 2000 a56 a60 :=
  combine 1000 1000 _ _ _ b56_58 b58_60
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b60_61 : Covers 500 a60 a61 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b61_62 : Covers 500 a61 a62 :=
  scan_sound 500 _ _ (by rfl)
theorem b60_62 : Covers 1000 a60 a62 :=
  combine 500 500 _ _ _ b60_61 b61_62
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b62_63 : Covers 500 a62 a63 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b63_64 : Covers 500 a63 a64 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b64_65 : Covers 500 a64 a65 :=
  scan_sound 500 _ _ (by rfl)
theorem b63_65 : Covers 1000 a63 a65 :=
  combine 500 500 _ _ _ b63_64 b64_65
theorem b62_65 : Covers 1500 a62 a65 :=
  combine 500 1000 _ _ _ b62_63 b63_65
theorem b60_65 : Covers 2500 a60 a65 :=
  combine 1000 1500 _ _ _ b60_62 b62_65
theorem b56_65 : Covers 4500 a56 a65 :=
  combine 2000 2500 _ _ _ b56_60 b60_65
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b65_66 : Covers 500 a65 a66 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b66_67 : Covers 500 a66 a67 :=
  scan_sound 500 _ _ (by rfl)
theorem b65_67 : Covers 1000 a65 a67 :=
  combine 500 500 _ _ _ b65_66 b66_67
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b67_68 : Covers 500 a67 a68 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b68_69 : Covers 500 a68 a69 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b69_70 : Covers 500 a69 a70 :=
  scan_sound 500 _ _ (by rfl)
theorem b68_70 : Covers 1000 a68 a70 :=
  combine 500 500 _ _ _ b68_69 b69_70
theorem b67_70 : Covers 1500 a67 a70 :=
  combine 500 1000 _ _ _ b67_68 b68_70
theorem b65_70 : Covers 2500 a65 a70 :=
  combine 1000 1500 _ _ _ b65_67 b67_70
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b70_71 : Covers 500 a70 a71 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b71_72 : Covers 500 a71 a72 :=
  scan_sound 500 _ _ (by rfl)
theorem b70_72 : Covers 1000 a70 a72 :=
  combine 500 500 _ _ _ b70_71 b71_72
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b72_73 : Covers 500 a72 a73 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b73_74 : Covers 500 a73 a74 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b74_75 : Covers 500 a74 a75 :=
  scan_sound 500 _ _ (by rfl)
theorem b73_75 : Covers 1000 a73 a75 :=
  combine 500 500 _ _ _ b73_74 b74_75
theorem b72_75 : Covers 1500 a72 a75 :=
  combine 500 1000 _ _ _ b72_73 b73_75
theorem b70_75 : Covers 2500 a70 a75 :=
  combine 1000 1500 _ _ _ b70_72 b72_75
theorem b65_75 : Covers 5000 a65 a75 :=
  combine 2500 2500 _ _ _ b65_70 b70_75
theorem b56_75 : Covers 9500 a56 a75 :=
  combine 4500 5000 _ _ _ b56_65 b65_75
theorem b37_75 : Covers 19000 a37 a75 :=
  combine 9500 9500 _ _ _ b37_56 b56_75
theorem b0_75 : Covers 37500 a0 a75 :=
  combine 18500 19000 _ _ _ b0_37 b37_75
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b75_76 : Covers 500 a75 a76 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b76_77 : Covers 500 a76 a77 :=
  scan_sound 500 _ _ (by rfl)
theorem b75_77 : Covers 1000 a75 a77 :=
  combine 500 500 _ _ _ b75_76 b76_77
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b77_78 : Covers 500 a77 a78 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b78_79 : Covers 500 a78 a79 :=
  scan_sound 500 _ _ (by rfl)
theorem b77_79 : Covers 1000 a77 a79 :=
  combine 500 500 _ _ _ b77_78 b78_79
theorem b75_79 : Covers 2000 a75 a79 :=
  combine 1000 1000 _ _ _ b75_77 b77_79
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b79_80 : Covers 500 a79 a80 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b80_81 : Covers 500 a80 a81 :=
  scan_sound 500 _ _ (by rfl)
theorem b79_81 : Covers 1000 a79 a81 :=
  combine 500 500 _ _ _ b79_80 b80_81
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b81_82 : Covers 500 a81 a82 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b82_83 : Covers 500 a82 a83 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b83_84 : Covers 500 a83 a84 :=
  scan_sound 500 _ _ (by rfl)
theorem b82_84 : Covers 1000 a82 a84 :=
  combine 500 500 _ _ _ b82_83 b83_84
theorem b81_84 : Covers 1500 a81 a84 :=
  combine 500 1000 _ _ _ b81_82 b82_84
theorem b79_84 : Covers 2500 a79 a84 :=
  combine 1000 1500 _ _ _ b79_81 b81_84
theorem b75_84 : Covers 4500 a75 a84 :=
  combine 2000 2500 _ _ _ b75_79 b79_84
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b84_85 : Covers 500 a84 a85 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b85_86 : Covers 500 a85 a86 :=
  scan_sound 500 _ _ (by rfl)
theorem b84_86 : Covers 1000 a84 a86 :=
  combine 500 500 _ _ _ b84_85 b85_86
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b86_87 : Covers 500 a86 a87 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b87_88 : Covers 500 a87 a88 :=
  scan_sound 500 _ _ (by rfl)
theorem b86_88 : Covers 1000 a86 a88 :=
  combine 500 500 _ _ _ b86_87 b87_88
theorem b84_88 : Covers 2000 a84 a88 :=
  combine 1000 1000 _ _ _ b84_86 b86_88
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b88_89 : Covers 500 a88 a89 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b89_90 : Covers 500 a89 a90 :=
  scan_sound 500 _ _ (by rfl)
theorem b88_90 : Covers 1000 a88 a90 :=
  combine 500 500 _ _ _ b88_89 b89_90
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b90_91 : Covers 500 a90 a91 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b91_92 : Covers 500 a91 a92 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b92_93 : Covers 500 a92 a93 :=
  scan_sound 500 _ _ (by rfl)
theorem b91_93 : Covers 1000 a91 a93 :=
  combine 500 500 _ _ _ b91_92 b92_93
theorem b90_93 : Covers 1500 a90 a93 :=
  combine 500 1000 _ _ _ b90_91 b91_93
theorem b88_93 : Covers 2500 a88 a93 :=
  combine 1000 1500 _ _ _ b88_90 b90_93
theorem b84_93 : Covers 4500 a84 a93 :=
  combine 2000 2500 _ _ _ b84_88 b88_93
theorem b75_93 : Covers 9000 a75 a93 :=
  combine 4500 4500 _ _ _ b75_84 b84_93
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b93_94 : Covers 500 a93 a94 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b94_95 : Covers 500 a94 a95 :=
  scan_sound 500 _ _ (by rfl)
theorem b93_95 : Covers 1000 a93 a95 :=
  combine 500 500 _ _ _ b93_94 b94_95
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b95_96 : Covers 500 a95 a96 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b96_97 : Covers 500 a96 a97 :=
  scan_sound 500 _ _ (by rfl)
theorem b95_97 : Covers 1000 a95 a97 :=
  combine 500 500 _ _ _ b95_96 b96_97
theorem b93_97 : Covers 2000 a93 a97 :=
  combine 1000 1000 _ _ _ b93_95 b95_97
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b97_98 : Covers 500 a97 a98 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b98_99 : Covers 500 a98 a99 :=
  scan_sound 500 _ _ (by rfl)
theorem b97_99 : Covers 1000 a97 a99 :=
  combine 500 500 _ _ _ b97_98 b98_99
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b99_100 : Covers 500 a99 a100 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b100_101 : Covers 500 a100 a101 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b101_102 : Covers 500 a101 a102 :=
  scan_sound 500 _ _ (by rfl)
theorem b100_102 : Covers 1000 a100 a102 :=
  combine 500 500 _ _ _ b100_101 b101_102
theorem b99_102 : Covers 1500 a99 a102 :=
  combine 500 1000 _ _ _ b99_100 b100_102
theorem b97_102 : Covers 2500 a97 a102 :=
  combine 1000 1500 _ _ _ b97_99 b99_102
theorem b93_102 : Covers 4500 a93 a102 :=
  combine 2000 2500 _ _ _ b93_97 b97_102
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b102_103 : Covers 500 a102 a103 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b103_104 : Covers 500 a103 a104 :=
  scan_sound 500 _ _ (by rfl)
theorem b102_104 : Covers 1000 a102 a104 :=
  combine 500 500 _ _ _ b102_103 b103_104
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b104_105 : Covers 500 a104 a105 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b105_106 : Covers 500 a105 a106 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b106_107 : Covers 500 a106 a107 :=
  scan_sound 500 _ _ (by rfl)
theorem b105_107 : Covers 1000 a105 a107 :=
  combine 500 500 _ _ _ b105_106 b106_107
theorem b104_107 : Covers 1500 a104 a107 :=
  combine 500 1000 _ _ _ b104_105 b105_107
theorem b102_107 : Covers 2500 a102 a107 :=
  combine 1000 1500 _ _ _ b102_104 b104_107
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b107_108 : Covers 500 a107 a108 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b108_109 : Covers 500 a108 a109 :=
  scan_sound 500 _ _ (by rfl)
theorem b107_109 : Covers 1000 a107 a109 :=
  combine 500 500 _ _ _ b107_108 b108_109
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b109_110 : Covers 500 a109 a110 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b110_111 : Covers 500 a110 a111 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b111_112 : Covers 500 a111 a112 :=
  scan_sound 500 _ _ (by rfl)
theorem b110_112 : Covers 1000 a110 a112 :=
  combine 500 500 _ _ _ b110_111 b111_112
theorem b109_112 : Covers 1500 a109 a112 :=
  combine 500 1000 _ _ _ b109_110 b110_112
theorem b107_112 : Covers 2500 a107 a112 :=
  combine 1000 1500 _ _ _ b107_109 b109_112
theorem b102_112 : Covers 5000 a102 a112 :=
  combine 2500 2500 _ _ _ b102_107 b107_112
theorem b93_112 : Covers 9500 a93 a112 :=
  combine 4500 5000 _ _ _ b93_102 b102_112
theorem b75_112 : Covers 18500 a75 a112 :=
  combine 9000 9500 _ _ _ b75_93 b93_112
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b112_113 : Covers 500 a112 a113 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b113_114 : Covers 500 a113 a114 :=
  scan_sound 500 _ _ (by rfl)
theorem b112_114 : Covers 1000 a112 a114 :=
  combine 500 500 _ _ _ b112_113 b113_114
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b114_115 : Covers 500 a114 a115 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b115_116 : Covers 500 a115 a116 :=
  scan_sound 500 _ _ (by rfl)
theorem b114_116 : Covers 1000 a114 a116 :=
  combine 500 500 _ _ _ b114_115 b115_116
theorem b112_116 : Covers 2000 a112 a116 :=
  combine 1000 1000 _ _ _ b112_114 b114_116
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b116_117 : Covers 500 a116 a117 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b117_118 : Covers 500 a117 a118 :=
  scan_sound 500 _ _ (by rfl)
theorem b116_118 : Covers 1000 a116 a118 :=
  combine 500 500 _ _ _ b116_117 b117_118
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b118_119 : Covers 500 a118 a119 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b119_120 : Covers 500 a119 a120 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b120_121 : Covers 500 a120 a121 :=
  scan_sound 500 _ _ (by rfl)
theorem b119_121 : Covers 1000 a119 a121 :=
  combine 500 500 _ _ _ b119_120 b120_121
theorem b118_121 : Covers 1500 a118 a121 :=
  combine 500 1000 _ _ _ b118_119 b119_121
theorem b116_121 : Covers 2500 a116 a121 :=
  combine 1000 1500 _ _ _ b116_118 b118_121
theorem b112_121 : Covers 4500 a112 a121 :=
  combine 2000 2500 _ _ _ b112_116 b116_121
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b121_122 : Covers 500 a121 a122 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b122_123 : Covers 500 a122 a123 :=
  scan_sound 500 _ _ (by rfl)
theorem b121_123 : Covers 1000 a121 a123 :=
  combine 500 500 _ _ _ b121_122 b122_123
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b123_124 : Covers 500 a123 a124 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b124_125 : Covers 500 a124 a125 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b125_126 : Covers 500 a125 a126 :=
  scan_sound 500 _ _ (by rfl)
theorem b124_126 : Covers 1000 a124 a126 :=
  combine 500 500 _ _ _ b124_125 b125_126
theorem b123_126 : Covers 1500 a123 a126 :=
  combine 500 1000 _ _ _ b123_124 b124_126
theorem b121_126 : Covers 2500 a121 a126 :=
  combine 1000 1500 _ _ _ b121_123 b123_126
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b126_127 : Covers 500 a126 a127 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b127_128 : Covers 500 a127 a128 :=
  scan_sound 500 _ _ (by rfl)
theorem b126_128 : Covers 1000 a126 a128 :=
  combine 500 500 _ _ _ b126_127 b127_128
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b128_129 : Covers 500 a128 a129 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b129_130 : Covers 500 a129 a130 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b130_131 : Covers 500 a130 a131 :=
  scan_sound 500 _ _ (by rfl)
theorem b129_131 : Covers 1000 a129 a131 :=
  combine 500 500 _ _ _ b129_130 b130_131
theorem b128_131 : Covers 1500 a128 a131 :=
  combine 500 1000 _ _ _ b128_129 b129_131
theorem b126_131 : Covers 2500 a126 a131 :=
  combine 1000 1500 _ _ _ b126_128 b128_131
theorem b121_131 : Covers 5000 a121 a131 :=
  combine 2500 2500 _ _ _ b121_126 b126_131
theorem b112_131 : Covers 9500 a112 a131 :=
  combine 4500 5000 _ _ _ b112_121 b121_131
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b131_132 : Covers 500 a131 a132 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b132_133 : Covers 500 a132 a133 :=
  scan_sound 500 _ _ (by rfl)
theorem b131_133 : Covers 1000 a131 a133 :=
  combine 500 500 _ _ _ b131_132 b132_133
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b133_134 : Covers 500 a133 a134 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b134_135 : Covers 500 a134 a135 :=
  scan_sound 500 _ _ (by rfl)
theorem b133_135 : Covers 1000 a133 a135 :=
  combine 500 500 _ _ _ b133_134 b134_135
theorem b131_135 : Covers 2000 a131 a135 :=
  combine 1000 1000 _ _ _ b131_133 b133_135
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b135_136 : Covers 500 a135 a136 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b136_137 : Covers 500 a136 a137 :=
  scan_sound 500 _ _ (by rfl)
theorem b135_137 : Covers 1000 a135 a137 :=
  combine 500 500 _ _ _ b135_136 b136_137
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b137_138 : Covers 500 a137 a138 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b138_139 : Covers 500 a138 a139 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b139_140 : Covers 500 a139 a140 :=
  scan_sound 500 _ _ (by rfl)
theorem b138_140 : Covers 1000 a138 a140 :=
  combine 500 500 _ _ _ b138_139 b139_140
theorem b137_140 : Covers 1500 a137 a140 :=
  combine 500 1000 _ _ _ b137_138 b138_140
theorem b135_140 : Covers 2500 a135 a140 :=
  combine 1000 1500 _ _ _ b135_137 b137_140
theorem b131_140 : Covers 4500 a131 a140 :=
  combine 2000 2500 _ _ _ b131_135 b135_140
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b140_141 : Covers 500 a140 a141 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b141_142 : Covers 500 a141 a142 :=
  scan_sound 500 _ _ (by rfl)
theorem b140_142 : Covers 1000 a140 a142 :=
  combine 500 500 _ _ _ b140_141 b141_142
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b142_143 : Covers 500 a142 a143 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b143_144 : Covers 500 a143 a144 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b144_145 : Covers 500 a144 a145 :=
  scan_sound 500 _ _ (by rfl)
theorem b143_145 : Covers 1000 a143 a145 :=
  combine 500 500 _ _ _ b143_144 b144_145
theorem b142_145 : Covers 1500 a142 a145 :=
  combine 500 1000 _ _ _ b142_143 b143_145
theorem b140_145 : Covers 2500 a140 a145 :=
  combine 1000 1500 _ _ _ b140_142 b142_145
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b145_146 : Covers 500 a145 a146 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b146_147 : Covers 500 a146 a147 :=
  scan_sound 500 _ _ (by rfl)
theorem b145_147 : Covers 1000 a145 a147 :=
  combine 500 500 _ _ _ b145_146 b146_147
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b147_148 : Covers 500 a147 a148 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b148_149 : Covers 500 a148 a149 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b149_150 : Covers 500 a149 a150 :=
  scan_sound 500 _ _ (by rfl)
theorem b148_150 : Covers 1000 a148 a150 :=
  combine 500 500 _ _ _ b148_149 b149_150
theorem b147_150 : Covers 1500 a147 a150 :=
  combine 500 1000 _ _ _ b147_148 b148_150
theorem b145_150 : Covers 2500 a145 a150 :=
  combine 1000 1500 _ _ _ b145_147 b147_150
theorem b140_150 : Covers 5000 a140 a150 :=
  combine 2500 2500 _ _ _ b140_145 b145_150
theorem b131_150 : Covers 9500 a131 a150 :=
  combine 4500 5000 _ _ _ b131_140 b140_150
theorem b112_150 : Covers 19000 a112 a150 :=
  combine 9500 9500 _ _ _ b112_131 b131_150
theorem b75_150 : Covers 37500 a75 a150 :=
  combine 18500 19000 _ _ _ b75_112 b112_150
theorem b0_150 : Covers 75000 a0 a150 :=
  combine 37500 37500 _ _ _ b0_75 b75_150
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b150_151 : Covers 500 a150 a151 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b151_152 : Covers 500 a151 a152 :=
  scan_sound 500 _ _ (by rfl)
theorem b150_152 : Covers 1000 a150 a152 :=
  combine 500 500 _ _ _ b150_151 b151_152
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b152_153 : Covers 500 a152 a153 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b153_154 : Covers 500 a153 a154 :=
  scan_sound 500 _ _ (by rfl)
theorem b152_154 : Covers 1000 a152 a154 :=
  combine 500 500 _ _ _ b152_153 b153_154
theorem b150_154 : Covers 2000 a150 a154 :=
  combine 1000 1000 _ _ _ b150_152 b152_154
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b154_155 : Covers 500 a154 a155 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b155_156 : Covers 500 a155 a156 :=
  scan_sound 500 _ _ (by rfl)
theorem b154_156 : Covers 1000 a154 a156 :=
  combine 500 500 _ _ _ b154_155 b155_156
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b156_157 : Covers 500 a156 a157 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b157_158 : Covers 500 a157 a158 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b158_159 : Covers 500 a158 a159 :=
  scan_sound 500 _ _ (by rfl)
theorem b157_159 : Covers 1000 a157 a159 :=
  combine 500 500 _ _ _ b157_158 b158_159
theorem b156_159 : Covers 1500 a156 a159 :=
  combine 500 1000 _ _ _ b156_157 b157_159
theorem b154_159 : Covers 2500 a154 a159 :=
  combine 1000 1500 _ _ _ b154_156 b156_159
theorem b150_159 : Covers 4500 a150 a159 :=
  combine 2000 2500 _ _ _ b150_154 b154_159
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b159_160 : Covers 500 a159 a160 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b160_161 : Covers 500 a160 a161 :=
  scan_sound 500 _ _ (by rfl)
theorem b159_161 : Covers 1000 a159 a161 :=
  combine 500 500 _ _ _ b159_160 b160_161
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b161_162 : Covers 500 a161 a162 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b162_163 : Covers 500 a162 a163 :=
  scan_sound 500 _ _ (by rfl)
theorem b161_163 : Covers 1000 a161 a163 :=
  combine 500 500 _ _ _ b161_162 b162_163
theorem b159_163 : Covers 2000 a159 a163 :=
  combine 1000 1000 _ _ _ b159_161 b161_163
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b163_164 : Covers 500 a163 a164 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b164_165 : Covers 500 a164 a165 :=
  scan_sound 500 _ _ (by rfl)
theorem b163_165 : Covers 1000 a163 a165 :=
  combine 500 500 _ _ _ b163_164 b164_165
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b165_166 : Covers 500 a165 a166 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b166_167 : Covers 500 a166 a167 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b167_168 : Covers 500 a167 a168 :=
  scan_sound 500 _ _ (by rfl)
theorem b166_168 : Covers 1000 a166 a168 :=
  combine 500 500 _ _ _ b166_167 b167_168
theorem b165_168 : Covers 1500 a165 a168 :=
  combine 500 1000 _ _ _ b165_166 b166_168
theorem b163_168 : Covers 2500 a163 a168 :=
  combine 1000 1500 _ _ _ b163_165 b165_168
theorem b159_168 : Covers 4500 a159 a168 :=
  combine 2000 2500 _ _ _ b159_163 b163_168
theorem b150_168 : Covers 9000 a150 a168 :=
  combine 4500 4500 _ _ _ b150_159 b159_168
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b168_169 : Covers 500 a168 a169 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b169_170 : Covers 500 a169 a170 :=
  scan_sound 500 _ _ (by rfl)
theorem b168_170 : Covers 1000 a168 a170 :=
  combine 500 500 _ _ _ b168_169 b169_170
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b170_171 : Covers 500 a170 a171 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b171_172 : Covers 500 a171 a172 :=
  scan_sound 500 _ _ (by rfl)
theorem b170_172 : Covers 1000 a170 a172 :=
  combine 500 500 _ _ _ b170_171 b171_172
theorem b168_172 : Covers 2000 a168 a172 :=
  combine 1000 1000 _ _ _ b168_170 b170_172
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b172_173 : Covers 500 a172 a173 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b173_174 : Covers 500 a173 a174 :=
  scan_sound 500 _ _ (by rfl)
theorem b172_174 : Covers 1000 a172 a174 :=
  combine 500 500 _ _ _ b172_173 b173_174
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b174_175 : Covers 500 a174 a175 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b175_176 : Covers 500 a175 a176 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b176_177 : Covers 500 a176 a177 :=
  scan_sound 500 _ _ (by rfl)
theorem b175_177 : Covers 1000 a175 a177 :=
  combine 500 500 _ _ _ b175_176 b176_177
theorem b174_177 : Covers 1500 a174 a177 :=
  combine 500 1000 _ _ _ b174_175 b175_177
theorem b172_177 : Covers 2500 a172 a177 :=
  combine 1000 1500 _ _ _ b172_174 b174_177
theorem b168_177 : Covers 4500 a168 a177 :=
  combine 2000 2500 _ _ _ b168_172 b172_177
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b177_178 : Covers 500 a177 a178 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b178_179 : Covers 500 a178 a179 :=
  scan_sound 500 _ _ (by rfl)
theorem b177_179 : Covers 1000 a177 a179 :=
  combine 500 500 _ _ _ b177_178 b178_179
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b179_180 : Covers 500 a179 a180 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b180_181 : Covers 500 a180 a181 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b181_182 : Covers 500 a181 a182 :=
  scan_sound 500 _ _ (by rfl)
theorem b180_182 : Covers 1000 a180 a182 :=
  combine 500 500 _ _ _ b180_181 b181_182
theorem b179_182 : Covers 1500 a179 a182 :=
  combine 500 1000 _ _ _ b179_180 b180_182
theorem b177_182 : Covers 2500 a177 a182 :=
  combine 1000 1500 _ _ _ b177_179 b179_182
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b182_183 : Covers 500 a182 a183 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b183_184 : Covers 500 a183 a184 :=
  scan_sound 500 _ _ (by rfl)
theorem b182_184 : Covers 1000 a182 a184 :=
  combine 500 500 _ _ _ b182_183 b183_184
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b184_185 : Covers 500 a184 a185 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b185_186 : Covers 500 a185 a186 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b186_187 : Covers 500 a186 a187 :=
  scan_sound 500 _ _ (by rfl)
theorem b185_187 : Covers 1000 a185 a187 :=
  combine 500 500 _ _ _ b185_186 b186_187
theorem b184_187 : Covers 1500 a184 a187 :=
  combine 500 1000 _ _ _ b184_185 b185_187
theorem b182_187 : Covers 2500 a182 a187 :=
  combine 1000 1500 _ _ _ b182_184 b184_187
theorem b177_187 : Covers 5000 a177 a187 :=
  combine 2500 2500 _ _ _ b177_182 b182_187
theorem b168_187 : Covers 9500 a168 a187 :=
  combine 4500 5000 _ _ _ b168_177 b177_187
theorem b150_187 : Covers 18500 a150 a187 :=
  combine 9000 9500 _ _ _ b150_168 b168_187
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b187_188 : Covers 500 a187 a188 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b188_189 : Covers 500 a188 a189 :=
  scan_sound 500 _ _ (by rfl)
theorem b187_189 : Covers 1000 a187 a189 :=
  combine 500 500 _ _ _ b187_188 b188_189
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b189_190 : Covers 500 a189 a190 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b190_191 : Covers 500 a190 a191 :=
  scan_sound 500 _ _ (by rfl)
theorem b189_191 : Covers 1000 a189 a191 :=
  combine 500 500 _ _ _ b189_190 b190_191
theorem b187_191 : Covers 2000 a187 a191 :=
  combine 1000 1000 _ _ _ b187_189 b189_191
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b191_192 : Covers 500 a191 a192 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b192_193 : Covers 500 a192 a193 :=
  scan_sound 500 _ _ (by rfl)
theorem b191_193 : Covers 1000 a191 a193 :=
  combine 500 500 _ _ _ b191_192 b192_193
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b193_194 : Covers 500 a193 a194 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b194_195 : Covers 500 a194 a195 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b195_196 : Covers 500 a195 a196 :=
  scan_sound 500 _ _ (by rfl)
theorem b194_196 : Covers 1000 a194 a196 :=
  combine 500 500 _ _ _ b194_195 b195_196
theorem b193_196 : Covers 1500 a193 a196 :=
  combine 500 1000 _ _ _ b193_194 b194_196
theorem b191_196 : Covers 2500 a191 a196 :=
  combine 1000 1500 _ _ _ b191_193 b193_196
theorem b187_196 : Covers 4500 a187 a196 :=
  combine 2000 2500 _ _ _ b187_191 b191_196
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b196_197 : Covers 500 a196 a197 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b197_198 : Covers 500 a197 a198 :=
  scan_sound 500 _ _ (by rfl)
theorem b196_198 : Covers 1000 a196 a198 :=
  combine 500 500 _ _ _ b196_197 b197_198
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b198_199 : Covers 500 a198 a199 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b199_200 : Covers 500 a199 a200 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b200_201 : Covers 500 a200 a201 :=
  scan_sound 500 _ _ (by rfl)
theorem b199_201 : Covers 1000 a199 a201 :=
  combine 500 500 _ _ _ b199_200 b200_201
theorem b198_201 : Covers 1500 a198 a201 :=
  combine 500 1000 _ _ _ b198_199 b199_201
theorem b196_201 : Covers 2500 a196 a201 :=
  combine 1000 1500 _ _ _ b196_198 b198_201
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b201_202 : Covers 500 a201 a202 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b202_203 : Covers 500 a202 a203 :=
  scan_sound 500 _ _ (by rfl)
theorem b201_203 : Covers 1000 a201 a203 :=
  combine 500 500 _ _ _ b201_202 b202_203
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b203_204 : Covers 500 a203 a204 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b204_205 : Covers 500 a204 a205 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b205_206 : Covers 500 a205 a206 :=
  scan_sound 500 _ _ (by rfl)
theorem b204_206 : Covers 1000 a204 a206 :=
  combine 500 500 _ _ _ b204_205 b205_206
theorem b203_206 : Covers 1500 a203 a206 :=
  combine 500 1000 _ _ _ b203_204 b204_206
theorem b201_206 : Covers 2500 a201 a206 :=
  combine 1000 1500 _ _ _ b201_203 b203_206
theorem b196_206 : Covers 5000 a196 a206 :=
  combine 2500 2500 _ _ _ b196_201 b201_206
theorem b187_206 : Covers 9500 a187 a206 :=
  combine 4500 5000 _ _ _ b187_196 b196_206
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b206_207 : Covers 500 a206 a207 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b207_208 : Covers 500 a207 a208 :=
  scan_sound 500 _ _ (by rfl)
theorem b206_208 : Covers 1000 a206 a208 :=
  combine 500 500 _ _ _ b206_207 b207_208
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b208_209 : Covers 500 a208 a209 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b209_210 : Covers 500 a209 a210 :=
  scan_sound 500 _ _ (by rfl)
theorem b208_210 : Covers 1000 a208 a210 :=
  combine 500 500 _ _ _ b208_209 b209_210
theorem b206_210 : Covers 2000 a206 a210 :=
  combine 1000 1000 _ _ _ b206_208 b208_210
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b210_211 : Covers 500 a210 a211 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b211_212 : Covers 500 a211 a212 :=
  scan_sound 500 _ _ (by rfl)
theorem b210_212 : Covers 1000 a210 a212 :=
  combine 500 500 _ _ _ b210_211 b211_212
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b212_213 : Covers 500 a212 a213 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b213_214 : Covers 500 a213 a214 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b214_215 : Covers 500 a214 a215 :=
  scan_sound 500 _ _ (by rfl)
theorem b213_215 : Covers 1000 a213 a215 :=
  combine 500 500 _ _ _ b213_214 b214_215
theorem b212_215 : Covers 1500 a212 a215 :=
  combine 500 1000 _ _ _ b212_213 b213_215
theorem b210_215 : Covers 2500 a210 a215 :=
  combine 1000 1500 _ _ _ b210_212 b212_215
theorem b206_215 : Covers 4500 a206 a215 :=
  combine 2000 2500 _ _ _ b206_210 b210_215
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b215_216 : Covers 500 a215 a216 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b216_217 : Covers 500 a216 a217 :=
  scan_sound 500 _ _ (by rfl)
theorem b215_217 : Covers 1000 a215 a217 :=
  combine 500 500 _ _ _ b215_216 b216_217
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b217_218 : Covers 500 a217 a218 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b218_219 : Covers 500 a218 a219 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b219_220 : Covers 500 a219 a220 :=
  scan_sound 500 _ _ (by rfl)
theorem b218_220 : Covers 1000 a218 a220 :=
  combine 500 500 _ _ _ b218_219 b219_220
theorem b217_220 : Covers 1500 a217 a220 :=
  combine 500 1000 _ _ _ b217_218 b218_220
theorem b215_220 : Covers 2500 a215 a220 :=
  combine 1000 1500 _ _ _ b215_217 b217_220
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b220_221 : Covers 500 a220 a221 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b221_222 : Covers 500 a221 a222 :=
  scan_sound 500 _ _ (by rfl)
theorem b220_222 : Covers 1000 a220 a222 :=
  combine 500 500 _ _ _ b220_221 b221_222
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b222_223 : Covers 500 a222 a223 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b223_224 : Covers 500 a223 a224 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b224_225 : Covers 500 a224 a225 :=
  scan_sound 500 _ _ (by rfl)
theorem b223_225 : Covers 1000 a223 a225 :=
  combine 500 500 _ _ _ b223_224 b224_225
theorem b222_225 : Covers 1500 a222 a225 :=
  combine 500 1000 _ _ _ b222_223 b223_225
theorem b220_225 : Covers 2500 a220 a225 :=
  combine 1000 1500 _ _ _ b220_222 b222_225
theorem b215_225 : Covers 5000 a215 a225 :=
  combine 2500 2500 _ _ _ b215_220 b220_225
theorem b206_225 : Covers 9500 a206 a225 :=
  combine 4500 5000 _ _ _ b206_215 b215_225
theorem b187_225 : Covers 19000 a187 a225 :=
  combine 9500 9500 _ _ _ b187_206 b206_225
theorem b150_225 : Covers 37500 a150 a225 :=
  combine 18500 19000 _ _ _ b150_187 b187_225
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b225_226 : Covers 500 a225 a226 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b226_227 : Covers 500 a226 a227 :=
  scan_sound 500 _ _ (by rfl)
theorem b225_227 : Covers 1000 a225 a227 :=
  combine 500 500 _ _ _ b225_226 b226_227
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b227_228 : Covers 500 a227 a228 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b228_229 : Covers 500 a228 a229 :=
  scan_sound 500 _ _ (by rfl)
theorem b227_229 : Covers 1000 a227 a229 :=
  combine 500 500 _ _ _ b227_228 b228_229
theorem b225_229 : Covers 2000 a225 a229 :=
  combine 1000 1000 _ _ _ b225_227 b227_229
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b229_230 : Covers 500 a229 a230 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b230_231 : Covers 500 a230 a231 :=
  scan_sound 500 _ _ (by rfl)
theorem b229_231 : Covers 1000 a229 a231 :=
  combine 500 500 _ _ _ b229_230 b230_231
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b231_232 : Covers 500 a231 a232 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b232_233 : Covers 500 a232 a233 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b233_234 : Covers 500 a233 a234 :=
  scan_sound 500 _ _ (by rfl)
theorem b232_234 : Covers 1000 a232 a234 :=
  combine 500 500 _ _ _ b232_233 b233_234
theorem b231_234 : Covers 1500 a231 a234 :=
  combine 500 1000 _ _ _ b231_232 b232_234
theorem b229_234 : Covers 2500 a229 a234 :=
  combine 1000 1500 _ _ _ b229_231 b231_234
theorem b225_234 : Covers 4500 a225 a234 :=
  combine 2000 2500 _ _ _ b225_229 b229_234
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b234_235 : Covers 500 a234 a235 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b235_236 : Covers 500 a235 a236 :=
  scan_sound 500 _ _ (by rfl)
theorem b234_236 : Covers 1000 a234 a236 :=
  combine 500 500 _ _ _ b234_235 b235_236
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b236_237 : Covers 500 a236 a237 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b237_238 : Covers 500 a237 a238 :=
  scan_sound 500 _ _ (by rfl)
theorem b236_238 : Covers 1000 a236 a238 :=
  combine 500 500 _ _ _ b236_237 b237_238
theorem b234_238 : Covers 2000 a234 a238 :=
  combine 1000 1000 _ _ _ b234_236 b236_238
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b238_239 : Covers 500 a238 a239 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b239_240 : Covers 500 a239 a240 :=
  scan_sound 500 _ _ (by rfl)
theorem b238_240 : Covers 1000 a238 a240 :=
  combine 500 500 _ _ _ b238_239 b239_240
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b240_241 : Covers 500 a240 a241 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b241_242 : Covers 500 a241 a242 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b242_243 : Covers 500 a242 a243 :=
  scan_sound 500 _ _ (by rfl)
theorem b241_243 : Covers 1000 a241 a243 :=
  combine 500 500 _ _ _ b241_242 b242_243
theorem b240_243 : Covers 1500 a240 a243 :=
  combine 500 1000 _ _ _ b240_241 b241_243
theorem b238_243 : Covers 2500 a238 a243 :=
  combine 1000 1500 _ _ _ b238_240 b240_243
theorem b234_243 : Covers 4500 a234 a243 :=
  combine 2000 2500 _ _ _ b234_238 b238_243
theorem b225_243 : Covers 9000 a225 a243 :=
  combine 4500 4500 _ _ _ b225_234 b234_243
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b243_244 : Covers 500 a243 a244 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b244_245 : Covers 500 a244 a245 :=
  scan_sound 500 _ _ (by rfl)
theorem b243_245 : Covers 1000 a243 a245 :=
  combine 500 500 _ _ _ b243_244 b244_245
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b245_246 : Covers 500 a245 a246 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b246_247 : Covers 500 a246 a247 :=
  scan_sound 500 _ _ (by rfl)
theorem b245_247 : Covers 1000 a245 a247 :=
  combine 500 500 _ _ _ b245_246 b246_247
theorem b243_247 : Covers 2000 a243 a247 :=
  combine 1000 1000 _ _ _ b243_245 b245_247
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b247_248 : Covers 500 a247 a248 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b248_249 : Covers 500 a248 a249 :=
  scan_sound 500 _ _ (by rfl)
theorem b247_249 : Covers 1000 a247 a249 :=
  combine 500 500 _ _ _ b247_248 b248_249
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b249_250 : Covers 500 a249 a250 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b250_251 : Covers 500 a250 a251 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b251_252 : Covers 500 a251 a252 :=
  scan_sound 500 _ _ (by rfl)
theorem b250_252 : Covers 1000 a250 a252 :=
  combine 500 500 _ _ _ b250_251 b251_252
theorem b249_252 : Covers 1500 a249 a252 :=
  combine 500 1000 _ _ _ b249_250 b250_252
theorem b247_252 : Covers 2500 a247 a252 :=
  combine 1000 1500 _ _ _ b247_249 b249_252
theorem b243_252 : Covers 4500 a243 a252 :=
  combine 2000 2500 _ _ _ b243_247 b247_252
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b252_253 : Covers 500 a252 a253 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b253_254 : Covers 500 a253 a254 :=
  scan_sound 500 _ _ (by rfl)
theorem b252_254 : Covers 1000 a252 a254 :=
  combine 500 500 _ _ _ b252_253 b253_254
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b254_255 : Covers 500 a254 a255 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b255_256 : Covers 500 a255 a256 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b256_257 : Covers 500 a256 a257 :=
  scan_sound 500 _ _ (by rfl)
theorem b255_257 : Covers 1000 a255 a257 :=
  combine 500 500 _ _ _ b255_256 b256_257
theorem b254_257 : Covers 1500 a254 a257 :=
  combine 500 1000 _ _ _ b254_255 b255_257
theorem b252_257 : Covers 2500 a252 a257 :=
  combine 1000 1500 _ _ _ b252_254 b254_257
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b257_258 : Covers 500 a257 a258 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b258_259 : Covers 500 a258 a259 :=
  scan_sound 500 _ _ (by rfl)
theorem b257_259 : Covers 1000 a257 a259 :=
  combine 500 500 _ _ _ b257_258 b258_259
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b259_260 : Covers 500 a259 a260 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b260_261 : Covers 500 a260 a261 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b261_262 : Covers 500 a261 a262 :=
  scan_sound 500 _ _ (by rfl)
theorem b260_262 : Covers 1000 a260 a262 :=
  combine 500 500 _ _ _ b260_261 b261_262
theorem b259_262 : Covers 1500 a259 a262 :=
  combine 500 1000 _ _ _ b259_260 b260_262
theorem b257_262 : Covers 2500 a257 a262 :=
  combine 1000 1500 _ _ _ b257_259 b259_262
theorem b252_262 : Covers 5000 a252 a262 :=
  combine 2500 2500 _ _ _ b252_257 b257_262
theorem b243_262 : Covers 9500 a243 a262 :=
  combine 4500 5000 _ _ _ b243_252 b252_262
theorem b225_262 : Covers 18500 a225 a262 :=
  combine 9000 9500 _ _ _ b225_243 b243_262
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b262_263 : Covers 500 a262 a263 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b263_264 : Covers 500 a263 a264 :=
  scan_sound 500 _ _ (by rfl)
theorem b262_264 : Covers 1000 a262 a264 :=
  combine 500 500 _ _ _ b262_263 b263_264
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b264_265 : Covers 500 a264 a265 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b265_266 : Covers 500 a265 a266 :=
  scan_sound 500 _ _ (by rfl)
theorem b264_266 : Covers 1000 a264 a266 :=
  combine 500 500 _ _ _ b264_265 b265_266
theorem b262_266 : Covers 2000 a262 a266 :=
  combine 1000 1000 _ _ _ b262_264 b264_266
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b266_267 : Covers 500 a266 a267 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b267_268 : Covers 500 a267 a268 :=
  scan_sound 500 _ _ (by rfl)
theorem b266_268 : Covers 1000 a266 a268 :=
  combine 500 500 _ _ _ b266_267 b267_268
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b268_269 : Covers 500 a268 a269 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b269_270 : Covers 500 a269 a270 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b270_271 : Covers 500 a270 a271 :=
  scan_sound 500 _ _ (by rfl)
theorem b269_271 : Covers 1000 a269 a271 :=
  combine 500 500 _ _ _ b269_270 b270_271
theorem b268_271 : Covers 1500 a268 a271 :=
  combine 500 1000 _ _ _ b268_269 b269_271
theorem b266_271 : Covers 2500 a266 a271 :=
  combine 1000 1500 _ _ _ b266_268 b268_271
theorem b262_271 : Covers 4500 a262 a271 :=
  combine 2000 2500 _ _ _ b262_266 b266_271
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b271_272 : Covers 500 a271 a272 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b272_273 : Covers 500 a272 a273 :=
  scan_sound 500 _ _ (by rfl)
theorem b271_273 : Covers 1000 a271 a273 :=
  combine 500 500 _ _ _ b271_272 b272_273
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b273_274 : Covers 500 a273 a274 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b274_275 : Covers 500 a274 a275 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b275_276 : Covers 500 a275 a276 :=
  scan_sound 500 _ _ (by rfl)
theorem b274_276 : Covers 1000 a274 a276 :=
  combine 500 500 _ _ _ b274_275 b275_276
theorem b273_276 : Covers 1500 a273 a276 :=
  combine 500 1000 _ _ _ b273_274 b274_276
theorem b271_276 : Covers 2500 a271 a276 :=
  combine 1000 1500 _ _ _ b271_273 b273_276
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b276_277 : Covers 500 a276 a277 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b277_278 : Covers 500 a277 a278 :=
  scan_sound 500 _ _ (by rfl)
theorem b276_278 : Covers 1000 a276 a278 :=
  combine 500 500 _ _ _ b276_277 b277_278
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b278_279 : Covers 500 a278 a279 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b279_280 : Covers 500 a279 a280 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b280_281 : Covers 500 a280 a281 :=
  scan_sound 500 _ _ (by rfl)
theorem b279_281 : Covers 1000 a279 a281 :=
  combine 500 500 _ _ _ b279_280 b280_281
theorem b278_281 : Covers 1500 a278 a281 :=
  combine 500 1000 _ _ _ b278_279 b279_281
theorem b276_281 : Covers 2500 a276 a281 :=
  combine 1000 1500 _ _ _ b276_278 b278_281
theorem b271_281 : Covers 5000 a271 a281 :=
  combine 2500 2500 _ _ _ b271_276 b276_281
theorem b262_281 : Covers 9500 a262 a281 :=
  combine 4500 5000 _ _ _ b262_271 b271_281
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b281_282 : Covers 500 a281 a282 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b282_283 : Covers 500 a282 a283 :=
  scan_sound 500 _ _ (by rfl)
theorem b281_283 : Covers 1000 a281 a283 :=
  combine 500 500 _ _ _ b281_282 b282_283
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b283_284 : Covers 500 a283 a284 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b284_285 : Covers 500 a284 a285 :=
  scan_sound 500 _ _ (by rfl)
theorem b283_285 : Covers 1000 a283 a285 :=
  combine 500 500 _ _ _ b283_284 b284_285
theorem b281_285 : Covers 2000 a281 a285 :=
  combine 1000 1000 _ _ _ b281_283 b283_285
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b285_286 : Covers 500 a285 a286 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b286_287 : Covers 500 a286 a287 :=
  scan_sound 500 _ _ (by rfl)
theorem b285_287 : Covers 1000 a285 a287 :=
  combine 500 500 _ _ _ b285_286 b286_287
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b287_288 : Covers 500 a287 a288 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b288_289 : Covers 500 a288 a289 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b289_290 : Covers 500 a289 a290 :=
  scan_sound 500 _ _ (by rfl)
theorem b288_290 : Covers 1000 a288 a290 :=
  combine 500 500 _ _ _ b288_289 b289_290
theorem b287_290 : Covers 1500 a287 a290 :=
  combine 500 1000 _ _ _ b287_288 b288_290
theorem b285_290 : Covers 2500 a285 a290 :=
  combine 1000 1500 _ _ _ b285_287 b287_290
theorem b281_290 : Covers 4500 a281 a290 :=
  combine 2000 2500 _ _ _ b281_285 b285_290
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b290_291 : Covers 500 a290 a291 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b291_292 : Covers 500 a291 a292 :=
  scan_sound 500 _ _ (by rfl)
theorem b290_292 : Covers 1000 a290 a292 :=
  combine 500 500 _ _ _ b290_291 b291_292
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b292_293 : Covers 500 a292 a293 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b293_294 : Covers 500 a293 a294 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b294_295 : Covers 500 a294 a295 :=
  scan_sound 500 _ _ (by rfl)
theorem b293_295 : Covers 1000 a293 a295 :=
  combine 500 500 _ _ _ b293_294 b294_295
theorem b292_295 : Covers 1500 a292 a295 :=
  combine 500 1000 _ _ _ b292_293 b293_295
theorem b290_295 : Covers 2500 a290 a295 :=
  combine 1000 1500 _ _ _ b290_292 b292_295
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b295_296 : Covers 500 a295 a296 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b296_297 : Covers 500 a296 a297 :=
  scan_sound 500 _ _ (by rfl)
theorem b295_297 : Covers 1000 a295 a297 :=
  combine 500 500 _ _ _ b295_296 b296_297
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b297_298 : Covers 500 a297 a298 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b298_299 : Covers 500 a298 a299 :=
  scan_sound 500 _ _ (by rfl)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
theorem b299_300 : Covers 500 a299 a300 :=
  scan_sound 500 _ _ (by rfl)
theorem b298_300 : Covers 1000 a298 a300 :=
  combine 500 500 _ _ _ b298_299 b299_300
theorem b297_300 : Covers 1500 a297 a300 :=
  combine 500 1000 _ _ _ b297_298 b298_300
theorem b295_300 : Covers 2500 a295 a300 :=
  combine 1000 1500 _ _ _ b295_297 b297_300
theorem b290_300 : Covers 5000 a290 a300 :=
  combine 2500 2500 _ _ _ b290_295 b295_300
theorem b281_300 : Covers 9500 a281 a300 :=
  combine 4500 5000 _ _ _ b281_290 b290_300
theorem b262_300 : Covers 19000 a262 a300 :=
  combine 9500 9500 _ _ _ b262_281 b281_300
theorem b225_300 : Covers 37500 a225 a300 :=
  combine 18500 19000 _ _ _ b225_262 b262_300
theorem b150_300 : Covers 75000 a150 a300 :=
  combine 37500 37500 _ _ _ b150_225 b225_300
theorem b0_300 : Covers 150000 a0 a300 :=
  combine 75000 75000 _ _ _ b0_150 b150_300
theorem full : Covers 150000 (2,1) (2,1) := b0_300
end LucasFinite

namespace A117769Lucas

open OMA.S_oeis_a117769

abbrev modulus : ℕ := 458723083203 * 100000

def step (M : ℕ) (s : ℕ × ℕ) : ℕ × ℕ := (s.2, (s.1 + s.2) % M)

def pair (M : ℕ) : ℕ → ℕ × ℕ
  | 0 => (2 % M, 1 % M)
  | n+1 => step M (pair M n)

theorem pair_lucas (M n : ℕ) :
    pair M n = (lucas n % M, lucas (n+1) % M) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pair, ih, step]
    rw [show lucas (n + 2) = lucas (n + 1) + lucas n from rfl, Nat.add_comm (lucas (n + 1))]
    rw [← Nat.add_mod]

private theorem from_scan (n : ℕ) : LucasFinite.run n (2,1) = pair modulus n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [LucasFinite.run_add n 1, ih]; rfl

theorem pair_period_end : pair modulus 150000 = (2,1) :=
  (from_scan 150000).symm.trans LucasFinite.full.1

theorem pair_periodic : Function.Periodic (pair modulus) 150000 := by
  intro k
  induction k with
  | zero =>
    rw [Nat.zero_add]
    exact pair_period_end.trans (by decide : ((2,1) : ℕ × ℕ) = pair modulus 0)
  | succ k ih =>
    rw [Nat.succ_add]
    exact congrArg (step modulus) ih

theorem lucas_mod_period (k : ℕ) :
    lucas k % modulus = (pair modulus (k % 150000)).1 := by
  rw [pair_periodic.map_mod_nat, pair_lucas]

theorem product_smooth (x : ℕ) (hz : 0 ∉ Nat.digits 10 x) :
    SmoothFib.smooth (Nat.digits 10 x).prod := by
  intro p pp dvd
  obtain ⟨a, ha, pa⟩ := pp.prime.dvd_prod_iff.mp dvd
  have nz : a ≠ 0 := by rintro rfl; exact hz ha
  have ple := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) pa
  have alt := Nat.digits_lt_base (by decide : 1 < 10) ha
  have small : ∀ q : Fin 10, q.val.Prime → SmoothFib.allowed q.val := by decide
  exact small ⟨p, by omega⟩ pp

theorem allowed_product (x : ℕ) (hz : 0 ∉ Nat.digits 10 x)
    (fib : IsFib (Nat.digits 10 x).prod) :
    (Nat.digits 10 x).prod ∈ ([1,2,3,5,8,21,144] : List ℕ) := by
  obtain ⟨n,hn⟩ := fib
  have pos : 0 < (Nat.digits 10 x).prod := List.prod_pos (fun a ha => by
    apply Nat.pos_of_ne_zero
    rintro rfl
    exact hz ha)
  have sm := product_smooth x hz
  rw [hn] at pos sm ⊢
  exact SmoothFib.positive_smooth_fib pos sm

theorem lucas_mono_one : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → lucas a ≤ lucas b := by
  have step_le : ∀ n : ℕ, 1 ≤ n → lucas n ≤ lucas (n + 1) := by
    intro n hn
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero => decide
      | succ m =>
        change lucas (m + 2) ≤ lucas (m + 2) + lucas (m + 1)
        omega
  intro a b ha hab
  induction hab with
  | refl => exact le_refl _
  | @step m h ih => exact ih.trans (step_le m (Nat.le_trans ha h))

set_option maxRecDepth 10000 in
private theorem classify_small : ∀ i : Fin 24, 18 < lucas i.val →
    (Nat.digits 10 (lucas i.val)).prod ∈ ([1,2,3,5,8,21,144] : List ℕ) →
    0 ∈ Nat.digits 10 (lucas i.val) := by decide +kernel

theorem small_lucas (k : ℕ) (lt : lucas k < 100000) (lo : 18 < lucas k)
    (fib : IsFib (Nat.digits 10 (lucas k)).prod) : 0 ∈ Nat.digits 10 (lucas k) := by
  by_contra hz
  have upper : k < 24 := by
    by_contra! big
    have lower := lucas_mono_one (by decide : 1 ≤ 24) big
    have : 100000 ≤ lucas 24 := by decide +kernel
    omega
  exact hz (classify_small ⟨k,upper⟩ lo (allowed_product _ hz fib))

end A117769Lucas

namespace LucasFinite

theorem run_pair (r : ℕ) : run r (2,1) = A117769Lucas.pair modulus r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [run_add r 1,ih]
    rfl

theorem coverage (r g : ℕ) (hr : r < 150000)
    (hg : g ∈ ([1,2,3,5,8,21,144] : List ℕ)) :
    let x := (A117769Lucas.pair (458723083203*100000) r).1
    let z := x%100000
    0 < suffixProd z → suffixProd z ∣ g →
      (9*x+100000-9*z)%458723083203 ∈ targets (g/suffixProd z) := by
  dsimp only
  intro hv hd
  apply rowOK_mem hg hv hd
  change rowOK (A117769Lucas.pair modulus r).1 = true
  rw [← run_pair r]
  exact full.2 r hr

end LucasFinite

namespace LucasFinite
open LucasSearch
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem ok1 : (targets 1).all (good 1) = true := by rfl
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem ok2 : (targets 2).all (good 2) = true := by rfl
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem ok3 : (targets 3).all (good 3) = true := by rfl
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem ok4 : (targets 4).all (good 4) = true := by rfl
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem ok6 : (targets 6).all (good 6) = true := by rfl
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem ok8 : (targets 8).all (good 8) = true := by rfl
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem ok9 : (targets 9).all (good 9) = true := by rfl
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem ok12 : (targets 12).all (good 12) = true := by rfl
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem ok18 : (targets 18).all (good 18) = true := by rfl
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem ok24 : (targets 24).all (good 24) = true := by rfl
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem ok36 : (targets 36).all (good 36) = true := by rfl
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 8000 in
theorem ok72 : (targets 72).all (good 72) = true := by rfl
theorem checked (g t : ℕ) (ht : t ∈ targets g) : good g t = true := by
  apply List.all_eq_true.mp _ t ht
  by_cases h1 : g = 1
  · subst g; exact ok1
  by_cases h2 : g = 2
  · subst g; exact ok2
  by_cases h3 : g = 3
  · subst g; exact ok3
  by_cases h4 : g = 4
  · subst g; exact ok4
  by_cases h6 : g = 6
  · subst g; exact ok6
  by_cases h8 : g = 8
  · subst g; exact ok8
  by_cases h9 : g = 9
  · subst g; exact ok9
  by_cases h12 : g = 12
  · subst g; exact ok12
  by_cases h18 : g = 18
  · subst g; exact ok18
  by_cases h24 : g = 24
  · subst g; exact ok24
  by_cases h36 : g = 36
  · subst g; exact ok36
  by_cases h72 : g = 72
  · subst g; exact ok72
  simp [targets] at ht
end LucasFinite

namespace LucasSearch

private theorem fold_start (l : List ℕ) (f : ℕ → ℕ) (z i : ℕ) (hi : z.testBit i = true) :
    (l.foldl (fun v n => v ||| f n) z).testBit i = true := by
  induction l generalizing z with
  | nil => exact hi
  | cons a l ih => exact ih _ (by simp [Nat.testBit_or, hi])

private theorem fold_member (l : List ℕ) (f : ℕ → ℕ) (z i e : ℕ) (he : e ∈ l)
    (hit : (f e).testBit i = true) : (l.foldl (fun v n => v ||| f n) z).testBit i = true := by
  induction l generalizing z with
  | nil => simp at he
  | cons a l ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact fold_start l f _ _ (by simp [Nat.testBit_or,hit])
    · exact ih _ he

private theorem seed_hit (m : ℕ) (e : Fin 30) : (seed m).testBit (10^e.val%m) = true := by
  unfold seed bits
  apply fold_member (List.range 30) (fun i => (1:ℕ) <<< (10^i%m)) 0 (10^e.val%m) e.val (List.mem_range.mpr e.isLt)
  simp [Nat.one_shiftLeft]

private theorem sweep_hit (m d b i : ℕ) (e : Fin 30)
    (hi : (rot m ((9*(d-1)*10^e.val)%m) b).testBit i = true) :
    (sweep m d b).testBit i = true := by
  unfold sweep bits
  exact fold_member (List.range 30) (fun j => rot m ((9*(d-1)*10^j)%m) b) 0 i e.val (List.mem_range.mpr e.isLt) hi

def term (p : ℕ × ℕ) := 9*(p.1-1)*10^(p.2%30)

def total (j : ℕ) (ps : List (ℕ × ℕ)) :=
  (ps.map term).sum + 10^(j%30)

theorem total_cons (j : ℕ) (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    total j (p::ps) = term p + total j ps := by simp [total, Nat.add_assoc]

theorem mask_hit {m : ℕ} (hm : 0 < m) (dv : m ∣ Q) (j : ℕ) (ps : List (ℕ × ℕ)) :
    (mask m (ps.map Prod.fst)).testBit (total j ps % Q % m) = true := by
  rw [Nat.mod_mod_of_dvd _ dv]
  induction ps with
  | nil =>
    rw [show total j [] = 10^(j%30) by simp [total]]
    exact seed_hit m ⟨j%30, Nat.mod_lt _ (by decide)⟩
  | cons p ps ih =>
    rw [total_cons, Nat.add_mod, List.map_cons, mask]
    apply sweep_hit _ _ _ _ ⟨p.2%30, Nat.mod_lt _ (by decide)⟩
    exact rot_hit hm (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) ih

theorem passes (j : ℕ) (ps : List (ℕ × ℕ)) :
    possible (ps.map Prod.fst) (total j ps % Q) = true := by
  unfold possible
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨mask_hit (by decide) (by decide) j ps, mask_hit (by decide) (by decide) j ps⟩,
    mask_hit (by decide) (by decide) j ps⟩, mask_hit (by decide) (by decide) j ps⟩

theorem residual (p : ℕ × ℕ) (y : ℕ) :
    (((term p + y)%Q + Q - 9*(p.1-1)*10^(p.2%30)%Q)%Q) = y%Q := by
  change (((term p + y)%Q + Q - term p % Q)%Q) = y%Q
  have hx : term p % Q < Q := Nat.mod_lt _ (by decide)
  rw [Nat.add_mod (term p) y]
  generalize term p % Q = x at *
  unfold Q at *
  omega

def key (p : ℕ × ℕ) := 30*p.1 + p.2%30

theorem word_mem (n lo : ℕ) (ps : List (ℕ × ℕ))
    (hs : ps.Pairwise fun p q => key p ≤ key q)
    (hd : ∀ p ∈ ps, lo ≤ p.1 ∧ 2 ≤ p.1 ∧ p.1 ≤ 9)
    (hg : (ps.map Prod.fst).prod < 2^(n+1)) :
    ps.map Prod.fst ∈ words n (ps.map Prod.fst).prod lo := by
  induction ps generalizing n lo with
  | nil => cases n <;> simp [words]
  | cons p ps ih =>
    obtain ⟨hl, hp, hu⟩ := hd p (by simp)
    obtain ⟨h0,hs⟩ := List.pairwise_cons.mp hs
    have tail : ∀ q ∈ ps, p.1 ≤ q.1 ∧ 2 ≤ q.1 ∧ q.1 ≤ 9 := by
      intro q hq
      have hk := h0 q hq
      unfold key at hk
      exact ⟨by omega, (hd q (List.mem_cons_of_mem _ hq)).2⟩
    let a := (ps.map Prod.fst).prod
    have ha : 0 < a := by
      apply List.prod_pos
      intro d h
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      have := tail q hq
      omega
    have h2 : 2*a ≤ p.1*a := Nat.mul_le_mul_right _ hp
    change p.1*a < 2^(n+1) at hg
    change p.1 :: ps.map Prod.fst ∈ words n (p.1*a) lo
    cases n with
    | zero => norm_num at hg; omega
    | succ n =>
      rw [pow_succ] at hg
      rw [words, if_neg (by simp; omega)]
      apply List.mem_flatMap.mpr
      refine ⟨p.1, List.mem_range.mpr (by omega), ?_⟩
      rw [if_pos ⟨hl,Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)⟩,
        Nat.mul_div_cancel_left a (by omega : 0 < p.1)]
      exact List.mem_map.mpr ⟨_, ih n p.1 hs tail (by change a < _; omega), rfl⟩

theorem check_misses (j : ℕ) (ps : List (ℕ × ℕ))
    (hs : ps.Pairwise fun p q => key p ≤ key q)
    (lo : ℕ)
    (hl : ∀ p xs, ps = p :: xs → lo ≤ p.2%30)
    (hc : check (ps.map Prod.fst) lo (total j ps%Q) = true) :
    False := by
  induction ps generalizing lo with
  | nil =>
    simp only [total, List.map_nil, List.sum_nil, Nat.zero_add, check] at hc
    have f := List.all_eq_true.mp hc (j%30) (List.mem_range.mpr (by omega))
    simp at f
  | cons p ps ih =>
    have pass := passes j (p :: ps)
    rw [List.map_cons] at pass hc
    rw [check, pass, Bool.not_true, Bool.false_or] at hc
    have f := List.all_eq_true.mp hc (p.2%30) (List.mem_range.mpr (by omega))
    have l := hl p ps rfl
    rw [decide_eq_false (by omega : ¬p.2%30 < lo), Bool.false_or, total_cons, residual] at f
    obtain ⟨h0, hs⟩ := List.pairwise_cons.mp hs
    refine ih hs _ ?_ f
    intro q xs h
    subst ps
    have hq := h0 q (by simp)
    unfold key at hq
    simp only [List.map_cons, List.head?_cons, beq_iff_eq, Option.some.injEq]
    split <;> omega

theorem impossible (g t j : ℕ) (ps : List (ℕ × ℕ)) (hg : g ≤ 144)
    (hp : (ps.map Prod.fst).prod = g) (hd : ∀ d ∈ ps.map Prod.fst, 2 ≤ d ∧ d ≤ 9)
    (ht : t % Q = total j ps % Q)
    (ok : good g t = true) : False := by
  let le := fun p q => decide (key p ≤ key q)
  let xs := ps.mergeSort le
  have perm : xs.Perm ps := List.mergeSort_perm _ _
  have hs : xs.Pairwise (fun p q => key p ≤ key q) := by
    have sorted := List.pairwise_mergeSort (le := le)
      (by intros; simp_all only [le, decide_eq_true_eq]; omega)
      (by intros; simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega) ps
    exact sorted.imp (fun h => of_decide_eq_true h)
  have he : (xs.map Prod.fst).prod = g := (perm.map Prod.fst).prod_eq.trans hp
  have mem : xs.map Prod.fst ∈ words 7 g 2 := by
    rw [← he]
    apply word_mem _ _ xs hs
    · intro p h
      have hh := hd p.1 (List.mem_map.mpr ⟨p,perm.mem_iff.mp h,rfl⟩)
      exact ⟨hh.1, hh⟩
    · rw [he]; norm_num; omega
  have h := List.all_eq_true.mp ok _ mem
  have hx : total j xs = total j ps := congrArg (· + 10^(j%30)) (perm.map term).sum_eq
  have hm : t % Q = total j xs % Q := by rw [hx]; exact ht
  rw [hm] at h
  exact check_misses j xs hs 0 (fun _ _ _ => Nat.zero_le _) h

theorem total_cast (m j : ℕ) (ps : List (ℕ × ℕ)) :
    (total j ps : ZMod m) = 10^(j%30) +
      9*(ps.map (LucasDigitBridge.foldedContribution m 30)).sum := by
  induction ps with
  | nil => simp [total]
  | cons p ps ih =>
    rw [total_cons, Nat.cast_add, ih]
    simp [term, LucasDigitBridge.foldedContribution]
    ring

end LucasSearch

open LucasAssembly
-- Source: proofs/oeis-a117770.lean
theorem OMA.solution : type_of% @OMA.S_oeis_a117769.main := by
  intro k h18 hfib
  by_cases small : OMA.S_oeis_a117769.lucas k < 100000
  · exact A117769Lucas.small_lucas k small h18 hfib
  by_contra hz
  let n := OMA.S_oeis_a117769.lucas k
  let q := 458723083203
  let r := k%150000
  let x := (A117769Lucas.pair A117769Lucas.modulus r).1
  let z := x%100000
  let lo := Nat.digits 10 z
  let hi := (Nat.digits 10 n).drop 5
  let g := (Nat.digits 10 n).prod
  let v := LucasFinite.suffixProd z
  let t := (9*x+100000-9*z)%q
  have hx : n % A117769Lucas.modulus = x := A117769Lucas.lucas_mod_period k
  have hzval : n % 100000 = z := by
    dsimp [z]; rw [← hx, Nat.mod_mod_of_dvd _ (by decide : 100000 ∣ A117769Lucas.modulus)]
  have hzq : (x : ZMod q) = (n : ZMod q) := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
    rw [← hx, Nat.mod_mod_of_dvd _ (by decide : q ∣ A117769Lucas.modulus)]
  have hd : Nat.digits 10 n = lo ++ hi := by
    simpa only [lo,hi,← hzval,show (10:ℕ)^5 = 100000 by decide] using
      LucasDigitBridge.split_at_suffix n 5 hz
  have hlen : lo.length = 5 := by
    dsimp only [lo]; rw [← hzval]
    exact suffix_length (by dsimp [n]; omega) hz
  have hv : lo.prod = v := suffix_prod hlen
  have hvpos : 0 < v := by
    rw [← hv]; apply List.prod_pos
    intro a ha
    apply Nat.pos_of_ne_zero
    rintro rfl
    apply hz
    rw [hd]
    exact List.mem_append_left _ ha
  have hoval : Nat.ofDigits 10 lo = z := Nat.ofDigits_digits _ _
  obtain ⟨hbal, hprod, hdigits⟩ := LucasDigitBridge.decimal_sparse (M := q) (K := 30) hd hz (by decide)
  let ps := LucasDigitBridge.exceptions lo.length hi
  change g = lo.prod * (ps.map Prod.fst).prod at hprod
  rw [hv] at hprod
  have hdvd : v ∣ g := ⟨_,hprod⟩
  have hgoal : (ps.map Prod.fst).prod = g / v := by rw [hprod, Nat.mul_div_cancel_left _ hvpos]
  have htable : t ∈ LucasFinite.targets (g/v) :=
    LucasFinite.coverage r g (Nat.mod_lt _ (by decide)) (A117769Lucas.allowed_product n hz hfib) hvpos hdvd
  have hcast : (t : ZMod q) = 9*(n:ZMod q)+100000-9*(z:ZMod q) := by
    rw [show (t : ZMod q) = 9*(x:ZMod q) + 100000 - 9*(z:ZMod q) from target_cast (Nat.mod_le _ _), hzq]
  have hbase : (10:ZMod q)^(lo.length % 30) = 100000 := by rw [hlen]; decide
  rw [hoval, hbase] at hbal
  have ht : (t:ZMod q) = (LucasSearch.total (lo.length+hi.length) ps : ZMod q) := by
    rw [LucasSearch.total_cast]
    dsimp only [ps]
    rw [hcast, hbal]
    ring
  have hbound : g ≤ 144 := by
    have mem : g ∈ ([1,2,3,5,8,21,144] : List ℕ) := A117769Lucas.allowed_product n hz hfib
    simp at mem
    omega
  exact LucasSearch.impossible (g/v) t (lo.length+hi.length) ps
    ((Nat.div_le_self _ _).trans hbound) hgoal hdigits
    ((ZMod.natCast_eq_natCast_iff' _ _ _).mp ht) (LucasFinite.checked _ _ htable)
