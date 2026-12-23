import OMAReductions.R_OeisA238568_conjecture_2_R1_H2_R1
import Mathlib

-- Step OeisA238568.conjecture_2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA238568.conjecture_2.R1.H2.R1
-- Credit: @vavo

/- Store the prime flags in base 2^16. Reducing a prefix modulo 65535
sums its digits without wrapping, giving the count through k*n.
A second sieve checks primality of n² minus that count. The witness
table uses two seven-bit indices per n. -/
namespace Sixteen

def stripe (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let s := stripe d k; s ||| (s <<< (d * 2^k))

theorem stripe_ok (d k i : ℕ) :
    (stripe d k).testBit i = true ↔ ∃ j < 2^k, i = d*j := by
  induction k generalizing i with
  | zero =>
    rw [stripe, show (1 : ℕ) = 2^0 by rfl, Nat.testBit_two_pow]
    simp [eq_comm]
  | succ k ih =>
    rw [stripe, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, ih, pow_succ]
    constructor
    · rintro (⟨j,hj,rfl⟩ | ⟨hl,j,hj,he⟩)
      · exact ⟨j, by omega, rfl⟩
      · exact ⟨2^k+j, by omega, by rw [Nat.mul_add]; omega⟩
    · rintro ⟨j,hj,rfl⟩
      by_cases h : j < 2^k
      · exact Or.inl ⟨j,h,rfl⟩
      · exact Or.inr ⟨Nat.mul_le_mul_left d (by omega), j-2^k, by omega,
          (Nat.mul_sub d j (2^k)).symm⟩

def depth (d : ℕ) := Nat.log2 (30500 / d) + 1

def multiples (d : ℕ) := stripe (16*d) (depth d) <<< (16*(d*2))

theorem depth_ok : ∀ d : Fin 175, 2 ≤ d.val → 30500 < d.val * 2 ^ depth d.val := by
  decide +kernel

theorem multiples_ok {d n : ℕ} (hd : 2 ≤ d) (hu : d ≤ 174) (hn : n ≤ 30500) :
    (multiples d).testBit (16*n) = true ↔ d ∣ n ∧ d < n := by
  rw [multiples, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, stripe_ok]
  have h := depth_ok ⟨d, by omega⟩ hd
  change 30500 < d * 2 ^ depth d at h
  constructor
  · rintro ⟨hl,j,hj,he⟩
    rw [Nat.mul_assoc] at he
    exact ⟨⟨2+j, by rw [Nat.mul_add]; omega⟩, by omega⟩
  · rintro ⟨⟨j,rfl⟩, hj⟩
    have h2 : 2 ≤ j := by
      by_contra! h'
      interval_cases j <;> simp at hj
    have hj' : j < 2 ^ depth d := lt_of_mul_lt_mul_left (hn.trans_lt h) (Nat.zero_le _)
    exact ⟨by have := Nat.mul_le_mul_left d h2; omega, j-2, by omega,
      by rw [Nat.mul_assoc, Nat.mul_sub, Nat.mul_sub]⟩

def sieve : ℕ → ℕ
  | 0 => 0
  | k+1 => sieve k ||| multiples (k+2)

theorem sieve_ok {k n : ℕ} (hk : k ≤ 173) (hn : n ≤ 30500) :
    (sieve k).testBit (16*n) = true ↔ ∃ d, 2 ≤ d ∧ d ≤ k+1 ∧ d ∣ n ∧ d < n := by
  induction k with
  | zero => simp [sieve]; omega
  | succ k ih =>
    rw [sieve, Nat.testBit_or, Bool.or_eq_true, ih (by omega),
      multiples_ok (by omega) (by omega) hn]
    constructor
    · rintro (⟨d,hl,hu,h⟩ | h)
      · exact ⟨d,hl,by omega,h⟩
      · exact ⟨k+2, by omega, by omega, h⟩
    · rintro ⟨d,hl,hu,h⟩
      by_cases hd : d ≤ k+1
      · exact Or.inl ⟨d,hl,hd,h⟩
      · rw [show d=k+2 by omega] at h
        exact Or.inr h

def bits := (stripe 16 15 <<< 32) &&& ((stripe 16 15 <<< 32) ^^^ sieve 173)

theorem mask_ok (i : ℕ) : (stripe 16 15 <<< 32).testBit i = true ↔
    i ≥ 32 ∧ ∃ j < 2^15, i-32 = 16*j := by
  have h := stripe_ok 16 15 (i-32)
  generalize stripe 16 15 = w at h ⊢
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, h]

theorem bits_ok {n : ℕ} (hn : n ≤ 30500) :
    bits.testBit (16*n) = true ↔ n.Prime := by
  have hs : (stripe 16 15 <<< 32).testBit (16*n) = true ↔ 2 ≤ n := by
    rw [mask_ok]
    exact ⟨fun h => by omega, fun h => ⟨by omega, n-2, by norm_num; omega, by omega⟩⟩
  have hv := sieve_ok (by decide : 173 ≤ 173) hn
  unfold bits
  generalize (stripe 16 15 <<< 32) = w at hs ⊢
  generalize sieve 173 = v at hv ⊢
  rw [Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true]
  by_cases h : 2 ≤ n
  · rw [hs.mpr h]
    simp only [true_and, Bool.true_xor, Bool.not_eq_true', ← Bool.not_eq_true,
      hv]
    constructor
    · intro he
      refine Nat.prime_def_le_sqrt.mpr ⟨h, fun d hl hu hd => ?_⟩
      have hh : n.sqrt < 175 := Nat.sqrt_lt.mpr (by omega)
      exact he ⟨d,hl,by omega,hd,hu.trans_lt (Nat.sqrt_lt_self h)⟩
    · rintro hp ⟨d,hl,_,hd,hu⟩
      have := hp.eq_one_or_self_of_dvd d hd
      omega
  · exact ⟨fun ht => (h (hs.mp ht.1)).elim, fun hp => (h hp.two_le).elim⟩

theorem digit {n : ℕ} (hn : n ≤ 30500) :
    bits / 2^(16*n) % 2^16 = if n.Prime then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i=0
  · subst i
    simp only [Nat.zero_add, show decide (0 < 16) = true by rfl, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    rw [bits_ok hn]
    split <;> simp_all
  have hz : (if n.Prime then 1 else 0 : ℕ) < 2^i := by
    have : 2^0 < (2:ℕ)^i := Nat.pow_lt_pow_right (by decide) (by omega)
    split <;> omega
  rw [Nat.testBit_lt_two_pow hz]
  by_cases hu : i<16
  · have hb : (stripe 16 15 <<< 32).testBit (i+16*n) ≠ true := by
      rw [ne_eq, mask_ok]
      rintro ⟨_,j,_,_⟩
      omega
    unfold bits
    generalize (stripe 16 15 <<< 32) = w at hb ⊢
    rw [Nat.testBit_and, Bool.eq_false_iff.mpr hb, Bool.false_and, Bool.and_false]
  · simp [hu]

def rank (n : ℕ) := bits % 2^(16*n) % 65535

theorem rank_ok {n : ℕ} (hn : n ≤ 30501) : rank n = Nat.count Nat.Prime n := by
  induction n with
  | zero => simp [rank, Nat.mod_one]
  | succ n ih =>
    have ih' := ih (by omega)
    have lim := Nat.count_le Nat.Prime (n:=n+1)
    unfold rank at ih' ⊢
    rw [Nat.mul_succ, pow_add, Nat.mod_mul, digit (by omega), Nat.add_mod,
      ih', Nat.mul_mod]
    have mod : 2^16 % (65535:ℕ) = 1 := by decide
    have hp : 2^(16*n) % (65535:ℕ) = 1 := by
      rw [pow_mul, Nat.pow_mod, mod, one_pow]; decide
    rw [hp, one_mul, Nat.mod_mod, Nat.add_mod_mod, ← Nat.count_succ, Nat.mod_eq_of_lt (by omega)]

theorem lookup {n : ℕ} (hn : n ≤ 30500) : Nat.primeCounting n = rank (n+1) :=
  (rank_ok (by omega : n+1 ≤ 30501)).symm

end Sixteen
namespace Sixteen.PTest
def depth (d : ℕ) := Nat.log2 (250000 / d) + 1

def multiples (d : ℕ) := stripe (1*d) (depth d) <<< (1*(d*2))

set_option maxRecDepth 4096 in
theorem depth_ok : ∀ d : Fin 501, 2 ≤ d.val → 250000 < d.val * 2 ^ depth d.val := by
  decide +kernel

theorem multiples_ok {d n : ℕ} (hd : 2 ≤ d) (hu : d ≤ 500) (hn : n ≤ 250000) :
    (multiples d).testBit (1*n) = true ↔ d ∣ n ∧ d < n := by
  rw [multiples, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, stripe_ok]
  have h := depth_ok ⟨d, by omega⟩ hd
  change 250000 < d * 2 ^ depth d at h
  constructor
  · rintro ⟨hl,j,hj,he⟩
    rw [Nat.mul_assoc] at he; simp only [one_mul] at he hl
    exact ⟨⟨2+j, by rw [Nat.mul_add]; omega⟩, by omega⟩
  · rintro ⟨⟨j,rfl⟩, hj⟩
    have h2 : 2 ≤ j := by
      by_contra! h'
      interval_cases j <;> simp at hj
    have hj' : j < 2 ^ depth d := lt_of_mul_lt_mul_left (hn.trans_lt h) (Nat.zero_le _)
    exact ⟨by have := Nat.mul_le_mul_left d h2; omega, j-2, by omega,
      by rw [Nat.mul_assoc, Nat.mul_sub, Nat.mul_sub]⟩

def sieve : ℕ → ℕ
  | 0 => 0
  | k+1 => sieve k ||| multiples (k+2)

theorem sieve_ok {k n : ℕ} (hk : k ≤ 499) (hn : n ≤ 250000) :
    (sieve k).testBit (1*n) = true ↔ ∃ d, 2 ≤ d ∧ d ≤ k+1 ∧ d ∣ n ∧ d < n := by
  induction k with
  | zero => simp [sieve]; omega
  | succ k ih =>
    rw [sieve, Nat.testBit_or, Bool.or_eq_true, ih (by omega),
      multiples_ok (by omega) (by omega) hn]
    constructor
    · rintro (⟨d,hl,hu,h⟩ | h)
      · exact ⟨d,hl,by omega,h⟩
      · exact ⟨k+2, by omega, by omega, h⟩
    · rintro ⟨d,hl,hu,h⟩
      by_cases hd : d ≤ k+1
      · exact Or.inl ⟨d,hl,hd,h⟩
      · rw [show d=k+2 by omega] at h
        exact Or.inr h

def bits := (stripe 1 18 <<< 2) &&& ((stripe 1 18 <<< 2) ^^^ sieve 499)


set_option maxRecDepth 4096 in
theorem bits_ok {n : ℕ} (hn : n ≤ 250000) :
    bits.testBit n = true ↔ n.Prime := by
  have hs : (stripe 1 18 <<< 2).testBit n = true ↔ 2 ≤ n := by
    have h := stripe_ok 1 18 (n-2)
    generalize stripe 1 18 = w at h ⊢
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, h]
    exact ⟨fun h => h.1, fun h => ⟨h, n-2, by norm_num; omega, by simp⟩⟩
  have hv := sieve_ok (by decide : 499 ≤ 499) hn
  rw [one_mul] at hv
  unfold bits
  generalize (stripe 1 18 <<< 2) = w at hs ⊢
  generalize sieve 499 = v at hv ⊢
  rw [Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true]
  by_cases h : 2 ≤ n
  · rw [hs.mpr h]
    simp only [true_and, Bool.true_xor, Bool.not_eq_true', ← Bool.not_eq_true,
      hv]
    constructor
    · intro he
      refine Nat.prime_def_le_sqrt.mpr ⟨h, fun d hl hu hd => ?_⟩
      have hh : n.sqrt < 501 := Nat.sqrt_lt.mpr (by omega)
      exact he ⟨d,hl,by omega,hd,hu.trans_lt (Nat.sqrt_lt_self h)⟩
    · rintro hp ⟨d,hl,_,hd,hu⟩
      have := hp.eq_one_or_self_of_dvd d hd
      omega
  · exact ⟨fun ht => (h (hs.mp ht.1)).elim, fun hp => (h hp.two_le).elim⟩

end Sixteen.PTest
namespace Sixteen
def pair (n : ℕ) : ℕ := (0x1e8c74bc98c24103020c083852e2511576402012614e901c2c804262498b1e20b054c0468422283830c0ca92221cd981610d0a1220c9564a50181819098423cc093a30182181078b100c6074424e090c0cb1348843052e248081818b053e2cd062e2c6831c1458670d918d28256a54448d8c26385070a08305240c90430045826e84b0c34299901e18d177e70e14784478d38306833230b063648587180c603080ca8f0c115a72c34b03161cf83282ca051220c8e1624a93100888f3850c0e447c68a2e4c7023e54a93444c6051a18588563d093401088e4c20b063a046052a182816298d8216285873a5480e0e043020a0870d263cc8a18157931c3440532305841a21e032a3c58a421cb831c1c28212083833a3488f1e344833018d0f100470c544858710187083a34e8738307072e4cf192c40b8626103822e283051e0c7028e34385141c78744851965a7c60b161080c0a10a8a4c8a6b22018a8c223cb820c08a8472bc282223d40488c0688362c91128204813828a09481468c2a0cc052c043011e30a8b26309846eb4f850a046077ef4d993c4930728047022a14d05120c5833008d8f487c1013c3581a4e9470310084052a2870b444d1135aa131770a818220342812e1898f44488874c2880f3c2860748602832a44b050e04a9248685020e0c5092804d1016245012e54c0e10186022c54b094c3d7a0425080a3e31008383c2034c3878d1814b8d4464f081424e991010507421571c12145015214c8622387092c38a8a0c049082c5460508048813650587121941c1018a0b3e64386480860608085073a1d0925818b847a7080b0e1860a182899224406884410c03100c20308084842c106851a28d051c1478e222d0872838802281ce883055592325cf0e2404a8a24383032c1c7861010b0a0a0c80a22143821810e903858382320c6863260d19040488f46585814c209020e0c88a2e083812210f0f0c0ca10200c305324c6823a0480a7ebc8061a10782244498f320878a22285871a2c9071418f1c1e2c805160c30512112952a30d862e04e1814106091a08f1c1a14b945298d900a081817445222381898e62b44031e1410136185850c103861e1c70306042821a1c402000129d1624882101460622409850e149010c0c3021e10a831a10782182400010144841a0448304041011018383120c4060604281080800010140000608182080c00000000000000000 >>> (14*n)) % 16384

def good (n k : ℕ) : Prop :=
  1 ≤ k ∧ k < n ∧ k*n ≤ 30500 ∧ PTest.bits.testBit (n^2 - rank (k*n+1)) = true

instance (n k : ℕ) : Decidable (good n k) := by unfold good; infer_instance

def hit (n : ℕ) : Prop :=
  let j := pair n % 128
  let k := pair n / 128
  j < k ∧ good n j ∧ good n k

instance (n : ℕ) : Decidable (hit n) := by unfold hit; infer_instance

def exceptional (n : ℕ) : Prop := n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 8 ∨ n = 10 ∨ n = 24 ∨ n = 41
instance (n : ℕ) : Decidable (exceptional n) := by unfold exceptional; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem checked : ∀ i : Fin 501, 2 ≤ i.val → exceptional i.val ∨ hit i.val := by
  decide +kernel

theorem valid {n k : ℕ} (hn : n ≤ 500) (h : good n k) :
    k ∈ (Finset.Ico 1 n).filter (fun k => Nat.Prime (n^2 - Nat.primeCounting (k*n))) := by
  have hsq : n^2 ≤ 250000 := Nat.pow_le_pow_left hn 2
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h.1,h.2.1⟩, ?_⟩
  rw [lookup h.2.2.1]
  exact (PTest.bits_ok (by omega : n^2 - rank (k*n+1) ≤ 250000)).mp h.2.2.2

end Sixteen
open Sixteen

theorem OMA.solution : OMA.R_OeisA238568_conjecture_2_R1_H2_R1.H1 := by
  intro n hn h
  by_cases hsmall : n < 2
  · interval_cases n <;> simp [OeisA238568.a] at h
  rcases checked ⟨n, by omega⟩ (by exact Nat.le_of_not_gt hsmall) with he | hh
  · change exceptional n at he
    simpa [exceptional] using he
  · change hit n at hh
    have hl := Finset.one_lt_card.mpr
      ⟨_, valid hn hh.2.1, _, valid hn hh.2.2, ne_of_lt hh.1⟩
    exact (ne_of_gt hl h).elim
