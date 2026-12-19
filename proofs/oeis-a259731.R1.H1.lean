import OMAReductions.R_oeis_a259731_R1
import Mathlib

-- Prime counts by a gcd-with-factorial primality test, chained over blocks;
-- then nth_count gives prime(k*n) for explicit primes x^2+1.

namespace OMA.A259731H1

def T1 : ℕ := 0x32ad5a155c6748ac18b9a580000000

theorem T1_eq : T1 = (32 : ℕ).factorial := by decide +kernel

def T2 : ℕ := 0x8bbcd5a781c11d29028850a902bdc8b681e76ce233d15071aba9f47487d356126665bc2894ff3a95107f1995a7b7e6a159802c823fcf205ee33932deff201f244d55055e9fc6687727eeeb1b768c8f446dcad0161580815d51db61c57f288caf8ad19d4f9e3eedb724c29a57299bde4514d1cdc9c7fa1e0f9a71b1ee11f5b32cc9bcbb84102885f873ab31ae89bfb7eea28bb3e6571b25bf5ed7d1d9347a4b26136b609ac8d695290090f45fe8976a18149bc8a2e1f84323e1455efbd278cfc2682e5993d78a3c3229e183c5806ccafba802ee165714c7ce5ea1c9748da60e805b8d28b1ee6043724880861b4d41a78cf48df9aab4320d12b79ea2f97df073e2847e68ea70c9e32680e6bca6e760685c83ffe58082b18b926d9aafcefc467bb50fdb86f56a5a95fd6f2040404fc575120f5f80c6836d3c0c112bb82ed23c4dc476817fdcca56feaf7f8d1b502692d1ffa0726c4efef463802a187a0d9d901d6a9315c812aef2cb9e1378d5686dbc3d0c467ad01199968b4f5390a83effec62bcb1d08f9d5ca2379d54249c93408e4ffa7a49e8aba564ad2f9ab92bedddd3a055b3c80d245b0dd7acb7b6eea76aaf6be18a00ab29d79a36b95ba0f9f7d67222b27dc028f03d401d657741fdf7f54b30c8071e914e13bc3d87b3d313935214390787c155b1d9cf3e0b5b7847b0be5656c2bac9b18f719bbb405499cea5386907da541102d45be3973e4976656514fe2afd36bbb96625c6bc7566851b359b88255b6a595f2eadae87a881655cddcbf02fff6d371b304b0f83f368bad133cd0da2b0c2406a9ca540eaacabaf147b950a164442082f323c5b690786683f287b2b4b1950b8295a7222f038f16b933cd6b940c70e4486e5fd6a7669d51637629fa44c10d1f2543c7f79ebe709c36c546b269a11f5fcee42215fe9b3c7988ec0000d0de86ae1b50e212e3064b72640d1a147e2fdd2c47746dc800cb31753604107d984b937db82684dbc9b50f16ece1ea21ea754bb2d3a7bc5ecaae119240bf0380d93a5d0e398c12af0e79ec2eee5ce26fc23f04b14cf30710019d282ea9d08d97b6a030ceab6ea90b597d4685b12e0ab31dbddea3b9ed402ad0fbf8aaacc88d4620c9fac5eac11d0ab7130b0b32928bb097073a4d69514ab9d0dadb4a35663cb2229fa01b4f2c6b82000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem T2_eq : T2 = (906 : ℕ).factorial := by decide +kernel

def fp (B T n : ℕ) : Bool :=
  if n ≤ B then decide n.Prime else n.gcd T == 1

theorem fp_spec {B T n : ℕ} (hB : 1 ≤ B) (hT : T = B.factorial) (hn : n < (B + 1) ^ 2) :
    fp B T n = true ↔ n.Prime := by
  by_cases hsmall : n ≤ B
  · simp [fp, hsmall]
  · rw [fp, if_neg hsmall, beq_iff_eq, hT]
    change n.Coprime B.factorial ↔ n.Prime
    constructor
    · intro hcop
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
      intro d hd hds hdiv
      have hroot : n.sqrt < B + 1 := Nat.sqrt_lt.mpr (by simpa [pow_two] using hn)
      have hg : d ∣ n.gcd B.factorial :=
        Nat.dvd_gcd hdiv (Nat.dvd_factorial (by omega) (by omega))
      rw [show n.gcd B.factorial = 1 from hcop] at hg
      have := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hg
      omega
    · intro hp
      exact hp.coprime_factorial_of_lt (by omega)

theorem extendCount {B T lo hi base total : ℕ} (hB : 1 ≤ B) (hT : T = B.factorial) (hle : lo ≤ hi)
    (hhi : hi < (B + 1) ^ 2) (hbase : Nat.count Nat.Prime lo = base)
    (htotal : base + Nat.count (fun k => fp B T (lo + k) = true) (hi - lo) = total) :
    Nat.count Nat.Prime hi = total := by
  have hcount : Nat.count (fun k => (lo + k).Prime) (hi - lo) =
      Nat.count (fun k => fp B T (lo + k) = true) (hi - lo) := by
    apply le_antisymm
    · exact Nat.count_mono_left (fun k hk => (fp_spec hB hT (by omega)).2)
    · exact Nat.count_mono_left (fun k hk => (fp_spec hB hT (by omega)).1)
  calc
    Nat.count Nat.Prime hi = Nat.count Nat.Prime (lo + (hi - lo)) := by
      rw [Nat.add_sub_of_le hle]
    _ = total := by rw [Nat.count_add, hbase, hcount, htotal]

theorem cb2 : Nat.count Nat.Prime 2 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb5 : Nat.count Nat.Prime 5 = 2 :=
  extendCount (by norm_num) T1_eq (by norm_num) (by norm_num) cb2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb17 : Nat.count Nat.Prime 17 = 6 :=
  extendCount (by norm_num) T1_eq (by norm_num) (by norm_num) cb5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb37 : Nat.count Nat.Prime 37 = 11 :=
  extendCount (by norm_num) T1_eq (by norm_num) (by norm_num) cb17 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb101 : Nat.count Nat.Prime 101 = 25 :=
  extendCount (by norm_num) T1_eq (by norm_num) (by norm_num) cb37 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb197 : Nat.count Nat.Prime 197 = 44 :=
  extendCount (by norm_num) T1_eq (by norm_num) (by norm_num) cb101 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb257 : Nat.count Nat.Prime 257 = 54 :=
  extendCount (by norm_num) T1_eq (by norm_num) (by norm_num) cb197 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb677 : Nat.count Nat.Prime 677 = 122 :=
  extendCount (by norm_num) T1_eq (by norm_num) (by norm_num) cb257 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb1024 : Nat.count Nat.Prime 1024 = 172 :=
  extendCount (by norm_num) T1_eq (by norm_num) (by norm_num) cb677 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb1601 : Nat.count Nat.Prime 1601 = 251 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb1024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb4357 : Nat.count Nat.Prime 4357 = 594 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb1601 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb12101 : Nat.count Nat.Prime 12101 = 1447 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb4357 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb13457 : Nat.count Nat.Prime 13457 = 1594 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb12101 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb15877 : Nat.count Nat.Prime 15877 = 1848 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb13457 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb21024 : Nat.count Nat.Prime 21024 = 2366 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb15877 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb22501 : Nat.count Nat.Prime 22501 = 2515 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb21024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb28901 : Nat.count Nat.Prime 28901 = 3145 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb22501 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb32401 : Nat.count Nat.Prime 32401 = 3476 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb28901 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb41024 : Nat.count Nat.Prime 41024 = 4294 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb32401 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb44101 : Nat.count Nat.Prime 44101 = 4589 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb41024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb61024 : Nat.count Nat.Prime 61024 = 6147 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb44101 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb67601 : Nat.count Nat.Prime 67601 = 6735 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb61024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb81024 : Nat.count Nat.Prime 81024 = 7930 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb67601 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb93637 : Nat.count Nat.Prime 93637 = 9041 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb81024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb101024 : Nat.count Nat.Prime 101024 = 9675 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb93637 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb106277 : Nat.count Nat.Prime 106277 = 10127 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb101024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb121024 : Nat.count Nat.Prime 121024 = 11394 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb106277 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb122501 : Nat.count Nat.Prime 122501 = 11522 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb121024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb141024 : Nat.count Nat.Prime 141024 = 13098 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb122501 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb147457 : Nat.count Nat.Prime 147457 = 13631 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb141024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb161024 : Nat.count Nat.Prime 161024 = 14770 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb147457 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb181024 : Nat.count Nat.Prime 181024 = 16416 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb161024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb190097 : Nat.count Nat.Prime 190097 = 17175 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb181024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb201024 : Nat.count Nat.Prime 201024 = 18063 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb190097 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb221024 : Nat.count Nat.Prime 221024 = 19697 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb201024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb241024 : Nat.count Nat.Prime 241024 = 21302 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb221024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb261024 : Nat.count Nat.Prime 261024 = 22917 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb241024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb281024 : Nat.count Nat.Prime 281024 = 24520 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb261024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb301024 : Nat.count Nat.Prime 301024 = 26083 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb281024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb321024 : Nat.count Nat.Prime 321024 = 27689 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb301024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb341024 : Nat.count Nat.Prime 341024 = 29267 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb321024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb361024 : Nat.count Nat.Prime 361024 = 30828 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb341024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb381024 : Nat.count Nat.Prime 381024 = 32375 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb361024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb401024 : Nat.count Nat.Prime 401024 = 33931 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb381024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb417317 : Nat.count Nat.Prime 417317 = 35174 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb401024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb421024 : Nat.count Nat.Prime 421024 = 35467 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb417317 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb441024 : Nat.count Nat.Prime 441024 = 37021 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb421024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb461024 : Nat.count Nat.Prime 461024 = 38538 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb441024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb481024 : Nat.count Nat.Prime 481024 = 40086 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb461024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb501024 : Nat.count Nat.Prime 501024 = 41620 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb481024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb509797 : Nat.count Nat.Prime 509797 = 42275 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb501024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb521024 : Nat.count Nat.Prime 521024 = 43137 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb509797 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb541024 : Nat.count Nat.Prime 541024 = 44647 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb521024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb561024 : Nat.count Nat.Prime 561024 = 46159 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb541024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb581024 : Nat.count Nat.Prime 581024 = 47661 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb561024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb601024 : Nat.count Nat.Prime 601024 = 49175 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb581024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb614657 : Nat.count Nat.Prime 614657 = 50203 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb601024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb621024 : Nat.count Nat.Prime 621024 = 50692 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb614657 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb641024 : Nat.count Nat.Prime 641024 = 52151 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb621024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb661024 : Nat.count Nat.Prime 661024 = 53649 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb641024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb681024 : Nat.count Nat.Prime 681024 = 55141 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb661024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb701024 : Nat.count Nat.Prime 701024 = 56621 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb681024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb721024 : Nat.count Nat.Prime 721024 = 58109 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb701024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb741024 : Nat.count Nat.Prime 741024 = 59601 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb721024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb761024 : Nat.count Nat.Prime 761024 = 61058 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb741024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb781024 : Nat.count Nat.Prime 781024 = 62541 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb761024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb792101 : Nat.count Nat.Prime 792101 = 63363 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb781024 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb801024 : Nat.count Nat.Prime 801024 = 64040 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb792101 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb820837 : Nat.count Nat.Prime 820837 = 65479 :=
  extendCount (by norm_num) T2_eq (by norm_num) (by norm_num) cb801024 (by decide +kernel)

theorem w1 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 1 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 2) (by norm_num)
  rw [cb2] at h
  refine ⟨1, by norm_num, ?_⟩
  rw [show 1 * 1 - 1 = 0 by norm_num, h]
  exact ⟨1, by norm_num⟩

theorem w2 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 2 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 37) (by norm_num)
  rw [cb37] at h
  refine ⟨6, by norm_num, ?_⟩
  rw [show 6 * 2 - 1 = 11 by norm_num, h]
  exact ⟨6, by norm_num⟩

theorem w3 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 3 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 5) (by norm_num)
  rw [cb5] at h
  refine ⟨1, by norm_num, ?_⟩
  rw [show 1 * 3 - 1 = 2 by norm_num, h]
  exact ⟨2, by norm_num⟩

theorem w4 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 4 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 37) (by norm_num)
  rw [cb37] at h
  refine ⟨3, by norm_num, ?_⟩
  rw [show 3 * 4 - 1 = 11 by norm_num, h]
  exact ⟨6, by norm_num⟩

theorem w5 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 5 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 197) (by norm_num)
  rw [cb197] at h
  refine ⟨9, by norm_num, ?_⟩
  rw [show 9 * 5 - 1 = 44 by norm_num, h]
  exact ⟨14, by norm_num⟩

theorem w6 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 6 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 37) (by norm_num)
  rw [cb37] at h
  refine ⟨2, by norm_num, ?_⟩
  rw [show 2 * 6 - 1 = 11 by norm_num, h]
  exact ⟨6, by norm_num⟩

theorem w7 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 7 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 17) (by norm_num)
  rw [cb17] at h
  refine ⟨1, by norm_num, ?_⟩
  rw [show 1 * 7 - 1 = 6 by norm_num, h]
  exact ⟨4, by norm_num⟩

theorem w8 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 8 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 12101) (by norm_num)
  rw [cb12101] at h
  refine ⟨181, by norm_num, ?_⟩
  rw [show 181 * 8 - 1 = 1447 by norm_num, h]
  exact ⟨110, by norm_num⟩

theorem w9 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 9 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 197) (by norm_num)
  rw [cb197] at h
  refine ⟨5, by norm_num, ?_⟩
  rw [show 5 * 9 - 1 = 44 by norm_num, h]
  exact ⟨14, by norm_num⟩

theorem w10 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 10 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 44101) (by norm_num)
  rw [cb44101] at h
  refine ⟨459, by norm_num, ?_⟩
  rw [show 459 * 10 - 1 = 4589 by norm_num, h]
  exact ⟨210, by norm_num⟩

theorem w11 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 11 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 257) (by norm_num)
  rw [cb257] at h
  refine ⟨5, by norm_num, ?_⟩
  rw [show 5 * 11 - 1 = 54 by norm_num, h]
  exact ⟨16, by norm_num⟩

theorem w12 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 12 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 37) (by norm_num)
  rw [cb37] at h
  refine ⟨1, by norm_num, ?_⟩
  rw [show 1 * 12 - 1 = 11 by norm_num, h]
  exact ⟨6, by norm_num⟩

theorem w13 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 13 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 101) (by norm_num)
  rw [cb101] at h
  refine ⟨2, by norm_num, ?_⟩
  rw [show 2 * 13 - 1 = 25 by norm_num, h]
  exact ⟨10, by norm_num⟩

theorem w14 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 14 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1601) (by norm_num)
  rw [cb1601] at h
  refine ⟨18, by norm_num, ?_⟩
  rw [show 18 * 14 - 1 = 251 by norm_num, h]
  exact ⟨40, by norm_num⟩

theorem w15 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 15 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 197) (by norm_num)
  rw [cb197] at h
  refine ⟨3, by norm_num, ?_⟩
  rw [show 3 * 15 - 1 = 44 by norm_num, h]
  exact ⟨14, by norm_num⟩

theorem w16 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 16 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 67601) (by norm_num)
  rw [cb67601] at h
  refine ⟨421, by norm_num, ?_⟩
  rw [show 421 * 16 - 1 = 6735 by norm_num, h]
  exact ⟨260, by norm_num⟩

theorem w17 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 17 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 4357) (by norm_num)
  rw [cb4357] at h
  refine ⟨35, by norm_num, ?_⟩
  rw [show 35 * 17 - 1 = 594 by norm_num, h]
  exact ⟨66, by norm_num⟩

theorem w18 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 18 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1601) (by norm_num)
  rw [cb1601] at h
  refine ⟨14, by norm_num, ?_⟩
  rw [show 14 * 18 - 1 = 251 by norm_num, h]
  exact ⟨40, by norm_num⟩

theorem w19 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 19 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 32401) (by norm_num)
  rw [cb32401] at h
  refine ⟨183, by norm_num, ?_⟩
  rw [show 183 * 19 - 1 = 3476 by norm_num, h]
  exact ⟨180, by norm_num⟩

theorem w20 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 20 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 820837) (by norm_num)
  rw [cb820837] at h
  refine ⟨3274, by norm_num, ?_⟩
  rw [show 3274 * 20 - 1 = 65479 by norm_num, h]
  exact ⟨906, by norm_num⟩

theorem w21 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 21 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1601) (by norm_num)
  rw [cb1601] at h
  refine ⟨12, by norm_num, ?_⟩
  rw [show 12 * 21 - 1 = 251 by norm_num, h]
  exact ⟨40, by norm_num⟩

theorem w22 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 22 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 28901) (by norm_num)
  rw [cb28901] at h
  refine ⟨143, by norm_num, ?_⟩
  rw [show 143 * 22 - 1 = 3145 by norm_num, h]
  exact ⟨170, by norm_num⟩

theorem w23 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 23 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 122501) (by norm_num)
  rw [cb122501] at h
  refine ⟨501, by norm_num, ?_⟩
  rw [show 501 * 23 - 1 = 11522 by norm_num, h]
  exact ⟨350, by norm_num⟩

theorem w24 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 24 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 106277) (by norm_num)
  rw [cb106277] at h
  refine ⟨422, by norm_num, ?_⟩
  rw [show 422 * 24 - 1 = 10127 by norm_num, h]
  exact ⟨326, by norm_num⟩

theorem w25 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 25 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 417317) (by norm_num)
  rw [cb417317] at h
  refine ⟨1407, by norm_num, ?_⟩
  rw [show 1407 * 25 - 1 = 35174 by norm_num, h]
  exact ⟨646, by norm_num⟩

theorem w26 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 26 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 101) (by norm_num)
  rw [cb101] at h
  refine ⟨1, by norm_num, ?_⟩
  rw [show 1 * 26 - 1 = 25 by norm_num, h]
  exact ⟨10, by norm_num⟩

theorem w27 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 27 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 44101) (by norm_num)
  rw [cb44101] at h
  refine ⟨170, by norm_num, ?_⟩
  rw [show 170 * 27 - 1 = 4589 by norm_num, h]
  exact ⟨210, by norm_num⟩

theorem w28 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 28 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1601) (by norm_num)
  rw [cb1601] at h
  refine ⟨9, by norm_num, ?_⟩
  rw [show 9 * 28 - 1 = 251 by norm_num, h]
  exact ⟨40, by norm_num⟩

theorem w29 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 29 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 13457) (by norm_num)
  rw [cb13457] at h
  refine ⟨55, by norm_num, ?_⟩
  rw [show 55 * 29 - 1 = 1594 by norm_num, h]
  exact ⟨116, by norm_num⟩

theorem w30 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 30 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 44101) (by norm_num)
  rw [cb44101] at h
  refine ⟨153, by norm_num, ?_⟩
  rw [show 153 * 30 - 1 = 4589 by norm_num, h]
  exact ⟨210, by norm_num⟩

theorem w31 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 31 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 792101) (by norm_num)
  rw [cb792101] at h
  refine ⟨2044, by norm_num, ?_⟩
  rw [show 2044 * 31 - 1 = 63363 by norm_num, h]
  exact ⟨890, by norm_num⟩

theorem w32 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 32 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 147457) (by norm_num)
  rw [cb147457] at h
  refine ⟨426, by norm_num, ?_⟩
  rw [show 426 * 32 - 1 = 13631 by norm_num, h]
  exact ⟨384, by norm_num⟩

theorem w33 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 33 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 93637) (by norm_num)
  rw [cb93637] at h
  refine ⟨274, by norm_num, ?_⟩
  rw [show 274 * 33 - 1 = 9041 by norm_num, h]
  exact ⟨306, by norm_num⟩

theorem w34 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 34 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 22501) (by norm_num)
  rw [cb22501] at h
  refine ⟨74, by norm_num, ?_⟩
  rw [show 74 * 34 - 1 = 2515 by norm_num, h]
  exact ⟨150, by norm_num⟩

theorem w35 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 35 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 4357) (by norm_num)
  rw [cb4357] at h
  refine ⟨17, by norm_num, ?_⟩
  rw [show 17 * 35 - 1 = 594 by norm_num, h]
  exact ⟨66, by norm_num⟩

theorem w36 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 36 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1601) (by norm_num)
  rw [cb1601] at h
  refine ⟨7, by norm_num, ?_⟩
  rw [show 7 * 36 - 1 = 251 by norm_num, h]
  exact ⟨40, by norm_num⟩

theorem w37 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 37 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 22501) (by norm_num)
  rw [cb22501] at h
  refine ⟨68, by norm_num, ?_⟩
  rw [show 68 * 37 - 1 = 2515 by norm_num, h]
  exact ⟨150, by norm_num⟩

theorem w38 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 38 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 190097) (by norm_num)
  rw [cb190097] at h
  refine ⟨452, by norm_num, ?_⟩
  rw [show 452 * 38 - 1 = 17175 by norm_num, h]
  exact ⟨436, by norm_num⟩

theorem w39 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 39 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 509797) (by norm_num)
  rw [cb509797] at h
  refine ⟨1084, by norm_num, ?_⟩
  rw [show 1084 * 39 - 1 = 42275 by norm_num, h]
  exact ⟨714, by norm_num⟩

theorem w40 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 40 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 820837) (by norm_num)
  rw [cb820837] at h
  refine ⟨1637, by norm_num, ?_⟩
  rw [show 1637 * 40 - 1 = 65479 by norm_num, h]
  exact ⟨906, by norm_num⟩

theorem w41 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 41 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 677) (by norm_num)
  rw [cb677] at h
  refine ⟨3, by norm_num, ?_⟩
  rw [show 3 * 41 - 1 = 122 by norm_num, h]
  exact ⟨26, by norm_num⟩

theorem w42 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 42 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 1601) (by norm_num)
  rw [cb1601] at h
  refine ⟨6, by norm_num, ?_⟩
  rw [show 6 * 42 - 1 = 251 by norm_num, h]
  exact ⟨40, by norm_num⟩

theorem w43 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 43 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 15877) (by norm_num)
  rw [cb15877] at h
  refine ⟨43, by norm_num, ?_⟩
  rw [show 43 * 43 - 1 = 1848 by norm_num, h]
  exact ⟨126, by norm_num⟩

theorem w44 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 44 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 614657) (by norm_num)
  rw [cb614657] at h
  refine ⟨1141, by norm_num, ?_⟩
  rw [show 1141 * 44 - 1 = 50203 by norm_num, h]
  exact ⟨784, by norm_num⟩

theorem w45 : ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * 45 - 1) - 1) := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 197) (by norm_num)
  rw [cb197] at h
  refine ⟨1, by norm_num, ?_⟩
  rw [show 1 * 45 - 1 = 44 by norm_num, h]
  exact ⟨14, by norm_num⟩

end OMA.A259731H1

theorem OMA.solution : OMA.R_oeis_a259731_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact OMA.A259731H1.w1
  · exact OMA.A259731H1.w2
  · exact OMA.A259731H1.w3
  · exact OMA.A259731H1.w4
  · exact OMA.A259731H1.w5
  · exact OMA.A259731H1.w6
  · exact OMA.A259731H1.w7
  · exact OMA.A259731H1.w8
  · exact OMA.A259731H1.w9
  · exact OMA.A259731H1.w10
  · exact OMA.A259731H1.w11
  · exact OMA.A259731H1.w12
  · exact OMA.A259731H1.w13
  · exact OMA.A259731H1.w14
  · exact OMA.A259731H1.w15
  · exact OMA.A259731H1.w16
  · exact OMA.A259731H1.w17
  · exact OMA.A259731H1.w18
  · exact OMA.A259731H1.w19
  · exact OMA.A259731H1.w20
  · exact OMA.A259731H1.w21
  · exact OMA.A259731H1.w22
  · exact OMA.A259731H1.w23
  · exact OMA.A259731H1.w24
  · exact OMA.A259731H1.w25
  · exact OMA.A259731H1.w26
  · exact OMA.A259731H1.w27
  · exact OMA.A259731H1.w28
  · exact OMA.A259731H1.w29
  · exact OMA.A259731H1.w30
  · exact OMA.A259731H1.w31
  · exact OMA.A259731H1.w32
  · exact OMA.A259731H1.w33
  · exact OMA.A259731H1.w34
  · exact OMA.A259731H1.w35
  · exact OMA.A259731H1.w36
  · exact OMA.A259731H1.w37
  · exact OMA.A259731H1.w38
  · exact OMA.A259731H1.w39
  · exact OMA.A259731H1.w40
  · exact OMA.A259731H1.w41
  · exact OMA.A259731H1.w42
  · exact OMA.A259731H1.w43
  · exact OMA.A259731H1.w44
  · exact OMA.A259731H1.w45
