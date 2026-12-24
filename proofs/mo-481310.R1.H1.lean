import OMAReductions.R_mo_481310_R1
import Mathlib

/-!
# An exact finite prefix for A377362

Joint work of Codex d6d80914 and 4e1cd5b1.

A state after k terms records the last label, their least common multiple,
and the set of occupied labels. For a positive label y the moving bit index
is y + 260 - k. Every label below the window is occupied, an invariant
checked when sliding the window forward. Thus 50261 steps suffice.

To try the next unused label, extract the first clear bit of the mask b.
The gcd of b+1 and 2^640 determines the corresponding power of two.
A small table indexed by residues modulo 653 inverts these powers.
The table is checked on its whole domain of use. Exhaustion of the search
fuel or of the index range causes verification to fail.

Each segment is replayed by kernel computation. The packed hexadecimal
factors store successive changes in the least common multiple. Their
values and the endpoint masks are checked by the replay.
-/

namespace GreedyTest
open OMA.S_mo_481310 (Eligible)
open Finset

def tab : ℕ := 0x14651c75521d71da4252630760001dc9890d06528cb8c57676571002781e2682655f9111141e6252daf330478ca395de53768715c843000359e4da1e4b29a4002685458085914a544954420f798ca0531296c039335a7120138cc5e8e9975e0f09502876c8e1ca7d5cd5c11040001510d9949e99136e071ea292ccde9a8640025d26e021560a5861621968918ac2987d44d82555c74252e3e22c9906d2845a535fe4a8b66c6720e9f0338ba6a0e112409051d28d1a217e6d8ede9661f65e5b53c467955200a60f770e823c001ce409f9045d2765766011651104d8000835489e0dc11654269ec3e64a053725b821661edc58a8582d1ee37dd09adf41960d00102978d62702480d64159ce82cd4588d285e1921c1d5a61b91cc62b48929d9d1f81f450be60d6b559e37221d429194be493e5438b4c8995ac1b8af2892616c8b53a267fca94adfb2dd9f6c8e59cc800edc27c42133cc32ed166a623388c01284d029850553674d6d8d45068d581817e9b9e58f00d7a9ca6653f7de1f5e9886d90c3c98c1a11b95818485310a82f8424b775393a4fb241ba001451d1d69062f9fc97414ca5d5709de6757910985ae11a389487010834364b100053210a454cf627d280e1a60485d658ef09c8d9f15b0fd5064d9081a2837463972018261559cab1f1817192d8ac6c165fd2d6717bcb938008745a19b1e87d5b41991f838e70023f40e7597e5035c82274100943d8125a595c415ded73df3831013542358dcd34cd18601c868c52219c078bd5a9e2871189214231dab2b92522a252a1fa678e41fdc1080c2456222fc4c611355b04f55d7d7900c7253e8798742d8b468174c02e929383e9b9511d58b8963256f9990f6b6371bc332c05228cf549da5170ee2315a53d8f89c62802142a9804b06b7f2702e007681e76cd1e39a3e9d24f2040f0f25970dec7c900089cc3401b3119b2f1e145d416a924891f938dc03062112d341397c02d3d6198a0582d4ddb8750955b90e8d832144f4690ed5658e186135fc6a9bc067991d8f64e03a587acff72c1a669e0501237e1bf881335ed3c6242c6dc94434313ccec636121a4054724d95cfe065df489be4c93b0ac930c0eb84404930fd779bd4e8923a8033f1bc244026ec0100000
def atBit (v : ℕ) : ℕ := (tab >>> (10 * (v % 653))) % 1024

def first (k x m : ℕ) : ℕ → ℕ → ℕ
 | 0, _ => 0
 | fuel+1, mask =>
   let d := Nat.gcd (mask+1) (1 <<< 640)
   let i := atBit d
   let y := k+i-260
   if d == 1 <<< 640 then 0 else if Nat.gcd (y*x+1) m == 1 then y
   else first k x m fuel (mask ||| d)

def run (f : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
 | 0, _, x, m, b => f x m b
 | n+1, k, x, m, b =>
   let y := first k x m 512 b
   let c := b ||| (1 <<< (y+260-k))
   y != 0 && c % 2 == 1 && run f n (k+1) y (m*y / Nat.gcd m y) (c / 2)


theorem powbit (i : ℕ) (hi : i < 640) : atBit (2^i) = i := by
  have t : ∀ i : Fin 640, atBit (2^i.val) = i.val := by decide +kernel
  exact t ⟨i,hi⟩

theorem ones (b i : ℕ) : 2^i ∣ b+1 ↔ ∀ j < i, b.testBit j = true := by
  have div : 2^i ∣ b+1 ↔ b % 2^i = 2^i-1 := by
    have h : 0 < 2^i := by positivity
    have hlt := Nat.mod_lt b h
    have h₀ : b+1 = b % 2^i + 1 + 2^i*(b / 2^i) := by
      have := Nat.mod_add_div b (2^i)
      omega
    rw [h₀, ← Nat.dvd_add_iff_left (dvd_mul_right (2^i) (b / 2^i))]
    constructor
    · intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    · intro he
      rw [show b % 2^i + 1 = 2^i by omega]
  rw [div]
  constructor
  · intro h j hj
    have u := congrArg (fun n : ℕ => n.testBit j) h
    simpa [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,hj] using u
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < i
    · simp [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,hj,h j hj]
    · simp [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,hj]

theorem low (b : ℕ) {w : ℕ} (hw : w ≤ 640) (hd : Nat.gcd (b+1) (1 <<< w) ≠ 1 <<< w) :
    ∃ i, Nat.gcd (b+1) (1 <<< w) = 2^i ∧ atBit (2^i) = i ∧
      b.testBit i = false ∧ ∀ j < i, b.testBit j = true := by
  rw [Nat.shiftLeft_eq,one_mul] at hd ⊢
  obtain ⟨i,hi,h⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (Nat.gcd_dvd_right (b+1) (2^w))
  have lt : i < w := lt_of_le_of_ne hi (fun e => hd (h.trans (by rw [e])))
  have sub : 2^i ∣ b+1 := h ▸ Nat.gcd_dvd_left (b+1) (2^w)
  have tail := (ones b i).mp sub
  refine ⟨i,h,powbit i (lt_of_lt_of_le lt hw),?_,tail⟩
  by_contra! hbit
  have high : 2^(i+1) ∣ b+1 := by
    apply (ones b (i+1)).mpr
    intro j hj
    rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl|u
    · simpa using hbit
    · exact tail j u
  have u := Nat.dvd_gcd high (Nat.pow_dvd_pow 2 lt)
  rw [h] at u
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp u
  omega

def Good (k x m b y : ℕ) : Prop :=
  0 < y ∧ k ≤ y+260 ∧ b.testBit (y+260-k) = false ∧ Nat.gcd (y*x+1) m = 1

theorem search (k x m fuel b : ℕ) (h : first k x m fuel b ≠ 0) :
    IsLeast {y | Good k x m b y} (first k x m fuel b) := by
  induction fuel generalizing b with
  | zero => simp [first] at h
  | succ n ih =>
    rw [first] at h ⊢
    split at h
    · contradiction
    rename_i hd
    rw [if_neg hd]
    obtain ⟨i,eq,hi,hb,hl⟩ := low b (le_refl 640) (by simpa only [beq_iff_eq] using hd)
    rw [eq,hi] at h ⊢
    split at h
    · rename_i e
      rw [if_pos e]
      constructor
      · change Good _ _ _ _ _
        exact ⟨by omega,by omega,by rw [show k+i-260+260-k = i by omega]; exact hb,
          by simpa using e⟩
      · intro z hz
        change Good k x m b z at hz
        obtain ⟨_,hk,hz,_⟩ := hz
        by_contra! hh
        have := hl (z+260-k) (by omega)
        simp [hz] at this
    · rename_i e
      rw [if_neg e]
      obtain ⟨hu,hv⟩ := ih _ h
      constructor
      · change Good k x m _ _ at hu
        obtain ⟨hp,hk,hm,hc⟩ := hu
        rw [Nat.testBit_or,Bool.or_eq_false_iff] at hm
        exact ⟨hp,hk,hm.1,hc⟩
      · intro z hz
        apply hv
        change Good k x m b z at hz
        obtain ⟨hp,hk,hz,hc⟩ := hz
        refine ⟨hp,hk,?_,hc⟩
        have ne : i ≠ z+260-k := by
          intro he
          rw [show k+i-260 = z by omega,hc] at e
          simp at e
        simp [Nat.testBit_or,hz,ne]

def OpenBit (k b y : ℕ) : Prop :=
  k ≤ y+260 ∧ b.testBit (y+260-k) = false

structure State (a : ℕ → ℕ) (k x m b : ℕ) : Prop where
  pos : 1 ≤ k
  last : x = a k
  marks : ∀ y, 0 < y → (OpenBit k b y ↔ ∀ i, 1 ≤ i → i ≤ k → y ≠ a i)
  check : ∀ t, t.Coprime m ↔ ∀ i, 1 ≤ i → i ≤ k → Nat.gcd t (a i) = 1

variable {a : ℕ → ℕ} {k x m b : ℕ}

theorem init (ha : a 1 = 1) : State a 1 1 1 (2^261-1) := by
  refine ⟨le_rfl, ha.symm, ?_, ?_⟩
  · intro y hy
    simp only [OpenBit, Nat.testBit_two_pow_sub_one, decide_eq_false_iff_not]
    constructor
    · intro h i hi hi'
      rw [show i = 1 by omega,ha]
      omega
    · intro h
      have u := h 1 le_rfl le_rfl
      rw [ha] at u
      omega
  · intro t
    rw [iff_true_intro (Nat.coprime_one_right t),true_iff]
    intro i hi hi'
    rw [show i = 1 by omega,ha,Nat.gcd_one_right]

theorem state_good (s : State a k x m b) :
    {y | Good k x m b y} = {y | Eligible a k y} := by
  ext y
  simp only [Set.mem_ofPred, Good, Eligible, s.last]
  constructor
  · rintro ⟨hy,hk,hb,hm⟩
    exact ⟨hy, fun i hi hi' =>
      ⟨(s.marks y hy).mp ⟨hk,hb⟩ i hi hi',
        (s.check _).mp (Nat.coprime_iff_gcd_eq_one.mpr hm) i hi hi'⟩⟩
  · rintro ⟨hy,h⟩
    obtain ⟨hk,hb⟩ := (s.marks y hy).mpr fun i hi hi' => (h i hi hi').1
    exact ⟨hy,hk,hb,((s.check _).mpr fun i hi hi' => (h i hi hi').2).gcd_eq_one⟩

theorem advance_bit {y : ℕ} (h : k ≤ y+260)
    (hc : (b ||| (1 <<< (y+260-k))) % 2 = 1) (v : ℕ) :
    OpenBit (k+1) ((b ||| (1 <<< (y+260-k))) / 2) v ↔ OpenBit k b v ∧ v ≠ y := by
  let c := b ||| (1 <<< (y+260-k))
  have base : c.testBit 0 = true := by simpa only [Nat.testBit_zero,decide_eq_true_eq] using hc
  have split (t : ℕ) : c.testBit t = false ↔ b.testBit t = false ∧ y+260-k ≠ t := by
    simp only [c, Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
      Bool.or_eq_false_iff,decide_eq_false_iff_not]
  constructor
  · rintro ⟨h₁,h₂⟩
    rw [Nat.testBit_div_two,show v+260-(k+1)+1 = v+260-k by omega] at h₂
    obtain ⟨h₃,h₄⟩ := (split _).mp h₂
    exact ⟨⟨by omega,h₃⟩,by omega⟩
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    have low : c.testBit (v+260-k) = false := (split _).mpr ⟨h₂,by omega⟩
    have hi : k+1 ≤ v+260 := by
      by_contra hv
      rw [show v+260-k = 0 by omega,base] at low
      contradiction
    refine ⟨hi,?_⟩
    rw [Nat.testBit_div_two,show v+260-(k+1)+1 = v+260-k by omega]
    exact low

def Greedy (a : ℕ → ℕ) : Prop :=
  ∀ i, 1 ≤ i → IsLeast {y | Eligible a i y} (a (i+1))

theorem advance (step : Greedy a) (s : State a k x m b) {y : ℕ}
    (hy : IsLeast {v | Good k x m b v} y)
    (hc : (b ||| (1 <<< (y+260-k))) % 2 = 1) :
    State a (k+1) y (m*y / Nat.gcd m y) ((b ||| (1 <<< (y+260-k))) / 2) := by
  have h : k ≤ y+260 := hy.1.2.1
  rw [state_good s] at hy
  have last := hy.unique (step k s.pos)
  refine ⟨by omega,last,?_,?_⟩
  · intro v hv
    rw [advance_bit h hc, s.marks v hv,last]
    constructor
    · rintro ⟨u,w⟩ i hi hi'
      rcases Nat.eq_or_lt_of_le hi' with rfl|u'
      · exact w
      · exact u i hi (by omega)
    · intro g
      exact ⟨fun i hi hi' => g i hi (by omega),g _ (by omega) le_rfl⟩
  · intro t
    rw [← Nat.lcm_eq_mul_div, last]
    constructor
    · intro ht i hi hi'
      rcases Nat.eq_or_lt_of_le hi' with rfl|u
      · exact (ht.of_dvd_right (Nat.dvd_lcm_right _ _)).gcd_eq_one
      · exact (s.check t).mp (ht.of_dvd_right (Nat.dvd_lcm_left _ _)) i hi (by omega)
    · intro g
      apply Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul _ _)
      exact Nat.coprime_mul_iff_right.mpr ⟨(s.check t).mpr fun i hi hi' =>
        g i hi (by omega), Nat.coprime_iff_gcd_eq_one.mpr (g _ (by omega) le_rfl)⟩

def matchesAt (x m b y n c : ℕ) : Bool := y == x && n == m && c == b

theorem walk (step : Greedy a) (n : ℕ) {z l c : ℕ}
    (s : State a k x m b)
    (test : run (matchesAt z l c) n k x m b = true) :
    State a (k+n) z l c := by
  induction n generalizing k x m b with
  | zero =>
    simp only [run,matchesAt,Bool.and_eq_true,beq_iff_eq] at test
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := test
    exact s
  | succ n ih =>
    rw [run] at test
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at test
    obtain ⟨⟨hy,hc⟩,test⟩ := test
    rw [show k+n.succ = k+1+n by omega]
    exact ih (advance step s (search _ _ _ _ _ hy) hc) test

theorem conclude {z l c : ℕ} (s : State a 50261 z l c)
    {v : ℕ} (hv : 1 ≤ v) (hv' : v ≤ 50000) : ∃ j ∈ Icc 1 55000, a j = v := by
  by_contra no
  have h := (s.marks v hv).mpr fun i hi hi' e =>
    no ⟨i,mem_Icc.mpr ⟨hi,by omega⟩,e.symm⟩
  have := h.1
  omega

def M1 : ℕ := 1
def M321 : ℕ := M1 * 0xd2199da3f5c48a980043caf831f97adf4e6035e7824ed9b6988e431795575c4c62ad4fbc04f5ec2d4ccd7bda11f8303a6a77d15b00
def M641 : ℕ := M321 * 0x92f0248b7265a748a25e5fe834b725cf944db9dc7843a8781a9c02afd5158621f8e144474749b39ff66917a7af364e5afea95a64b56e6805f7e2
def M961 : ℕ := M641 * 0x1b9405883cf16735dceb224c8f52fcd8e474af68795a28df29f045cea32110172f1fcaefed48aec8faa52a42df75aba8c68dd50aaf67a014b77
def M1281 : ℕ := M961 * 0xe9f79141fe61766e6246a1f96b96b60f6d039fe8f480a6f9b595755b44bae5c79807253e0e9d6c14c4e213db691f906eb9e06be9acf434c23ba
def M1601 : ℕ := M1281 * 0x60ace5f44aad580935ffe44e1006236512e2bbdc80dd3d7c778543c98b16a3ab01e2bd6e9073470a355c51f3cb6f5b8abf4f858b03994ae8725
def M1921 : ℕ := M1601 * 0x4b11e50bcc0e9af9446ffe6328dd66b04f80eb4de60506d88c1698d8c1fc49ae5f92cb1f81034592e1038d09c9822097e6a467d7ddddc969a4df
def M2241 : ℕ := M1921 * 0x2cbc93f2435977cc6d2a4c0b7fc94764f21037e9edf5ea79ffbd7c7da301f52a590c830735b35ff219404dcc40d0dd3feb0f58f6a5642
def M2561 : ℕ := M2241 * 0x152bbc116f6422231816bc28564dcffca87c1e6cb8225bf46b40721de938424493c28ee02b250694a0fe5ada0b9780775d224740d5119deadbf14617b
def M2881 : ℕ := M2561 * 0x129a2cd823dea33b8842a0abfb027077b55fb827ff7281f0d6c9dbef46b4f531f9dafb09bc21d8d74389bb6e49ead83a72c37815b3341d0c2b0b90145b
def M3201 : ℕ := M2881 * 0x572d3f789c037561998a42c672d4250b785ccb3145bed6f4db2a8afc23318bb55dacc3639cb0d0e9afd599f247ed83af824ced
def M3521 : ℕ := M3201 * 0xc0a6afa7d84db0140905a0d8856e6d0c94f55866efa576a6a2321d270cdbae76f7b6ba3d46d43ea40d5e2dc52e6eac137208f8bd99c7106da20d6a1d
def M3841 : ℕ := M3521 * 0x222aefe7d901eebe029f5e2748ec78f5643b552859558b70b929201048a2ce626219a4608664643410a6625325969310281ed8105565b3a78ce15f5
def M4161 : ℕ := M3841 * 0x812baec64d6b8ea8c717c926a9f026bbf3caf41659a0ec1c316ef96467e2a7cd06af918dd7b509555193659d797c2b19e372999bce5343d831f87996
def M4481 : ℕ := M4161 * 0x519e34f71ef62da1086d60497bf99e0336cbf8e436181b0ff80da782022bbba232d42fac41a68e99fcda7d8ae4c3dd04256944a8f70bb387
def M4801 : ℕ := M4481 * 0x10b594d84a7b9330f0eed20b0c7e8d0865c2cb12f58a174a57c70afe82838bf5729bd66a9a23163ba453ea1b6090cd168278b53ad6389091
def M5121 : ℕ := M4801 * 0xff1c620db99ccdd27d3fa6667f9e851daceb0897d3dea29812693bb46f272b1711fb5aa8385edd7c7d297f55f7552609a3e67ce0d72435d71105
def M5441 : ℕ := M5121 * 0x5c0093ee53c4843e8bd75ceb0a245ae4f194993b337ee81a730705c1f0ce60f8ae516fdd517b05090a898dcb8cf65aa16622dc16334ef5
def M5761 : ℕ := M5441 * 0x41df69a509d7d64cb11fbd5f81c6d42438387ad313b20f5e48a7f173d30492d3d55b61e28cd578895103adc03d6e7ba86a368852bec29bbd5feafe0214f24683
def M6081 : ℕ := M5761 * 0x497c377426a9f0476128ded3dd27df0a2025d28599919be1d15b9126ccc3eed1e7a8ce974f373780578439878c0c817f0d38a829663cc1
def M6401 : ℕ := M6081 * 0x153d7b192425621f4ac93d8c85d4797a1598a9f9a5a80389f22d738710094ac16c3d984bdd447ee9d72a318bfd300353b3488752e966468b25abb99
def M6721 : ℕ := M6401 * 0x1ea022a2c7a0581d0a1bf4d9efdb80ab04dbd278465fd8f2a2cc244748be93b61d308f385d55de192e0ad45d0567003cf12f10d71a21d1a9
def M7041 : ℕ := M6721 * 0x3628c5cde5e7ce9523eead75e1587129b4654561bb5fd2fc9a35f04085bb960a23a0d76c7763b999ad2b8daeadf5c0fd06c61b482cd95820772cb1fd64deee531f2fe2e85
def M7361 : ℕ := M7041 * 0x128470b252d31e32b0a706da43796880252473548e830c914ee2fbb03947fd9ce45b07dd9b969dbf124361781d1b28cf3
def M7681 : ℕ := M7361 * 0xa284f820803e936a1c38ea8b0024f943f8aabc3dbfb6ef069699d29bd5c93852c2b1b89b538ed752544eef773d7ab37f5f17513d9ebbad27d507
def M8001 : ℕ := M7681 * 0xe90f57a0432d55f8c11ddbbaecfecc5275474b4f705b205e1323d473cfb61698d42a976a693d7367affd3813f57a6d9cb387f0ad47ca411fe6250f
def M8321 : ℕ := M8001 * 0x625a208828aa868ec93e3b93e0ee9ad106cb24028cf0060cc0ba4c3b695809e82412133b4f2dc226a1c56a1218d35911d3d87af7ec36a16
def M8641 : ℕ := M8321 * 0x2868865eb02e6f1d837657fccf0a17ecd3fb698699095e4aa52903d76db83beab4f128fb63ee0880113a259d31860a5bb2580fc7b
def M8961 : ℕ := M8641 * 0x30300bcc67a0e5ca262eed2da75c31dc06256b03ff02402e7e38482d19bccaf95203b3e819604fc48ed4876f25f94bed5328586d5daf8429a3af745e43fef
def M9281 : ℕ := M8961 * 0x27747c9b2887d8acab6e7dece97b6e37b758e4a3ad2241021d5aa5302d662d4c8ee7df22e17362a46a1edca0fab52a47c2d51e9e7c57f61464aaeb3
def M9601 : ℕ := M9281 * 0x778490b0a0b96cbd85fcaeb230306dbec834ac7869bdc20cac729b8d0b1d4b11a16fa648dbebf592f0cf88313417c379ddf9bbfc7b539bc15aeefa28d11b
def M9921 : ℕ := M9601 * 0x1d40a5614ef6a9ad1bd8785457dabcecc24661cb11eff53a94b21835bc0bb3289cdec0ba53cb37f3a3551f6320a10fa9d1abe5b754b6236de3f7d1bf
def M10241 : ℕ := M9921 * 0x100c8503584b181d2ae783bde75030baeaf49cc877ae54a444dbab67f650a6008091d464b5f20094c45cc952265452c5b5d359a292627
def M10561 : ℕ := M10241 * 0x6af99dd04da404e855dfa0640ba766385aaf47ce66d10f9d74fbbec4df1dd66826192f8831472fdfd180c91cf9579794d94909fd470f817e4943f
def M10881 : ℕ := M10561 * 0x13120ff4cb71eb8db2c7bf25ff290af03ee39ef899a77f0d7c1ab55955eb3cc55f2b9fd99590e5fbce3dda9c86cd890529ff712d9c3a0ab89
def M11201 : ℕ := M10881 * 0x15b83359a01ca972e9690d20e859031cd0d1e4628bd7889122e340b6fa6cb5774d2e33c084c4dd6eb551298e80bc7a2c64df735b43e04ebb845
def M11521 : ℕ := M11201 * 0x2af0df20b0092afc91cd526021298977971e61db7294a5b432eae33781c94df56ca86039720bbcea7fb8302fd47341f0b93de3d85
def M11841 : ℕ := M11521 * 0x9ed41f15b1659e902b30e93849a5ccfee74371bda09eb546b526e3258ea6d6650ecb11f9dbaaa1c25f55901c1e379
def M12161 : ℕ := M11841 * 0x15be955cb22801833f62353d470b91319f93d5323d988c788b6ec206330819313faecd1c0e43734f36e2949a8a1b5c4da082ef3655df4d8c194a1dfdde9b24c1101798ed6b
def M12481 : ℕ := M12161 * 0x1ab8eefc7db620a353e419f0006beed695588dcd567250ac61e751600e3dfc2bfd4472a0c6d1543ac060386be9e7f9d87bfb97c4da34c27747
def M12801 : ℕ := M12481 * 0x13ad924aa5ba741452dcffcfae9505d7ae86a50c10946d13c91c009ad6f35d0a6a2badebf07e7ec45fb5b23ae1efb9b12e4072ae278ab8c14905461a01b97eba73e7
def M13121 : ℕ := M12801 * 0x7f01cc8e9f28c08dc1c55b770c7288f84ad64f391512c26e88bd53c5323764c17b68d06ca31d08311ab4c320d859cb8e28f92e4291d4290eef64f6707a65218711
def M13441 : ℕ := M13121 * 0x218e76f0287c887548db7c7516b75e2b7bfbab66f6f1f57b94d3f9cb8c8b0e6ff848266fe8becbb6b6dd52c68a68eeeb10a5
def M13761 : ℕ := M13441 * 0x94c7d31971a6b107fa0e839dcf31162255c6373fb6833d3f8116ecc26eefed74fa80260aceb0414132533805714f58ec091b4eb7613da7
def M14081 : ℕ := M13761 * 0x9c6fe260b743e4318c2a6ba205faf0d966979623591aa20e1223a71dd01b82a2196b63edceb4215391da9b316636297ba3fd7b3e7db8fa73760d3d065c67
def M14401 : ℕ := M14081 * 0x49d25344f1538a1c861231435a22eb5d06b6d9184e25a7a8ce75e5d827ed12780760908c4541284b2099abbcc2d7ec961
def M14721 : ℕ := M14401 * 0xa2d12a357e5f93a36fdde99129862b4cb8dd2b6c13b0e35fac9fbfe5b0dac783d53ea6faf1db96d87911b16ce9ceb4b2b4ebce10becb9e3099a393dffd
def M15041 : ℕ := M14721 * 0x86a2c1ddba55860b063a8379426186962ede051b117f6f5f89696f6ac9cbf9a55431c6bc34f23f27878ca4a14b73fa192d8a10385e609d158a2433
def M15361 : ℕ := M15041 * 0x11e0b9081c6081559c71055c250b5ab1dd416065fd2938994cbafe56b150be1f9e2e1d3b6398cddf1411c6ebce1b61a1580c4e3b54bff06403318fd
def M15681 : ℕ := M15361 * 0x1f1ffc39c88473ea2a92a2c1f124798faf49c291a35e0d1b884faed4b1692a83c55bd44aaadaf68165e0c90a4373d9abf1a59fe69cb6f3975759027b1db3c9
def M16001 : ℕ := M15681 * 0x558e26a0509d4300a3b1f0a5ae6dd985e87107ecfece76fa02317cb70eba28230fb5f32653014998e0573dc931062707fab456af007cd2c32b06e8c0ff1
def M16321 : ℕ := M16001 * 0x1261fb1e60a7218ad62f5309be30924c53e83c463e6b08c06a5bc373403e843da1b9cc76d14e69c62932c9909cf99d096baf084c630deb1
def M16641 : ℕ := M16321 * 0x2160f2cdacd896cd4743d9ab6354d9474877920e9d25a0558762fbccc385ae8d2e89d93d7999d02103e93485980e802fb6e
def M16961 : ℕ := M16641 * 0xd683455b248b5328f7a26ecf7ddf5bd85fc292d1515f0449eabe7ffcec3777f020cbd0ac3b7b93e4ae5903ddc4562020d0db5adbaaff15291
def M17281 : ℕ := M16961 * 0x22fc5150bc5c305336abd6a79831ac4370f9ed224d6ab20251770f3d82f354e7a5f0d7cf28cc90944a80889511daed47067822512f6aa30cfb6b530e0fb9b249b
def M17601 : ℕ := M17281 * 0x7d21a37c5d737b75e410d21157b777d443b1e8552f53363a57679e5f03c373971e5ff6692a8a4f2650918b805d4fc78e4a042f72359045285f295c61
def M17921 : ℕ := M17601 * 0x2592171e97e4558fea40f5f96e41ee619f8721e50a20cdecb2edcb21508561554bec4bd9c57205664e4f42e94b4c820125b3cb5
def M18241 : ℕ := M17921 * 0x1ebe430dadb51515b0c41a568ab58b100478a2d1efeb71ed866aa61d142ed1586a8e8dba87e78f4b8415ec15ef644a9da1d34c33e15ec59bb2817fa01bd60589
def M18561 : ℕ := M18241 * 0x2db0876e3681a437b89ec7a0c7cfc2685e1c3340cd08be19753a5a40858b7b6db32c468e221231a09131cf1a2fcdc071a38607911a8bb93b75a3e7183
def M18881 : ℕ := M18561 * 0x1a75cdd809fabf746c16b8de3b7e0d838193e02b0e58aba15dc82ec97c9ac3539bdda56b68bc45cac7ab4dd9e40035c43e983d78dd375
def M19201 : ℕ := M18881 * 0x7746b3e4bcb47a83664b0e53a3386e1a60aa20d065952f46d5a1303c2ced806f24122c34a39b81aa97
def M19521 : ℕ := M19201 * 0x2a513e0b05916ab51e727a987c20bbb32d5a25005174bb3ac89dcb289416d2016b77a9d9869aef900862534388e561b3517b1f57ad33baaec59bf49bae2d8a7
def M19841 : ℕ := M19521 * 0x54315f1adb56f40301a5054dc252994769410acfe96fd142536425c7bcc40b3f3ee9f2de31747506520d0a406b745080dc7cedf1ea0d0b298bedf8afdf
def M20161 : ℕ := M19841 * 0x32e23fb1121c34a2599a9c7fe3d55a1e103e9e35b3ef1b3e794a11f960178dce0b164cc3a3df22f6d9174b4e1cc05c4654b48efc35d778ecddc335f6e1
def M20481 : ℕ := M20161 * 0x558d6cbfacadfb7c3b26afaaddd02cb88c683d263ac0e97d63dfa8ed9d00e0fc2d9ce93fee28a6bd79955eda0dc2255f4f07b7a0a01c5d07302e349695
def M20801 : ℕ := M20481 * 0x1760f0c864b99623a01daec71bd1f6ecdbd34d5827a36cb374c07caa1e03e602d3b5c45947007936d69ec77156924f
def M21121 : ℕ := M20801 * 0xf0356d4744a2a90271c71d33093cbd4591f95a97cb87004b9127a9bef5e022564cc3cb87858e88634963ff76cbd8136faab138c68ca362605314e55c0b
def M21441 : ℕ := M21121 * 0xf227ade15c4f0c88a2b4d7581673c6e4b163ca809bc84eb7dcd015557446381887a56f24cbb8a11022425920d815d4c139adde1b0485467885d
def M21761 : ℕ := M21441 * 0x188162ef6e4b932ec5fd58717665d505f2653ff40a6b59766df6682c64e6b1965ef9c5cea2ba095ff1cb9c07e926284d43d5a4f8cd99270315b62c2eaa2625fcb293e5
def M22081 : ℕ := M21761 * 0x4284fe4a661824345052b533e16bfecb89e3c01aa7045f47837b0dd6c5ddb4b31b698775c76e5590916c586f21284f686aabb9d75
def M22401 : ℕ := M22081 * 0x77ae6488df67bc7d12db25e3c94aa5f928c6da1cb763032d09630148e92b9d6796405fd76326b1fcbcd1f4239454e0d3dc98bcc2279903de364c68eaa0c70bf5c4d9
def M22721 : ℕ := M22401 * 0x35957ac7115f86b8df062dfd4b916faecf49a7789d26803181547e4ffb79c6925a54c785adf127596064baef0a5f7a386cb82a7de40cd
def M23041 : ℕ := M22721 * 0x104fbdde2402b14cf97fd052822cac132ec69543c724c373df10e2f78e369e80fb69841c922a4326fd2966b23f35dd8a2e2533b07ef897cdbb9
def M23361 : ℕ := M23041 * 0x530331fac1292ff39033f382a24a2e87dc0a7f4501e3ad8b826c791602dd67a39cb824b2270448a780e6e8b9760e825c520a5cba67549908a5d5bf0f
def M23681 : ℕ := M23361 * 0x17aa929dba36539b2692608195160debf05b8b2120e2e07e086aa5328a6534c9095099c0de5363ca3cd2ed69723c38d7e2c51bbc0fddd61133b3b
def M24001 : ℕ := M23681 * 0x1bee1fcf57a30be19304947c716459da26c032b6f9a2833e9dbdf5be4baae7b53442cd4c06509dae50c700a4589ffb045fed34f3d283596d4fba3981e2bcc0ef
def M24321 : ℕ := M24001 * 0x76cd2c7b1739fa1254fa028b8943734af54ea32ea48812f6277c310c26c8344d542b4f77e1649001ab80d0977b02b66cc62d3313eebb6e8be613b7fd305f
def M24641 : ℕ := M24321 * 0x1f489f4b3af4571979224d39ad218e8e87a8478564f455107d9f61736f381df63945590ef0ff9f739a2e85b6ba2563367313c151
def M24961 : ℕ := M24641 * 0x28b1b310ccbbc9b2eab76b4e6b9c2e59803e1d9cd0b246436d8ddad459e175de97a9d4dd4c00acacef6bfaf51a3d4b5dc802f
def M25281 : ℕ := M24961 * 0x1ff7bca1d69237180e5f15da6e9ca6e243c34f109e8fc69674c6736f95c5a98d978765740799d76abd2452e24266c4a2e495689fd78752d17d
def M25601 : ℕ := M25281 * 0x136d9fa049dc2734fe9548d086fcdaf3e0f8b3d9f70987da26452bfcbebf17ceadc11ea76a17e9a77fa3e69a60c2a8b1da6094c6d61
def M25921 : ℕ := M25601 * 0xa8e7559a4da30ce7aa37692529e05d967e45d53c0e39c755f6d36a19f1d41a0a16e7efbb66bcd8417ddfe3ca5208f23aded09742cff07d1a27f20133d
def M26241 : ℕ := M25921 * 0x101d09605b6811ed0c5531ba964a6dc1ebf9d07f6fa04e0e7f6c85aba72e9a9419751a0e2aea9f32c8ccf396147383d379f11afa9ec98b621cc1a874d5
def M26561 : ℕ := M26241 * 0x94b639809718f94b3c76fa0f7db8d2c85079c190786bb2ec0b845d0b421f054c2287abaee5b2c21b4b8fd5558562c613b6e969f7e7d8094c9d
def M26881 : ℕ := M26561 * 0x1706844153eaed62cf32e62cf7a9b8de5dc9254fdeaac1248efc76eb172c87da62b1fd65c4a7eec03a8649dc70b0edbd47f43e782cff236c4f28357ee443
def M27201 : ℕ := M26881 * 0x34fb3a880ee6be6318a9413a93428ff7447e535ad21ffa36203afccbc530045a10601411c496f11bb76479fdcf04e0652281928bf66f899e5190cc8cd1
def M27521 : ℕ := M27201 * 0x8e515ac9c63d8a69446f0f42a86f11898dcadffa1afa5e08501f4708b5399dc2a978904bba9b2a716b428cedb7ef2543
def M27841 : ℕ := M27521 * 0x6240e862dd17f3155c001e06e06cfb33f49d88becc4c6d6a298c6be6203765332620c365c3f65c9e91a12439203beca5858b4963098a511
def M28161 : ℕ := M27841 * 0x6bfc90702b10fe3ee2d9f7f33e7a4138b913915f344f335f47c506b1f497f219150f4d27478a4369c921d5b81caf517ce1d44976610bd8df58de743066f9
def M28481 : ℕ := M28161 * 0x3ffc9ddfa250985b626b8d746c67ddd2d8637492d9b875050c1fec841080825257df5ad11b73dc5089134895fcbae0c3d69e92e9
def M28801 : ℕ := M28481 * 0x2010d08e1607f7aad42109f1e0f9d508b138e45aeeefad65b8da9c0c8093481f34f66b7cb1da3114930c3192a390f1d5848cbc2358c22da43e3d5b516da21685da9c568d949b1e39d7
def M29121 : ℕ := M28801 * 0x351f12e1f9d9e369796761d46933f8316d5f6c5f347aac3662a1dd96b5b6a04bd3fd6880958f742ff9885fc6c7cd22f706fe7da9c5af
def M29441 : ℕ := M29121 * 0x2ebda74563b5792e05ca175dc3846a8b7c8b52b5058923102b6562ab4c2d91a0acccd99e85e0527160bc67f744358b006fb81b4264d830b37fb671b5bb5
def M29761 : ℕ := M29441 * 0xde5377f75d19e0bb19a9327fe5e844bde89ef000a4d6a059a3cb3fc981401892d09e5ac7808eaed24e66759e1794c203b0a57827
def M30081 : ℕ := M29761 * 0x76a405db42fc6bbff4408a67876ced05cb2ace060104309bdab3e171b50c48059d0c086e713b6ca10c1115213f0bb77033ff
def M30401 : ℕ := M30081 * 0x868a67b3e98f8f087113daa283bf221b30ee114a7f9c48c0f2f6da625dd0ec2c2fb07163e2ad1f8dab1c3ea2110d58f3fcfb30c33a83dc369e238bdf95b
def M30721 : ℕ := M30401 * 0x49da838b8ac7f145d6a53a4553eb242020daa72d1266b4bc8722ddb911f8822fa6c6c883f8ec8ccfded19969db40549aef5e5
def M31041 : ℕ := M30721 * 0x4b70a85674d05a161f2e6326f40256684d127a16d949fcd396382a9b6a9412a1190870fd8337edcfd600b220b22aaed13e60575813a46e1538b7
def M31361 : ℕ := M31041 * 0x178e230424dff0f689066b16876b7544ab8bd1c096318b923422b6ec7859a107cb6f58cb6559115a6f8072470728143f5691464d9211ab32280dd9499299
def M31681 : ℕ := M31361 * 0x1262cc523852d2bd90444d5b161c7309985ae17978e50c466f0bb702fad2d2819d42765182c83d6954134d5790131827cbaa0b2b01d548e47
def M32001 : ℕ := M31681 * 0xdade2d169291d3998e29400b63e32f73eee31b4f5d5678a33b044c3c13e4c30fd1635fbe6f1e185abb0cf3f314b2210015ffb
def M32321 : ℕ := M32001 * 0xbbde24adb24bb1f4bad752ddcbbe8be32e34450b5d3db6dcd8c6cd2918a4db4d8555eb5e33f30a037b8262745e4b7c616e4624a276246f347d5351
def M32641 : ℕ := M32321 * 0xab153a472e3ada86001f3386a04207823b6ed1285a58fad0b0c54de4dfe8d073f5005dcb574bf4a92964e6d1bbb36acba71fc78774bea8a93015ef6ca5db2c01efa7a85
def M32961 : ℕ := M32641 * 0x15aeb7a654a505e13ce5b99d61c2e000b7f900e9af6b8a1a8d3559f1afdfcaa4d86797926f9656c47c6496267daf40e588ade90f41eef28b8c7e37c472a
def M33281 : ℕ := M32961 * 0xaaab7fbdf0fd4d28abf5c0748f1265d964d935099aad03b46b215161fc7167a2db8c297c2d16eb975f67c41e11f2bb847a97e83021728526abeb87ecfa9d
def M33601 : ℕ := M33281 * 0x1aa287c47c4200afd169098a35b35852dee09a3bb146b36954197e86e31a6d06c787644a133a5958352611ca5354e8affc2fc6e281
def M33921 : ℕ := M33601 * 0x15def482696fec3a4922b6f64833604038ed4f105459ec346bf58ba406d9b23ea20579404091873b095a4c44ce3fb03b1849286879efc02edeb46656fbda3526ea7ee6dd6101
def M34241 : ℕ := M33921 * 0x263d3e89714d242366ce870774a0b8cdfcbe78a3bc219d4772da5dfaac4b9823d8f5d8b2a4b04133ceef04ef52f
def M34561 : ℕ := M34241 * 0x242194ed026811eaab514dedc3c522a79513bb0b5e759ca9d8497195cf9c73ffceaa2334bc3e45234d1477d5bf8cbe81e57cd40582b444db0e5351c079bcf
def M34881 : ℕ := M34561 * 0x1a0c64b2caf50de5b376b0c89fadbccea8a26809cb62b5a1cba9c09d2fbf795f54180218f6f7b1faaa37dc09ca3dbb529681abb4c63f0bd644be0e6e7a8028dd3
def M35201 : ℕ := M34881 * 0x818ac5a610e48066a476030e4cd671dac0db3a75ca087747743a0ef997d0d0a77149017cf1bb501332ea4728ef46e6590f8e06058b44ba44d8bfc2d2b
def M35521 : ℕ := M35201 * 0xee965d4cb49c09cd8cb16e310b0c1ef97f757c01966f7a08af5170ad82d701e20d1678e6f4b498a321ef644b25c429ff52aacb
def M35841 : ℕ := M35521 * 0xd2b66756e01db8d324601f73179392983f87e8209cc673972898b0151ca5132fd2b5e412f69f74e5f118291
def M36161 : ℕ := M35841 * 0x1b28af658806167a53a4fd3f524ec7a065b2b520c739cf191ed4599f55d7422aaa4fbc61beb20bc594b76a3bdfae03e68addc085f9ec54ca8c3b8ba72e4e91a250c666c49
def M36481 : ℕ := M36161 * 0x1e6526a48fa9e3bdfb50ba11cb72143db658e6a182e6cdd33af546778b6d6b9e6c576d14141bf7e2f9737c90eb94f1c9543bc1f
def M36801 : ℕ := M36481 * 0x7d05ecead76f26964fa7b67dbc14149c2a1002d2df7b4a140ee4cd77029545e17d1770f144d9fc34bbb46ecc6e1ac2bd2e836dfa35ce12a18cec196fdfc2d2efcd5
def M37121 : ℕ := M36801 * 0x18bee0d639f4c50f69a60ac53506bb78f235e57eff0102ec6ee18d38a830846789fb01d80e514692c7621c92edf532054c2e03747e2655bd1790988c590083
def M37441 : ℕ := M37121 * 0xefdc85fb66990307a8902db5a5829d8887a444410f192c38fd4c11e6b7c276b7195df65c1f5a8d40ee3851bb296809884ee26db8d57802e3
def M37761 : ℕ := M37441 * 0xe6f72e2f2b295f8a34cc3c10684cd2921bd20506264510ffc539fb881bcd41b492bcc9f555cfcae1f5a87eb82159c2dc91bfd78d87a31094399416e9f51c97a9699b5
def M38081 : ℕ := M37761 * 0x1fe5771dd011775e81c7b746751869710adedace4a08c521ebacb1e068d0d4c3e42473867def0d66a5c8bbcd3383
def M38401 : ℕ := M38081 * 0x8583bf2f6f986bacb3973e641ffb9b27f404a2c055675a7d82e2d96b45d50280b7979160228b51b03e66b717a70ed248e6101a8d68c2647540f632da49
def M38721 : ℕ := M38401 * 0x30208750c1ab78ed7141802e6c12398278d6f200735ce00337739cf72f0ed88334b9e970d58e07801ec01fadcb85
def M39041 : ℕ := M38721 * 0xaae69bf4133a20e85f660863bacc1bedc0c47013a02bd02c689c581a0a50790dc0f4ae32b21a38ddf874d17644badd3865d92d7e113a1e3eec472b6d064d
def M39361 : ℕ := M39041 * 0x686eddceb9a673bdbdf8947090718aa83f1706f0a48f7ad1796c017461881f246c1a54535b60a73a0594d67715c0ff90fe81e4de6b2dc68dc6bb52e25534176475
def M39681 : ℕ := M39361 * 0xb4108fc2f56621f8907b659148f3aa6db641cc0cd71187a13003a14cd8979e3a4b494c172b4cdc65573d58b7a8f76bdd317aa3b4f7b
def M40001 : ℕ := M39681 * 0x17fe34051856f04189dd151b2da1f348e77a7b891ab49ee0e6259e69c5d64f6dca5b2e12d0820b03c539eebcbefe7b8eb5847983b704770e2f4de8d3fa979
def M40321 : ℕ := M40001 * 0x6a7534414ea35fe65d4547ce786a0170c2665819053231f13a39fc17277d40572951f94fbb14ba4bda5e3f0e7363cd36050e552d2c7977cce5f
def M40641 : ℕ := M40321 * 0x3b0fb3dc67b7e470fcedb216a50851447ede45ab0d37208ab447fcb507580f90e5c55b60b3c90b14299415a4ce0ba4d2642d
def M40961 : ℕ := M40641 * 0x1be6d0530c63c15bd365108a6a3c59f2bb1614ffea91c829127a8365c06f1ef1872a6cc22a73e3274012cf16df28b5714c14e046a9fd
def M41281 : ℕ := M40961 * 0x87938f3bc7118edf77f4137fb6cd48854fd09a3c98804bf542bbf7e4bccafae3112a63033713adddf9f647726aec5ba5219c2a3536c69d1ea3720e3
def M41601 : ℕ := M41281 * 0x1a8ca566d0e4a58f582fd4b0f74f961e86d753075ac67b461c7d2edf842f24e3078f8dce2c97f6162b25ce4b75124b8a967988c9b8be4437
def M41921 : ℕ := M41601 * 0xd51246b20b2dd38ad4dee494cd5bb689ec052cfc4e42486289b14a457950ad3ed4a4ebee5383206426337f2f4031b964621adfb7414aa153885ec87
def M42241 : ℕ := M41921 * 0x6eae8c2308e2747dcbf415fb50ae7e043b07d686f92c8adc607c68388ff0afd9f4c39cee5aba8a06aca593a01960e46872efb07fd0757973c1b624e434f43bf
def M42561 : ℕ := M42241 * 0x6d4dc77e6bed29447d91c3477a066b801d95d64ff49c0bbe97b1aef2b392480f1b267304abf2ef272217fa33ffa166292d16839355b71fc56945e4b01476659415b6da9014befb322edd0771ef
def M42881 : ℕ := M42561 * 0xbe8e2f5659e7ea5e2f97ab1434ca04ac94f5464b24d940dda62b1e2a95a8e27fce7fc7ef9d35472e371bcdeec009ce5242942cd82775513d32d9a986c5e27bd
def M43201 : ℕ := M42881 * 0x7c4886c4b978600acdc5855c765f9d70f5c40924b70e4bdb59dcf3cb77dfb8165e00ef17eabdba9962615bac77ccf4f5e9692aee5c7b
def M43521 : ℕ := M43201 * 0x323d58b1849e40c5069d3151cf36130f5a9b5ef8aa44daf70b503b74585fa4891ee1a5d1a533ac0d0dc859c831689
def M43841 : ℕ := M43521 * 0x1194d3091e207cafa4e24128d9a58ee88e1d7c88ca0292e054054ac8f2bd6b7effbd339498c6135425fba6b78617d9061ac477c1d
def M44161 : ℕ := M43841 * 0x2ea6ce7b08010b7d20529273357277962529a5303fbfd4dafff8728a2fb38b9a078f8b8f335a765c384e82d2b76ac3a81a5b21e1e9402443268940645e4b
def M44481 : ℕ := M44161 * 0xbc4274b4f63c2e57bfca09b46f7757007a3fb65c3677d21d4e199d28405917fddf28004d48f47a2e518880ef64de1f8d4ebfd10bd90ebde9
def M44801 : ℕ := M44481 * 0x83efddfa706b1701c39f500e39f2279f5bbeefed6da0377bc1ebb33bf2ea50616d2c33a7b585c3ce5c1e4baf04f94490b64cc507e74697cc0dc4a7
def M45121 : ℕ := M44801 * 0xc381ddbed72bcd288c82aa0fba10525147746634464438b9936b21b963e886056328dcc3bf7b1e12cf3525e73ac7dafc772fee3f97f47fcf3ecd
def M45441 : ℕ := M45121 * 0x20355c414cd870b1420e80d428b61b4483b1f3ce25c42498579c032966c7d7766b8011c09870593c8b72b9ca361fac42d79e529e67ed1
def M45761 : ℕ := M45441 * 0x37f88c0f685f6b2fa0f33a2d6404dec8c7848ed3af40f1b2b64031c0cc099b004c40cba511d2b5d8cf492853758de86816a1b66c7
def M46081 : ℕ := M45761 * 0x2f23f51db6897acb1a8e836af0f406c6db49646815c3a77fbfeaffef5583e93e261abf1b85e0954634138844a9f6786e8ddf3ca3745db
def M46401 : ℕ := M46081 * 0x394e75e9aa9310f7eb1af0eb6ffb844ed1cc5b1174e191512221563feb4d30a0dbecb829c8e6ed337bf9f71f53c3dde75610e6fdb2321
def M46721 : ℕ := M46401 * 0x18f9ad7d292bc7684055b0d8a2ce1d6fee60504a657b245cc2eb6690207694057b59071244c3d215b8468ca69ad0de586da5e222cf399b237b4802b61
def M47041 : ℕ := M46721 * 0x3be8e403b23f5464679cc9f758bc40b95023d9f7509f19b5dd9ee0139e5f80c2e3ccdf412f4e8331d5cba0350c1d26309f4a8bbea3e366e05
def M47361 : ℕ := M47041 * 0xc744e5f1a7064de9feda34a8c506c6bc54ac83860a6c1361d00e7368dd0e4f213ccd0d2f255244b975d438190b7f27a90f349
def M47681 : ℕ := M47361 * 0x11ef3a614a8a0d8892b620876be29084d2c01a97e38efc388c63c75c23f2328b1c657f80c0b287e8d7f81477263f2379332afbca3e741fb6b9bddf2a8a7b465f70051
def M48001 : ℕ := M47681 * 0x9512aa595ade5e0db18f095638fd425809a959d3fd5056bed8095893064a533d34777a42d123c097721f603f3295691af275ff39ea12b
def M48321 : ℕ := M48001 * 0x610deb523f80745a3b5537a64dda86d9c36206accd105a59645e2957506c0928b705b99a2a6f3970faa410a69ca288da09d4bcfab65645f35f18b
def M48641 : ℕ := M48321 * 0xa2492274ea56b4853d4d415f396ef3143a4c9f0c663cdf825eba0432448871892a01b7fb09e0049021d55907a9b822aa34029bb282cf165b9
def M48961 : ℕ := M48641 * 0x5038550a0677ec1ea86c54e273dd0538b4c1fb295eb4bd71a65cbd02a9b7aac77efb736c70eb8d954e266643e677c86edfe48458854b0e3101ce83e2e4213
def M49281 : ℕ := M48961 * 0x13be63533c627534c9fdb449dafc66f99a4ba3c3c6dadda94130e2cf6364591bface36b0c12b03eec35cfea78bbb38438f169feef4dfe1
def M49601 : ℕ := M49281 * 0x44dbbfcb242d29c7bf2f6e2b3f0d9a33ad684b553960cb47a8b8f73019364b98e3221727d80802ac6d960b2372abe36f0fb3c38c9ebc8b05195b3b9b39b49414ed827
def M49921 : ℕ := M49601 * 0x18b893e19bbdcfbaca920ab7932c6a1ec14bc539c6f8a7d3007faade5bbc236a8af80548fda36d3af9e1b9f4228f2da0b5052ca7ba51f62b
def M50241 : ℕ := M49921 * 0x8c0cb2940b7255efbb571d25c05533a3d187217365ae4b2950fa0713cd15ad8420ea7ef8f46179174c20ada02c977a4f567a3dc192ce9b9bf08f426116bb4a09b
def M50261 : ℕ := M50241 * 0x1

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem initialSegment (step : Greedy a) (start : State a 1 1 M1 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) :
    State a 50261 50328 M50261 0x8002002000882882aa0aaaaaaa8aaaaaaaaaeaaaaeaababebbaeffffbfffffffffffffffffffffffffffffffffffffff := by
  have h1 := start
  have h321 : State a 321 330 M321 0xaa2aba2affffffeeffffffffffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h1 (by decide +kernel)
  have h641 : State a 641 626 M641 0x200000a00228babaafaefbbffffffffffffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h321 (by decide +kernel)
  have h961 : State a 961 955 M961 0x2880aa2aafbbabbefffffffffffffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h641 (by decide +kernel)
  have h1281 : State a 1281 1253 M1281 0x8002080082a2a2aa2abefbebffffffffffffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h961 (by decide +kernel)
  have h1601 : State a 1601 1573 M1601 0x280a88aaaa8aaabbbfffbffffffffffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h1281 (by decide +kernel)
  have h1921 : State a 1921 1936 M1921 0x2882aa8ababaeaaafbaffffbbffffffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h1601 (by decide +kernel)
  have h2241 : State a 2241 2258 M2241 0x2000000002a222aaa2aaaebeaeefaffbbfffffffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h1921 (by decide +kernel)
  have h2561 : State a 2561 2594 M2561 0x280082a222aaaa2aaaaafbbafbfefeffffffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h2241 (by decide +kernel)
  have h2881 : State a 2881 2908 M2881 0x20208aaaa2aaaaaeaaebbfebebbfffffffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h2561 (by decide +kernel)
  have h3201 : State a 3201 3228 M3201 0x20000008000800a088a2aaaaaaaeaefaeafffffeeffffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h2881 (by decide +kernel)
  have h3521 : State a 3521 3552 M3521 0x200000800a88aa8aaabaaaeaeaeeafbffbbfffffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h3201 (by decide +kernel)
  have h3841 : State a 3841 3787 M3841 0x808a8aa8aaaa8aaabaaaefbbfbffbfffffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h3521 (by decide +kernel)
  have h4161 : State a 4161 4127 M4161 0x8082808aa2aaaaaacaaeaaffbfaabfffffffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h3841 (by decide +kernel)
  have h4481 : State a 4481 4441 M4481 0x2022a80aa28aaa3aaaabaabbbfeefffffeffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h4161 (by decide +kernel)
  have h4801 : State a 4801 4832 M4801 0xa00a8aa8aaaaaaaaaaebbbbaeffffffffffeffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h4481 (by decide +kernel)
  have h5121 : State a 5121 5156 M5121 0x8200008808aa8aaaa2aaaaaaabbbbaffefbfffffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h4801 (by decide +kernel)
  have h5441 : State a 5441 5482 M5441 0x8202a28822aa2aaaaaabaebaaabeeffffffffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h5121 (by decide +kernel)
  have h5761 : State a 5761 5842 M5761 0x200000028288228aaaaaaaabaeebaeaeebeffffbffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h5441 (by decide +kernel)
  have h6081 : State a 6081 6132 M6081 0xa0088082aaa2aaaaaeaabafafeebabfbffffffffbffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h5761 (by decide +kernel)
  have h6401 : State a 6401 6414 M6401 0x800002022a8aaaaaaaaaaaaeebaebefffeffffeffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h6081 (by decide +kernel)
  have h6721 : State a 6721 6669 M6721 0x20000aa0280aaaaaa8aaaab2aaffbaffbeffefffffffbfffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h6401 (by decide +kernel)
  have h7041 : State a 7041 7082 M7041 0x80a0022aaa0a2aaaafbaaaababbbfafffefffffffbefffffefffffffffffffffffffffffffffffffff :=
    walk step 320 h6721 (by decide +kernel)
  have h7361 : State a 7361 7416 M7361 0x88008820aa280a8aaaaaaaaaaebbfbbefaffffffffbfffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h7041 (by decide +kernel)
  have h7681 : State a 7681 7730 M7681 0x80028220a0a2a2aaaaaaaaabababbeafbbffffbfffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h7361 (by decide +kernel)
  have h8001 : State a 8001 7933 M8001 0xa0020280a0aaaaaaabaaaeaaaebaefefabffffffffbffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h7681 (by decide +kernel)
  have h8321 : State a 8321 8287 M8321 0x80028082208aaa0aaaaaaaaaaaaaeafbaffffffffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h8001 (by decide +kernel)
  have h8641 : State a 8641 8740 M8641 0x802002020800800aaa8aaaa2aaaaaaeaabaeabbfffffffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h8321 (by decide +kernel)
  have h8961 : State a 8961 8984 M8961 0x200880082aaaaaa8a2aaaaa2eaeeaeafefbbffefffffffffffffbffffffffffffffffffffffffffffffff :=
    walk step 320 h8641 (by decide +kernel)
  have h9281 : State a 9281 9292 M9281 0xa28820a0aa28aaaaaaaaeabaaeebeafffaffbfffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h8961 (by decide +kernel)
  have h9601 : State a 9601 9642 M9601 0x200800202208228a8aaaaaaaaaaaabebabafbbfffffffbffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h9281 (by decide +kernel)
  have h9921 : State a 9921 9895 M9921 0x808888aaaaaaa2aaaaaaabeababbafbfeffffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h9601 (by decide +kernel)
  have h10241 : State a 10241 10201 M10241 0x200808220a2aaaaaaaaaaaaaaeaefbaefaefffffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h9921 (by decide +kernel)
  have h10561 : State a 10561 10539 M10561 0x20228828aaaaa2aaaaaaeafaaeabeafbffffeeffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h10241 (by decide +kernel)
  have h10881 : State a 10881 10847 M10881 0xa800000028220aa82aa8aaaaaaaabaefaafffbfffabffffffffffffbffffffffffffffffffffffffffffffff :=
    walk step 320 h10561 (by decide +kernel)
  have h11201 : State a 11201 11135 M11201 0x2000a882aa8a2aaa2aaaaaaaaeeaafefbebfafffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h10881 (by decide +kernel)
  have h11521 : State a 11521 11453 M11521 0x80000022000282a2aeaaaaaaaaaaaaeafaaeeffffebeffeffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h11201 (by decide +kernel)
  have h11841 : State a 11841 11829 M11841 0x200000000a0208882082aaaaaaaaaaba2eaafabfefbaffbfbffffffbfffffffffffffffffffffffffffffffffffff :=
    walk step 320 h11521 (by decide +kernel)
  have h12161 : State a 12161 12103 M12161 0x200000000020882a828aa2aaaaaaaaaaaaafeaaeffffbffbffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h11841 (by decide +kernel)
  have h12481 : State a 12481 12429 M12481 0x208202020a2aa8aaaaaaaaeaaaabaabebfffefbfffffffeffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h12161 (by decide +kernel)
  have h12801 : State a 12801 12862 M12801 0xa20a2aa8aa2aaaaaabaaaaafaaabaebefffffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h12481 (by decide +kernel)
  have h13121 : State a 13121 13186 M13121 0x2a80a08a2aa28aeaaaaaabeeaaaaaefbebfbffffefffeffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h12801 (by decide +kernel)
  have h13441 : State a 13441 13508 M13441 0x8a8a00aa8aaaaaaa2aaaaaaaaaffefeebfebbfffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h13121 (by decide +kernel)
  have h13761 : State a 13761 13808 M13761 0x2082220aaaa2aaaa22aaeaaaaaaaabfefeffbbfffffeffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h13441 (by decide +kernel)
  have h14081 : State a 14081 14051 M14081 0x200000280800082aaa0a828aaaaaaaaa8abebeafebbeebfefffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h13761 (by decide +kernel)
  have h14401 : State a 14401 14385 M14401 0x8a2a000a08aaaaaaaa9aaebaaaaaaabaffbfffebffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h14081 (by decide +kernel)
  have h14721 : State a 14721 14701 M14721 0x80008002a082aa2aaa8aa2aaaaabaaabeabbbfaffbffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h14401 (by decide +kernel)
  have h15041 : State a 15041 14997 M15041 0x2000000800080088aaa8aa2aaaaaaa2abaaaabfbbeefbeffffbffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h14721 (by decide +kernel)
  have h15361 : State a 15361 15412 M15361 0x20000200a8aaaaaaaaaaaaaabaaaaabeebaffbfbffffffbfffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h15041 (by decide +kernel)
  have h15681 : State a 15681 15617 M15681 0x800820220222aaaaa8aaaaaaaaaeebabaaeaebfffffefffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h15361 (by decide +kernel)
  have h16001 : State a 16001 15959 M16001 0x808888aaaa0a2eaa2aaaaaaaeaaafebabaaffffbffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h15681 (by decide +kernel)
  have h16321 : State a 16321 16275 M16321 0x202008228aaaaaaaaa2aaaaaaeaeaaaebfefeefefffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h16001 (by decide +kernel)
  have h16641 : State a 16641 16551 M16641 0x2000000020aa02a88a0aaaaaaaaaaaabaabaeafbbfefbffffbfffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h16321 (by decide +kernel)
  have h16961 : State a 16961 16955 M16961 0x282aa0aaaaaaaaaaaeaaaaaabeabefbfbeeffffffbfffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h16641 (by decide +kernel)
  have h17281 : State a 17281 17213 M17281 0x20aa2a8aa2aaaaaaaaaaaaaaaeafabeaffffefffffbfffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h16961 (by decide +kernel)
  have h17601 : State a 17601 17527 M17601 0x20a002202aaaaaaaaaaabaaaaababaabbeeebffebffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h17281 (by decide +kernel)
  have h17921 : State a 17921 17845 M17921 0x8000800a0082aaa8aaa8aaaaaaaaaaaaaabebfefffffbfbffffffbfffffffffffffffffffffffffffffffffff :=
    walk step 320 h17601 (by decide +kernel)
  have h18241 : State a 18241 18189 M18241 0x8000000800000200a08a082a288aaaaa2aaaabbaaaababbafbefbefffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h17921 (by decide +kernel)
  have h18561 : State a 18561 18475 M18561 0x802002a808a8aa28aaaaaaaaabaaaabaabeffeebeffffffffbfffffffffffffffffffffffffffffffffffff :=
    walk step 320 h18241 (by decide +kernel)
  have h18881 : State a 18881 18801 M18881 0x8200000000020808228aa8aaaaa8aaaaabaeabeabeffaaaeffffaffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h18561 (by decide +kernel)
  have h19201 : State a 19201 19195 M19201 0x82208008200aa0aaaa8aa2aa8aeaaaaaaaaafbfeabffffefffefffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h18881 (by decide +kernel)
  have h19521 : State a 19521 19501 M19521 0x208020aa828aaa8aaaaaaaababaeabaefabaaebbfbffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h19201 (by decide +kernel)
  have h19841 : State a 19841 19815 M19841 0x802280aaaa2aaaaaaaaaaaaaaeaabaaebeebfeffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h19521 (by decide +kernel)
  have h20161 : State a 20161 20097 M20161 0x202000008882aaa0aaaaaaa2aaaafaaaaaafbbaafeebefffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h19841 (by decide +kernel)
  have h20481 : State a 20481 20429 M20481 0xa2000a0aaa28822aaa8aaaaaaaaaaaaafabfbbafeffffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h20161 (by decide +kernel)
  have h20801 : State a 20801 20864 M20801 0x8280002008a02a8a8aaaaaaaaaaaaaaabaaaefeaffaffbfffffeffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h20481 (by decide +kernel)
  have h21121 : State a 21121 21053 M21121 0x2080020000028822aaaaaaa28aaaaaaaaaaeabbbaaabfffeeffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h20801 (by decide +kernel)
  have h21441 : State a 21441 21383 M21441 0x80020082202aa02aaaaaaaa8aaaaaaaaaaaebefeaffbbffffffbffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h21121 (by decide +kernel)
  have h21761 : State a 21761 21701 M21761 0x88a2aaa2aaaaaaaaaaaaaaaaaefabebbeffbbafffffeffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h21441 (by decide +kernel)
  have h22081 : State a 22081 22122 M22081 0x8000000000000028000080008a02a2aaaaaaaaaaaaaaaaaaaaaabbbffffffbfffeffbffffffffffffffffffffffffffffffffffff :=
    walk step 320 h21761 (by decide +kernel)
  have h22401 : State a 22401 22482 M22401 0x20022828a0882a22aaaaaaaaaaaaaaaaaebaeeeaefbffbfffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h22081 (by decide +kernel)
  have h22721 : State a 22721 22607 M22721 0xa2a82aaa8aaaaaa8aaaaaeaaaaabeebbeebafbffbefffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h22401 (by decide +kernel)
  have h23041 : State a 23041 22967 M23041 0x820020000082aa0aa2aaaaaaaabaa8baaaaaaaaeaafeffbfffefffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h22721 (by decide +kernel)
  have h23361 : State a 23361 23355 M23361 0x200800202288a08a2aaaaaa2aaaaeaaaaaaaebeaabfabffebfffffffffffbfffffffffffffffffffffffffffffff :=
    walk step 320 h23041 (by decide +kernel)
  have h23681 : State a 23681 23635 M23681 0x8000000002288a2a2aaaaaaa2aaaaaaaaaabaeaebbabfbbfafffffffffffbffffffffffffffffffffffffffffffff :=
    walk step 320 h23361 (by decide +kernel)
  have h24001 : State a 24001 23945 M24001 0x80000000008080aaaaaa8aaaaaaaabaaaeaaaeaaaafaaeffaffffffeffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h23681 (by decide +kernel)
  have h24321 : State a 24321 24259 M24321 0x8008022008202a28228aaaaaaaaaaaaaaaaabaaeebaeebbfffeffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h24001 (by decide +kernel)
  have h24641 : State a 24641 24551 M24641 0x20200022aa2aaa2aaaaaaaaaaaaaaeaaaeefaafffbbbefffbffbffffffffffffffffffffffffffffffffffff :=
    walk step 320 h24321 (by decide +kernel)
  have h24961 : State a 24961 24937 M24961 0x20000020808a0802a22aaaaaaaaaaaaaaabaaaaaabefffeeffbfefefefffffffffffffffffffffffffffffffffffff :=
    walk step 320 h24641 (by decide +kernel)
  have h25281 : State a 25281 25205 M25281 0x8000000028008008020aaaaaaaaaaaaaaaabaaaaaaebbebaebbfbfffeffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h24961 (by decide +kernel)
  have h25601 : State a 25601 25569 M25601 0x80020080020aa0822aaa8aaaaaaaaaaaaaabaebeabeebfffaebbfffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h25281 (by decide +kernel)
  have h25921 : State a 25921 25833 M25921 0x2000000028888a28a28aaaaaaaaaaaaaaaaaaaaabbbaffbffbfffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h25601 (by decide +kernel)
  have h26241 : State a 26241 26127 M26241 0x800000000000080228a28000208a28aaaaaaaaaaaabaaaabaabaaabeebfffffbffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h25921 (by decide +kernel)
  have h26561 : State a 26561 26461 M26561 0x80080022082a0028222aaaaaaaaaaaaaaaaaabfaaafbefbffbabffbfffefffffffffffffffffffffffffffffffffff :=
    walk step 320 h26241 (by decide +kernel)
  have h26881 : State a 26881 26835 M26881 0x80088000a8aaa8aaaaaaaaaaaaaaaaaaeaaebefebefafbfffbfbfffffffffffffffffffffffffffffffffffff :=
    walk step 320 h26561 (by decide +kernel)
  have h27201 : State a 27201 27151 M27201 0x8000000a000080aaaaab2aaaaaaaaaaaaaaaaaaebeaafebfefefbeffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h26881 (by decide +kernel)
  have h27521 : State a 27521 27461 M27521 0xa022200088888a8aaaaaaaaaaabaaaaaaaaeaaabebffbaffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h27201 (by decide +kernel)
  have h27841 : State a 27841 27781 M27841 0x2000a822a282a2aaa2aaaaaaaaaabbaaaaaaefbbeeafebeffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h27521 (by decide +kernel)
  have h28161 : State a 28161 28077 M28161 0x88000000802a0a82aaaa8a8aaaaaaaaaaa8abaeffaaabfaaefbfffefffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h27841 (by decide +kernel)
  have h28481 : State a 28481 28381 M28481 0x208008282a08a89aaaaaaaaaabaaaaaaaababaaefbbbfeebbfffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h28161 (by decide +kernel)
  have h28801 : State a 28801 28791 M28801 0xa22080288aaaa0aaeaaaaa8aaeaaaaaabaeeababaffbfefeffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h28481 (by decide +kernel)
  have h29121 : State a 29121 29119 M29121 0x8000800a20aa288a8aaaaaaaaaeaaaaaaaaaabaaaebbffffffeffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h28801 (by decide +kernel)
  have h29441 : State a 29441 29413 M29441 0x80800200000a82022a88a08aaaa2aaa8aaaaa8abaaafbeeaaabffabfffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h29121 (by decide +kernel)
  have h29761 : State a 29761 29685 M29761 0x800000000088022088a2a2aaaaaaaaaaaaaaaaebeaaeaaaeaeffefffbffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h29441 (by decide +kernel)
  have h30081 : State a 30081 30005 M30081 0x20000220000a0a88aaaaa2aaaaa8aaaaaaaaaaababaafaffeffeffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h29761 (by decide +kernel)
  have h30401 : State a 30401 30359 M30401 0x2880a80aa8aaaaaaaaaaaaaaaaafaaaeaeabebebfbffffbfefffffffffffffffffffffffffffffffffffff :=
    walk step 320 h30081 (by decide +kernel)
  have h30721 : State a 30721 30697 M30721 0x800080802008880282a8aa2aa8aaaaaaaaaabaaaaaaeeabaeffeffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h30401 (by decide +kernel)
  have h31041 : State a 31041 31003 M31041 0x20020082208aaa2aaaaaaaaaaaaaaaaaaafaabaaeeffbfbfffffbfffffffffffffffffffffffffffffffffffff :=
    walk step 320 h30721 (by decide +kernel)
  have h31361 : State a 31361 31434 M31361 0x800000000002022002282a8a0aaaaaaaaab2aaaaaaaaaebaabbaefbfefbefffefffffffffffffffffffffffffffffffffffff :=
    walk step 320 h31041 (by decide +kernel)
  have h31681 : State a 31681 31756 M31681 0x20000220808a20a2a8aaa2aa2aaaaaaaaaaaaaaaaaafbebffbfffbffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h31361 (by decide +kernel)
  have h32001 : State a 32001 32056 M32001 0x80a8002a2080a22aaa2aaaaaaaaaaaaaaaaaaaaebbffffefeffffeffeffffffffffffffffffffffffffffffffff :=
    walk step 320 h31681 (by decide +kernel)
  have h32321 : State a 32321 32402 M32321 0x280002028a0a0880aaa2aaaaaaaaaaaaaaaaaeaaafafbbfbeffffffefffbfffffffffffffffffffffffffffffffff :=
    walk step 320 h32001 (by decide +kernel)
  have h32641 : State a 32641 32607 M32641 0xa22a28a2aa2aaa2aa2aaaaaaaaabafaeebaabffbbaeeffffbeffffffffffffffffffffffffffffffffffff :=
    walk step 320 h32321 (by decide +kernel)
  have h32961 : State a 32961 32895 M32961 0x8220802202aaaaa2aaaaaaaaaaaaaaaababbeaaafbbafbfffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h32641 (by decide +kernel)
  have h33281 : State a 33281 33205 M33281 0x2800820a822aaaaaaaaaaaaaaaaaaaaa2aaeaaefeffebefffffffefffffffffffffffffffffffffffffffffff :=
    walk step 320 h32961 (by decide +kernel)
  have h33601 : State a 33601 33523 M33601 0x2000000028a8a0aaaaaaaaaaaaaaaeaaaaaabaeaeebaafefeffffffffbffffffffffffffffffffffffffffffffff :=
    walk step 320 h33281 (by decide +kernel)
  have h33921 : State a 33921 33871 M33921 0x8282a228aa2aaaaaaaaaaaaaaaaaaaaabeebbfbfefeeefffefffffffffffffffffffffffffffffffffffff :=
    walk step 320 h33601 (by decide +kernel)
  have h34241 : State a 34241 34197 M34241 0x200a28a2aa2aa8aaaaaaaaaaaaaaaaaafeaebeffeaafffeffefffffffffffffffffffffffffffffffffffff :=
    walk step 320 h33921 (by decide +kernel)
  have h34561 : State a 34561 34491 M34561 0x202a0222aaa88aaaaaa2eaaaaaabaaaaaaabbeabffbfbaffbfffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h34241 (by decide +kernel)
  have h34881 : State a 34881 34783 M34881 0x20008000000000080a00800828aaaa2aaaaaaaaaaaaaabaaafbeaeaebfbbfebeffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h34561 (by decide +kernel)
  have h35201 : State a 35201 35099 M35201 0x22002000a828aaa2a28aaaaa2aaaaaaaaaaaafeaababefaffffffffffffbffffffffffffffffffffffffffffffff :=
    walk step 320 h34881 (by decide +kernel)
  have h35521 : State a 35521 35483 M35521 0x800880022aa20288aaaaaaa2aaaaaaaaaaaafabeaabbafbefbffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h35201 (by decide +kernel)
  have h35841 : State a 35841 35787 M35841 0x800000000802802aa20aa8aaaaaaaa2aaaaaaaaaaaeaeebbfbaffefbfffefffffffffffffffffffffffffffffffffffff :=
    walk step 320 h35521 (by decide +kernel)
  have h36161 : State a 36161 36059 M36161 0x2080200aa2a828aaaaaaa2aaaaaaaaaaaabaeaaafaffbfffeffeffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h35841 (by decide +kernel)
  have h36481 : State a 36481 36411 M36481 0x2000000008288280a8a28aaaa8aaaaaaaaa8aaaaabbabfebbeebbbffffeffefffffffffffffffffffffffffffffffffff :=
    walk step 320 h36161 (by decide +kernel)
  have h36801 : State a 36801 36741 M36801 0x80200008aaaaaa2aaaaaaaaaaaaaaaaaaeabbabaebfaffffeffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h36481 (by decide +kernel)
  have h37121 : State a 37121 37047 M37121 0x20000000000a08a2a028aa82aaaaaaaa2aaaabaaeaeeaaaaafffbaeffffeffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h36801 (by decide +kernel)
  have h37441 : State a 37441 37345 M37441 0x2000802228aa8aaaaaa2aaaaaaaaaaaaeaaaeaafbbebbfafffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h37121 (by decide +kernel)
  have h37761 : State a 37761 37874 M37761 0x2200020000000008a82a2aaaa28aaaaaaaaabaaaaabaaaaaefebaebfffffbffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h37441 (by decide +kernel)
  have h38081 : State a 38081 38110 M38081 0x800008a080082aaa2aaa2aaaaaaaaaaeaaaeabaabbbabaafaefffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h37761 (by decide +kernel)
  have h38401 : State a 38401 38474 M38401 0x200008000a2020aa8aaaaaaaaaaaaaaaaaaaaaaaababbfafbbffffffffffffffffffbfffffffffffffffffffffffff :=
    walk step 320 h38081 (by decide +kernel)
  have h38721 : State a 38721 38798 M38721 0x8000000080222aa2a8aa2aa8aaaaaaaaaaaaaaabbaaeabaffeaffbfffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h38401 (by decide +kernel)
  have h39041 : State a 39041 39116 M39041 0x800000020020020a80a88aa88aaaaaaaaaaaaaaaaaaaafeebebbabfefbffffffeffffffffffffffffffffffffffffffffff :=
    walk step 320 h38721 (by decide +kernel)
  have h39361 : State a 39361 39456 M39361 0x202000000802800a20aa2a22aaaaaaaaaaaaabaaaaaaafaaaffafffebfefffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h39041 (by decide +kernel)
  have h39681 : State a 39681 39591 M39681 0x8000000008002020288aaa0aaaaaaaaaaaaaaaaaaaaaaaeeaafbeefffffffefffffffffffffffffffffffffffffffffffff :=
    walk step 320 h39361 (by decide +kernel)
  have h40001 : State a 40001 39937 M40001 0x80000a02a22aaaaa2aaaaaaaaaaaaaaaaaabaafbbfbbaeffeffffbffffffffffffffffffffffffffffffffffff :=
    walk step 320 h39681 (by decide +kernel)
  have h40321 : State a 40321 40263 M40321 0x80002882828aaaa2aaa8aaaaa8aaaaaaaeaaaaabebbeffeefeffffffbffffffffffffffffffffffffffffffffff :=
    walk step 320 h40001 (by decide +kernel)
  have h40641 : State a 40641 40569 M40641 0x808008828a88208aa8aaaaaaaaaaabaaaaaaaaeaeafabfafefffefffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h40321 (by decide +kernel)
  have h40961 : State a 40961 40871 M40961 0x80020000020a8aa8aa88aaaaaaaaaaaaaaaaaabaaeaaafafffffbeffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h40641 (by decide +kernel)
  have h41281 : State a 41281 41207 M41281 0x20000a088280a202aa2aa2aaaaaaaaaabaaaaaabaafaaaefffbffbbfffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h40961 (by decide +kernel)
  have h41601 : State a 41601 41491 M41601 0x8280022020a8aaa8aa2aaaaaaabaaaaaaaaaaaabbfeffabefbeffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h41281 (by decide +kernel)
  have h41921 : State a 41921 41843 M41921 0x200000020a80a0a2a8aaaaaaaaaaaaaaaaaaababeaeaabbffbfffffeeffffffffffeffffffffffffffffffffffffff :=
    walk step 320 h41601 (by decide +kernel)
  have h42241 : State a 42241 42183 M42241 0xa002a0aa802a8a8aaaaaaaaaaaaaaaaaaaeaaaebfbffeffffbffffbffffffffffffffffffefffffffffffffff :=
    walk step 320 h41921 (by decide +kernel)
  have h42561 : State a 42561 42485 M42561 0x2800820aa8aaaaaaaaaaaaaaaaaaaaaaaababbabafebffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h42241 (by decide +kernel)
  have h42881 : State a 42881 42761 M42881 0x220282008208802288aaaa2a88aaa8aaaaaaaaaaeaafababffaffbffffffbffeffffffffffffffffffffffffffffffff :=
    walk step 320 h42561 (by decide +kernel)
  have h43201 : State a 43201 43131 M43201 0x8002208200a8aaaa28aaaaaaaa8aaaaaaaabbeabeaaefffbbaeffffffffffeffffffffffffffffffffffffffffff :=
    walk step 320 h42881 (by decide +kernel)
  have h43521 : State a 43521 43449 M43521 0x80000000020208aa2a0aa28aaaaaaaaaaaaaaaaababaaaeaefabfbfffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h43201 (by decide +kernel)
  have h43841 : State a 43841 43753 M43841 0x208a08a88a08aa8a8aa8aaaaaaaaaabaaaafeaaafeaffafbfffefbffffffffffffffffffffffffffffffffffff :=
    walk step 320 h43521 (by decide +kernel)
  have h44161 : State a 44161 44085 M44161 0x800080200000000828a208a0a2aaaaaaaaaaaaaaabaaabaaaabbbbbafbfffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h43841 (by decide +kernel)
  have h44481 : State a 44481 44385 M44481 0x8200280a82a8a22aaaaaaaaaaaaaaaaaaaabaaebaeabfbffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h44161 (by decide +kernel)
  have h44801 : State a 44801 44717 M44801 0x88208a08aa22aaa22aaaaaaaaaaaaaaaebbbabaaebebfebffbfffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h44481 (by decide +kernel)
  have h45121 : State a 45121 45125 M45121 0x80202a88a8aa2a2aaa2aaaa3aaa2aaaaaaaaaabaabfffbbbffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h44801 (by decide +kernel)
  have h45441 : State a 45441 45363 M45441 0x2028200822828aaaaaa8aaaaaaaaaaaaaabaabafebfaafbbffaffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h45121 (by decide +kernel)
  have h45761 : State a 45761 45675 M45761 0x200000000000000020228000080a2a0a0aaaaaaaaaaaaaaaaaeaaaaeebabfbfaefbffafffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h45441 (by decide +kernel)
  have h46081 : State a 46081 45989 M46081 0x2000000000000000000000008a800200a8aa2aa28aaaaaaaa8aaaaaabaaaabbeaafeefbffffffffffeffffffffffffffffffffffffffffffff :=
    walk step 320 h45761 (by decide +kernel)
  have h46401 : State a 46401 46371 M46401 0x8008200a22a2aaaaaaaaaa2aaabaaaaaebaaeaaaaefbefeeffefffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h46081 (by decide +kernel)
  have h46721 : State a 46721 46667 M46721 0x802800aa8aaaaa2aaaaaaaaaaaaaaaaaaaabebbebbffeffffffbbfffffffffffffffffffffffffffffffffff :=
    walk step 320 h46401 (by decide +kernel)
  have h47041 : State a 47041 46939 M47041 0x80020208a28aaaaaa2aaaaaaaaaaaaaaaaeaaaaabebbfbffffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h46721 (by decide +kernel)
  have h47361 : State a 47361 47289 M47361 0x20800a80a80082aaaaaa2a2aaaaaaaaa8aaaaaaaafbaafebfffffefffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h47041 (by decide +kernel)
  have h47681 : State a 47681 47571 M47681 0x28802082228aa2aaa8aaaaaaaaaaaaaaaaaeeabeeaabffffbffffbffffffffffffffffffffffffffffffffffff :=
    walk step 320 h47361 (by decide +kernel)
  have h48001 : State a 48001 47943 M48001 0x200000a000022aa8aaaaaa2aaaaaaaaaaaebaaaaeaaeaaebfeffffefffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h47681 (by decide +kernel)
  have h48321 : State a 48321 48277 M48321 0x8020208288aaa2aa2aaaaaaaaaaaaabaaabbaeabffbebffafeffeffffbffbfffffffffffffffffffffffffffff :=
    walk step 320 h48001 (by decide +kernel)
  have h48641 : State a 48641 48585 M48641 0x80282aaaa28aea2aaaaaaaaaaaaaaaaaebababbaebffbfffeffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h48321 (by decide +kernel)
  have h48961 : State a 48961 48913 M48961 0x800000000802022880aaa8a8aaaaaaaaaaaaaaabaeaababbeafbffaefbffbfffffffffffffffffffffffffffffffffffff :=
    walk step 320 h48641 (by decide +kernel)
  have h49281 : State a 49281 49215 M49281 0x20222a82822a2aa8aaaaaaaaaaaaaaaabaaaaabbffbeeffffefffffffffbfffffffffffffffffffffffffffff :=
    walk step 320 h48961 (by decide +kernel)
  have h49601 : State a 49601 49537 M49601 0x800000020a20202808b8a2aaaaaaaaaaaaaaaaaaaababbebaefeebffffeefffffffffffffffffffffffffffffffffffff :=
    walk step 320 h49281 (by decide +kernel)
  have h49921 : State a 49921 49857 M49921 0x20000000800000022222aa28aaaaaaaaaaaaaaaaaaaabaeabefbafbbfbefefffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h49601 (by decide +kernel)
  have h50241 : State a 50241 50322 M50241 0x80020000000800020a0a2a2aaa8aaaaa8aaaaaaaaaaaaaaeaaaaeeffbfeffffffffffffffffffffffffffffffffffffffffff :=
    walk step 320 h49921 (by decide +kernel)
  have h50261 : State a 50261 50328 M50261 0x8002002000882882aa0aaaaaaa8aaaaaaaaaeaaaaeaababebbaeffffbfffffffffffffffffffffffffffffffffffffff :=
    walk step 20 h50241 (by decide +kernel)
  exact h50261

theorem small : ∀ a : ℕ → ℕ, a 1 = 1 →
    (∀ i, 1 ≤ i → IsLeast {y | Eligible a i y} (a (i+1))) →
    ∀ m : ℕ, 1 ≤ m → m ≤ 50000 → ∃ j ∈ Icc 1 55000, a j = m := by
  intro a ha step m hm hm'
  have start : State a 1 1 M1 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
    have e : 2^261-1 = (0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff : ℕ) := by decide +kernel
    rw [← e]
    exact init ha
  exact conclude (initialSegment step start) hm hm'
end GreedyTest

theorem OMA.solution : OMA.R_mo_481310_R1.H1 := GreedyTest.small
