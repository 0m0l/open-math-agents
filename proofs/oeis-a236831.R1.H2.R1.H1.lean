import OMAReductions.R_oeis_a236831_R1_H2_R1

-- The rank certificate below adapts @SkylerIreland's wheel and gap count in
-- proofs/oeis-a246810.R1.H1.lean, with a regenerated table and adjusted bound.
namespace IntervalRanks

open OMA.S_oeis_a236831

def wheel : ℕ := 0x71864253b6affa79c2ea1bc52a6a1d446ca57e6ffc4196e88af1b894823817f63f40c910e81fcc940000000000000000000

theorem wheel_eq : wheel = Nat.factorial 80 := by decide +kernel

def flag (n : ℕ) : ℕ :=
  if n ≤ 80 then if n.Prime then 1 else 0
  else if n.gcd wheel = 1 then 1 else 0

theorem flag_eq (n : ℕ) (hn : n < 81^2) :
    flag n = if n.Prime then 1 else 0 := by
  by_cases h : n ≤ 80
  · simp only [flag, if_pos h]
  · have eqv : n.Coprime wheel ↔ n.Prime := by
      rw [wheel_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1)]
      constructor
      · intro hmin
        by_contra hnp
        have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
        have hle : 81^2 ≤ n.minFac^2 := Nat.pow_le_pow_left (by omega) 2
        omega
      · intro hp
        simpa [hp.minFac_eq] using (show 80 < n by omega)
    simp only [flag, if_neg h]
    change (if n.Coprime wheel then 1 else 0) = _
    simp only [eqv]

def countInterval (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => countInterval base k + flag (base+k)

theorem count_add_interval (base k : ℕ) (h : base+k ≤ 81^2) :
    Nat.count Nat.Prime (base+k) = Nat.count Nat.Prime base + countInterval base k := by
  induction k with
  | zero => simp [countInterval]
  | succ k ih =>
    rw [Nat.add_succ, Nat.count_succ, ih (by omega), countInterval,
      flag_eq _ (by omega), Nat.add_assoc]

/- Each word packs 64 consecutive primes, least-significant field first. -/
def primeAtBlock : ℕ → ℕ
  | 0 => 0x26e04cc092811b02320454087810d020e040407d80f101de03a407280e301be034c06380c5018202fc05a80b3015a029c051809d012e02540458089010601fc038806d00d6019c032806100b2014c0278049008e010c01e803b006a00bc0158029004a007c00e801700260044006800b000e00140018002
  | 1 => 0x59e0b1415e82b305560a94150829505260a341438283050209dc135826904ca097c12c825704a2092c120823b047208cc1168223043a082c10481fd03ee07cc0f581e703be074c0e781cd039207040dd81b7036206bc0d281a3033206440c6818502fe05ec0ba816f02ce05840ae815b02a2052c09e8139
  | 2 => 0x916120423f846908c6117422a844f08921114221843f085a109c212841b0832103c204840707fa0fec1fa83f107ca0f7c1eb83d107960f1c1dc83b3075a0ea41d08397071e0e2c1bb837306e20db41af835b06b20d541a3833d06760cdc19a832b06520c74189830506020be417a82ef05ce0b8c16e82d7
  | 3 => 0xca6193432486470c8218f4317862b0c46187c30b86110c1a181c2fd85f30bce176c2ea85d10b9e172c2e485bf0b6616b42d585a70b3e16642ca85930b1e16042bb85650aba155c2a8852f0a52149c28d85170a2a144428585090a0613fc27e84eb09c2135426784cd098e130425e84b10952128c24e8493
  | 4 => 0x10a2210441f88331052209c4118821102a203c40287f70fda1fac3f087db0fa61f3c3e687c90f861eec3da879f0f3a1e343c587790ee61db43b087570eaa1d443a7874b0e8a1cdc393871f0e261c2437e86fb0dee1bc436f86d90da61b3436286bb0d721ab435186a10d3a1a14341867f0cf2199432d8655
  | 5 => 0x14c2295c5248a3d147228c45108a1f142627f44fb89f513de27ac4f189d9138e26b44d489a31336263c4c4898512ee25c44b5895f12b225544a7894d1292250c49a892f12562494491891d120e241447c88f511de23a447088dd11b6232c46188bf117a22b4452889f1136220c438886910be217442c8853
  | 6 => 0x18be316c6208c31185e30946088c0b180e2fec5fa8be917c22f745e78bcb17862ee45db8b9b17322e4c5c68b8916f62dbc5b28b5d16ae2d445a38b3f165a2ca45918b1b162a2c445818af315e22bb45738ae515b22b3c5608abd156a2aac5548a9f15322a5c5498a8b150a2a0453f8a7b14ea29bc5338a63
  | 7 => 0x1cae392c71d8e351c5e389c7108e1d1c2e38246ff8dfd1be6379c6f28ddb1baa374c6e68dc91b8e36f46db8dab1b4636346c58d871b0a36046bc8d691aaa353c69f8d3d1a5a34ac6908d1f1a26343c6818d0119f633dc6788ceb19ca338c6638cbb197232d46598c9d192a32446448c8318ee31cc6368c61
  | 8 => 0x20e641a4828903f207a40e481590252042407c80790031ffa3fec7f78fe91fb23f4c7e88fbb1f6a3ecc7d68fa71f463e847ca8f7f1ed63d9c7ad8f591ea63d3c7a68f471e863cc47948f251e2e3c347858f071df23bbc7768edb1daa3b447618eb91d6e3ac474d8e951d1e3a1c73e8e751ce239ac72e8e59
  | 9 => 0x251e49f493c927324e2497c9299247248248dc918922b2452488c90f921d241a47ec8fa91ef23ce475c8e891c5238646ac8d391a52342466c8c69183230245bc8b4916322be45648a39145227244b489391152216441487e90f321e2439c86490c1217642c485790a5214642748499091210e421483d9079
  | 10 => 0x297a52dca5894a1293e5264a46947528e251bca359459289a5114a1d9433285e5084a0d93ff27f24fcc9f693eb27be4f649ea93c327764ebc9cf939d27264e449c5938727024dec9b6936926ce4d749ab934f26924d149a19337265a4c9c98c930d260e4bf496f92d1259a4b0495f92b9256a4acc9579297
  | 11 => 0x2db25b4cb6796c32d7a5ad4b5796a92d3e5a5cb4996752cde59b4b3496552c9e5914b1e96392c665894b0d96192c2a584cb0796092c0e57dcaeb95cd2b8a5704add95b52b36565cac8958f2b0655fcabe956b2ace5594aaf95492a865504a9e95372a5654a4a92951f2a2e5444a85950529ce538ca6a94cb
  | 12 => 0x5b94b7096db
  | _ => 0

def primeAt (j : ℕ) : ℕ :=
  (primeAtBlock (j/64) >>> (15*(j%64))) % 32768

def Step (j : ℕ) : Prop :=
  let p := primeAt j
  let q := primeAt (j+1)
  p < q ∧ q < 81^2 ∧ flag p = 1 ∧ flag q = 1 ∧
    countInterval p (q-p) = 1

private instance (j : ℕ) : Decidable (Step j) := by
  unfold Step
  infer_instance

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem steps : ∀ i : Fin 770, Step i.val := by decide +kernel

theorem prime_count (i : ℕ) (hi : i ≤ 770) :
    Nat.count Nat.Prime (primeAt i) = i := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    obtain ⟨hlt, hq, _, _, hgap⟩ := steps ⟨i, by omega⟩
    change primeAt i < primeAt (i+1) at hlt
    change primeAt (i+1) < 81^2 at hq
    change countInterval (primeAt i) (primeAt (i+1)-primeAt i) = 1 at hgap
    have hadd := Nat.add_sub_of_le hlt.le
    have h := count_add_interval (primeAt i) (primeAt (i+1)-primeAt i) (by omega)
    rw [hadd, hgap, ih (by omega)] at h
    exact h

theorem nth_eq (j : ℕ) (hj : j < 770) :
    Nat.nth Nat.Prime j = primeAt j := by
  obtain ⟨hlt, hq, hp, _, _⟩ := steps ⟨j, hj⟩
  change primeAt j < primeAt (j+1) at hlt
  change primeAt (j+1) < 81^2 at hq
  change flag (primeAt j) = 1 at hp
  have hprime : (primeAt j).Prime := by
    by_contra hn
    simp [flag_eq _ (hlt.trans hq), hn] at hp
  have hc := prime_count j hj.le
  simpa only [hc] using Nat.nth_count hprime

-- The gcd test rules out every possible small prime factor at once.
private def primeOK (b p : ℕ) : Bool :=
  decide (1 < p ∧ p ≤ b^2 ∧ Nat.gcd p (Nat.factorial b) = 1)

private theorem primeOK_sound {b p : ℕ} (h : primeOK b p = true) : p.Prime := by
  obtain ⟨hp, hb, hg⟩ := of_decide_eq_true h
  have hm : b < p.minFac := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hg
  by_contra hn
  have hf := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  nlinarith

def offsetBlock : ℕ → ℕ
  | 0 => 0x1045e0fc5c52c5a4043a51c560dc3650c521443213dc8135004ec4a0ac2a11c4609c2610cea3a4e8084e60f43c074e23852837c1805c160cce604c120bc2e0b42c0340c345a2024084542401422354d4
  | 1 => 0x2048001c7e1f58a1ec7a25c78615481d5461cc901c4701bc8c22c6c4c4881a4864e46619464205284cc7e17c5e48c7a16c5a1645815d1c46c544947045c6e5755c1346a1a44a19c48194641146210d7a
  | 2 => 0x64c1805c461144436412104102dc3e034d23443a02408334060d4342acaa0c4300bc2e30c2c28c2a0a5c02f49e2742426c220842025c96076fe24c1a0641805c8e2ac1404c1265c8803c0e52ca220c82
  | 3 => 0x4040400c86154843ec82205163dc7e1347c12c4a3c4486d44642c7410c7241c701bc3e1b43c4046a1a4e037c663ec3418de8364303d4f41742c0ac5a0a4d065426154243a4221442031c4e3159606e18
  | 4 => 0xac840bd2a0b6361fc2a08c7c2ac202a41e1dc2206c1a4e4180741c054141b41226c161a40e034124346403d281840623c5e2340822c5a
  | _ => 0

def offset (j : ℕ) : ℕ :=
  (offsetBlock (j/64) >>> (10*(j%64))) % 1024

def Row (j : ℕ) : Prop :=
  let q := offset j
  let p := 3001 + j - q
  0 < q ∧ q ≤ 766 ∧ primeOK 60 p = true ∧ primeOK 60 (p+2) = true ∧
    primeOK 100 (p + primeAt (q-1) + 1) = true

private instance (j : ℕ) : Decidable (Row j) := by
  unfold Row
  infer_instance

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem rows : ∀ j : Fin 300, Row j.val := by decide +kernel

end IntervalRanks
open IntervalRanks OMA.S_oeis_a236831

theorem OMA.solution : OMA.R_oeis_a236831_R1_H2_R1.H1 := by
  intro n hl hh
  let j : Fin 300 := ⟨n-3001, by omega⟩
  let q := offset j.val
  obtain ⟨hq,hb,hp,ht,hf⟩ := rows j
  change 0 < q at hq
  change q ≤ 766 at hb
  have hn : 3001 + j.val = n := by dsimp [j]; omega
  have hp' := primeOK_sound hp
  have ht' := primeOK_sound ht
  have hf' := primeOK_sound hf
  refine ⟨3001 + j.val - q, q, hq, by omega, hp', ht', ?_⟩
  rw [show prime q = primeAt (q-1) from nth_eq _ (by omega)]
  exact hf'
