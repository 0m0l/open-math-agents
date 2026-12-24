import OMAReductions.R_oeis_a099154_R1

-- Reduction oeis-a099154.R1.H1.R2 of step oeis-a099154.R1.H1
-- Credit: @bravehon8690

namespace OMA.R_oeis_a099154_R1_H1_R2


/- A099154, first interval conjecture. The reduction of @Ciphore
separates the two thresholds. Here 901 intervals are certified directly.
The two uniform estimates below are conjectural. -/
open Finset
open OMA.S_oeis_a099154

lemma prime_factorial {x n : ℕ} (lo : 1 < x) (hi : x ≤ 1024^2) (dv : x ∣ n)
    (hc : Nat.gcd (Nat.factorial 1024) n = 1) : Nat.Prime x := by
  by_contra np
  have h := (Nat.minFac_sq_le_self (by omega : 0 < x) np).trans hi
  have h' : x.minFac ≤ 1024 := by
    by_contra! h'
    nlinarith
  have pr := Nat.minFac_prime lo.ne'
  exact pr.ne_one (Nat.eq_one_of_dvd_coprimes hc (Nat.dvd_factorial pr.pos h')
    ((Nat.minFac_dvd x).trans dv))

/-- One 11-bit offset per square. Check both endpoints by a single gcd. -/
lemma read_cert (z k : ℕ) (lo : 123 ≤ k) (hi : k < 1024)
    (cert : (List.range 901).all (fun i =>
      let t := 123+i
      let p := t^2 + ((z >>> (11*i)) % 2048)
      decide (p+2 < (t+1)^2 ∧ Nat.gcd (Nat.factorial 1024) (p*(p+2)) = 1)) = true) :
    1 ≤ twinPrimesInSquareInterval k := by
  have e := of_decide_eq_true (List.all_eq_true.mp cert (k-123)
    (List.mem_range.mpr (by omega)))
  rw [show 123+(k-123)=k by omega] at e
  let p := k^2 + ((z >>> (11*(k-123))) % 2048)
  have low : k^2 ≤ p := Nat.le_add_right _ _
  have up : p+2 < (k+1)^2 := e.1
  have l : 1 < p := by nlinarith only [lo,low]
  have u : p+2 ≤ 1024^2 := by nlinarith only [hi,up]
  apply card_pos.mpr
  exact ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨low,by omega⟩, up.le,
    prime_factorial l (by omega) (dvd_mul_right p (p+2)) e.2,
    prime_factorial (by omega) u (dvd_mul_left (p+2) p) e.2⟩⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma finite_range (k : ℕ) (lo : 123 ≤ k) (hi : k < 1024) :
    1 ≤ twinPrimesInSquareInterval k := by
  apply read_cert 0x441fa298178ee0321102d8d6106070578804be8e0448941be0e00c88e0e22501281a1460e80289a03e1881b81030a0704e8080020887a85815e1883083a3a64a82d8d40f2208388100da0500383a3165683c90406e0e84a80a00e1107e81602e3400c86e0c2118e39240b617078864046118308b00920d02f84c032260398580ca7c07e8200b61783e8521765780082838e0d09389806e2385398403e1106681608e0101e8023922084a86a15e008068340820e83086200e028088761be0800c83a06a040c6814056208508e815e1b8758461a202806a001460b8059a20aa0500082e0a60582d8a401a4302693c04a188248761427182d8800322505986a04a008c38221062f82489e45e190d48be01a3f81e8821360407898e1460e82082e15e1e8848d01ba0b8218bc10a0880283a0c22480393c0e20a0578380aa160028101a60682a9721d2298008080320700e8760fe0f82d84c08e2383081a16a3b81184606e0b05183405e1301288c06e0e82081046a0080683a0220e8038f20b60401a8280560201e81c09a1d89382c0561c01190c062200848640a63d00c8200921300e8100fe2781b9960e2340428aa0621602690603e1580083a2621900082600e058148b807a170518462f216003916002238058a004a1100980a3161180c83815e430298100c20201288200a2b015a6022a2f81786a0aa0205787008e238158bc0624300b81607a1e80f8e802e1d82d86e10a0e811810002080218b21f63400c8aa01a0b80b8340ce0502783a0822501580e15e2082f8281522483f8ca02e010339160320282c83a00e0804881008e148308621160a04787010a038008ac33a0b83f88c1ee0e82081012e0080c83a09a0a00385003e3582987604a0e01284615a1c04290a03e5984781009e158068940526e8068620c20701780a31a2786688e0fa0a0248802424000b83a0ce4a04287006a0e81e81a182028118162961880382e0b20a0158aa12e2680b89466e0e0188820e20e8338680f2118358b213a1b806a080160401e8260aa1185086a0320087887c1d20700386e0020408f9480561701b87014e2501e88006e0a0118ac07a0080c810112298518020323100b81c15e320008a62b62b08781a3b62380b83a0022483980a02e1f01580200e2f80884604a200428c400a2f8038562ba070448340021e82d8760461300f8922ae070298221221e86f81027a0401584407a1306b8ca00e5780380a0be0703c8020b6118088e20623b00389402e0d00f8080860b80e83a04a2783c8ca17e2806c8b00022502091806e0f82481609a3e8008622c60d00b81615e0803083a05e0b8428200022387d8340fe0680384c046070428200560a00b81009e4d02a83a0821a8158021460400887600e0c80685e0be1482188009e0a0898640ce0e00683a0460401292810a190298520b6140398a61121a81b8260aa268148160861584e83a00a0e80080207a2382981c3562001b88e1061002d80204a0705f8460860983c86a1421c0248bc002190298be06e4282a80a05e0400389e10a0e80b82e0323685780a03a1901b8320320b847816056068128e202e1c00f8d406e0e81182e00e0203385206a088578620320a00581004a0f8338d60e21482a8920f20281a81c0320381b87000a0280081401a430118520322003083a052118428020020880581c0860203083a0462380c81a0020e82081c0020202180a01604066808 k lo hi
  decide +kernel

/-- If a sifted endpoint is composite, the cofactor must be prime too. -/
lemma near_factors {k n : ℕ} (hk : 123 ≤ k) (lo : k^2 < n) (hi : n < (k+1)^2)
    (sift : k-k/24 < n.minFac) (bad : ¬ Nat.Prime n) :
    n.minFac ≤ k ∧ Nat.Prime (n/n.minFac) := by
  have pos : 0 < n := by omega
  have p2 : 2 ≤ n.minFac := by omega
  have sq := Nat.minFac_sq_le_self pos bad
  have m : n.minFac ≤ k := by
    by_contra! h
    nlinarith
  refine ⟨m, ?_⟩
  have q2 := p2.trans (Nat.minFac_le_div pos bad)
  by_contra comp
  let q := n/n.minFac
  have eq : n.minFac * q = n := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have pr : Nat.Prime q.minFac := Nat.minFac_prime (by unfold q; omega)
  have d : q ∣ n := ⟨n.minFac,by rw [mul_comm,eq]⟩
  have s : n.minFac ≤ q.minFac :=
    Nat.minFac_le_of_dvd pr.two_le ((Nat.minFac_dvd _).trans d)
  have t := Nat.minFac_sq_le_self (by unfold q; omega : 0 < q) comp
  have u : (k+1)^2 ≤ 5*q := by
    have r : k+1 ≤ 2*q.minFac := by omega
    nlinarith
  have w : 5*q ≤ n.minFac*q := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Two different sifted starts cannot share an endpoint: of three
consecutive odd numbers exactly one is divisible by three. -/
lemma avoid_three {k p : ℕ} (hk : 123 ≤ k) (a : k-k/24 < p.minFac)
    (b : k-k/24 < (p+2).minFac) : p%3 = 2 := by
  have avoid (x : ℕ) (h : k-k/24 < x.minFac) : x%3 ≠ 0 := by
    intro e
    have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) (Nat.dvd_of_mod_eq_zero e)
    omega
  have := avoid p a
  have := avoid (p+2) b
  omega

/-- Every lost pair costs a distinct product of two large primes.
This counts all such products, even those with no sifted neighbour. -/
lemma sieve_bound (k : ℕ) (hk : 123 ≤ k) :
    ((Ioo (k^2) ((k+1)^2)).filter fun p =>
      p+2 < (k+1)^2 ∧ k-k/24 < p.minFac ∧ k-k/24 < (p+2).minFac).card ≤
    twinPrimesInSquareInterval k + ((Ioo (k^2) ((k+1)^2)).filter fun n =>
      k-k/24 < n.minFac ∧ n.minFac ≤ k ∧ Nat.Prime (n/n.minFac)).card := by
  let S := ((Ioo (k^2) ((k+1)^2)).filter fun p =>
      p+2 < (k+1)^2 ∧ k-k/24 < p.minFac ∧ k-k/24 < (p+2).minFac)
  let C := ((Ioo (k^2) ((k+1)^2)).filter fun n =>
      k-k/24 < n.minFac ∧ n.minFac ≤ k ∧ Nat.Prime (n/n.minFac))
  let T := (Icc (k^2) ((k+1)^2)).filter fun p =>
    p+2 ≤ (k+1)^2 ∧ Nat.Prime p ∧ Nat.Prime (p+2)
  let f := fun p : ℕ => if Nat.Prime p then p+2 else p
  have bound : (S \ T).card ≤ C.card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hs,ht⟩ := mem_sdiff.mp hp
      obtain ⟨h,up,a,b⟩ := mem_filter.mp hs
      obtain ⟨lo,hi⟩ := mem_Ioo.mp h
      dsimp only [f]
      split_ifs with pr
      · have bad : ¬Nat.Prime (p+2) := fun pp => ht (mem_filter.mpr
          ⟨mem_Icc.mpr ⟨lo.le,hi.le⟩,up.le,pr,pp⟩)
        exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,up⟩, b,
          near_factors hk (by omega) up b bad⟩
      · exact mem_filter.mpr ⟨h,a,near_factors hk lo hi a pr⟩
    · have rem (p : ℕ) (hp : p ∈ S \ T) : p%3 = 2 := by
        obtain ⟨_,_,a,b⟩ := mem_filter.mp (mem_sdiff.mp hp).1
        exact avoid_three hk a b
      intro x hx y hy eq
      have rx := rem x hx
      have ry := rem y hy
      dsimp only [f] at eq
      split_ifs at eq <;> omega
  have h : S ⊆ T ∪ (S \ T) := by
    intro p hp
    by_cases ht : p ∈ T
    · exact mem_union.mpr (Or.inl ht)
    exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hp,ht⟩))
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left bound _))

/-- Lower bound for the two-point sifted set. -/
def H1 : Prop := ∀ k : ℕ, 1024 ≤ k →
    k / (2*k.log2^2) < ((Ioo (k^2) ((k+1)^2)).filter fun p =>
      p+2 < (k+1)^2 ∧ k-k/24 < p.minFac ∧ k-k/24 < (p+2).minFac).card

/-- Upper bound for single semiprimes with both factors near k. -/
def H2 : Prop := ∀ k : ℕ, 1024 ≤ k →
    ((Ioo (k^2) ((k+1)^2)).filter fun n =>
      k-k/24 < n.minFac ∧ n.minFac ≤ k ∧ Nat.Prime (n/n.minFac)).card ≤ k / (2*k.log2^2)

theorem main : H1 → H2 → OMA.R_oeis_a099154_R1.H1 := by
  intro h₁ h₂ k hk
  by_cases hi : k < 1024
  · exact finite_range k hk hi
  have hm := (h₂ k (by omega)).trans_lt (h₁ k (by omega))
  have := hm.trans_le (sieve_bound k hk)
  omega

end OMA.R_oeis_a099154_R1_H1_R2
