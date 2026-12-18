import OMAReductions.R_oeis_a113890_R1_H1_R1_H1_R1

/-!
# A lower bound for every prime divisor of the A113890 suffix-151 candidate

For N consisting of 11,592 preceding eights and the suffix 151, every prime
divisor exceeds 10^50. Two explicit order certificates (one in the ordinary
residue ring and one in its Gaussian quadratic algebra) constrain each prime
divisor to two residue classes. The proof checks the first 850,000 possibilities
in each class. Primality of N remains open.

The decimal-prefix definition is @niclorusso's OMA statement for OEIS A113890.
The repeated-squaring lemma follows @ehsanmok's verifier used in OMA's A117545
work. The two residues and the order, Frobenius, CRT and range certificates
were produced for @rautej1's December 3, 2026 investigation.

SPDX-License-Identifier: Apache-2.0
-/

namespace OMA.DecimalPrefixComposite
open OMA.S_oeis_a113890

def modPower : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, n => a^e % n
  | f+1, a, e, n =>
    if e = 0 then 1%n
    else if e%2 = 0 then modPower f (a*a%n) (e/2) n
    else a*modPower f (a*a%n) (e/2) n % n

theorem modPower_eq (f a e n : ℕ) : modPower f a e n = a^e % n := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [modPower]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two,
        ← pow_mul, ← pow_succ']
      congr 2; omega
end OMA.DecimalPrefixComposite

/-! # Partial prime-factor lower bounds from orders modulo each divisor

An explicit residue y whose F-th power is one and whose F/q-th powers
differ from one modulo every prime divisor has exact order F in each
prime residue field. This implication does not assume primality of N.
-/
namespace OMA.DecimalPrefixOrder
open OMA.DecimalPrefixComposite

theorem member_of_dvd_prod {q : ℕ} (hprime : q.Prime) {xs : List ℕ}
    (hxs : ∀ r ∈ xs, Nat.Prime r) (hd : q ∣ xs.prod) : q ∈ xs := by
  induction xs with
  | nil => simp [hprime.ne_one] at hd
  | cons a xs ih =>
    rw [List.prod_cons] at hd
    rcases hprime.dvd_mul.mp hd with ha|ht
    · have hpa := hxs a (by simp)
      have he := (hpa.eq_one_or_self_of_dvd q ha).resolve_left hprime.ne_one
      simp [he]
    · exact List.mem_cons_of_mem _ (ih (fun r hr => hxs r (by simp [hr])) ht)

theorem order_divides_every_prime_factor {N F y fuel : ℕ} (hN : 1 < N) (hF : 0 < F)
    (hpow : modPower fuel y F N = 1)
    (htests : ∀ q : ℕ, q.Prime → q ∣ F →
      (modPower fuel y (F / q) N - 1).Coprime N) {p : ℕ} (hp : p.Prime) (hdp : p ∣ N) :
    F ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hfull : y^F ≡ 1 [MOD N] := by
    change y^F%N = 1%N
    simpa only [modPower_eq, Nat.mod_eq_of_lt hN] using hpow
  have hfield : (y : ZMod p)^F = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff (y^F) 1 p).mpr (Nat.ModEq.of_dvd hdp hfull)
  have hy : (y : ZMod p) ≠ 0 := by
    intro he
    rw [he, zero_pow hF.ne'] at hfield
    exact zero_ne_one hfield
  have horder : orderOf (y : ZMod p) = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hfield
    intro q hq hqd he
    let r := y^(F/q)%N
    have hc : (r-1).Coprime N := by
      simpa only [r,modPower_eq] using htests q hq hqd
    have hr : 1 ≤ r := by
      by_contra! h
      have hh : r = 0 := by omega
      simp [hh] at hc
      omega
    have hpmod : y^(F/q) ≡ 1 [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [Nat.cast_pow,Nat.cast_one] using he
    have hdiv : p ∣ r-1 := (Nat.modEq_iff_dvd' hr).mp
      ((Nat.ModEq.of_dvd hdp (Nat.mod_modEq _ N)).trans hpmod).symm
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc hdiv hdp)
  exact horder ▸ ZMod.orderOf_dvd_card_sub_one hy

end OMA.DecimalPrefixOrder

/-! # Small Lucas certificates for the N−1 and N+1 order factors -/
namespace OMA.DecimalPrefixOrder
open OMA.DecimalPrefixComposite

theorem prime_of_complete_order {n a : ℕ} (hn : 1 < n) (xs : List ℕ)
    (hxs : xs.prod = n-1) (hprime : ∀ q ∈ xs, Nat.Prime q)
    (hpw : modPower 64 a (n-1) n = 1)
    (htests : ∀ q ∈ xs, (modPower 64 a ((n-1)/q) n - 1).Coprime n) :
    n.Prime := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdiv : n-1 ∣ p-1 := order_divides_every_prime_factor hn (by omega) hpw
    (fun q hq hqd => htests q (member_of_dvd_prod hq hprime (hxs.symm ▸ hqd))) hp (Nat.minFac_dvd n)
  have hle := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) hdiv
  have hub : p ≤ n := Nat.le_of_dvd (by omega) (Nat.minFac_dvd n)
  have he : p = n := by omega
  exact he ▸ hp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime2 : Nat.Prime 2 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime3 : Nat.Prime 3 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime5 : Nat.Prime 5 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime7 : Nat.Prime 7 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime11 : Nat.Prime 11 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime19 : Nat.Prime 19 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime23 : Nat.Prime 23 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime31 : Nat.Prime 31 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime41 : Nat.Prime 41 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime43 : Nat.Prime 43 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime61 : Nat.Prime 61 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime73 : Nat.Prime 73 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime79 : Nat.Prime 79 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime263 : Nat.Prime 263 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime397 : Nat.Prime 397 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime463 : Nat.Prime 463 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime661 : Nat.Prime 661 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime2357 : Nat.Prime 2357 := by
  refine prime_of_complete_order (a:=2) (by decide) [2, 2, 19, 31] (by decide) ?_ (by decide +kernel) ?_
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first
      | exact smallPrime2
      | exact smallPrime19
      | exact smallPrime31
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime3359 : Nat.Prime 3359 := by
  refine prime_of_complete_order (a:=11) (by decide) [2, 23, 73] (by decide) ?_ (by decide +kernel) ?_
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl
    all_goals first
      | exact smallPrime2
      | exact smallPrime23
      | exact smallPrime73
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime9461 : Nat.Prime 9461 := by
  refine prime_of_complete_order (a:=3) (by decide) [2, 2, 5, 11, 43] (by decide) ?_ (by decide +kernel) ?_
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact smallPrime2
      | exact smallPrime5
      | exact smallPrime11
      | exact smallPrime43
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime11047 : Nat.Prime 11047 := by
  refine prime_of_complete_order (a:=3) (by decide) [2, 3, 7, 263] (by decide) ?_ (by decide +kernel) ?_
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first
      | exact smallPrime2
      | exact smallPrime3
      | exact smallPrime7
      | exact smallPrime263
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime18521 : Nat.Prime 18521 := by
  refine prime_of_complete_order (a:=3) (by decide) [2, 2, 2, 5, 463] (by decide) ?_ (by decide +kernel) ?_
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact smallPrime2
      | exact smallPrime5
      | exact smallPrime463
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime19751 : Nat.Prime 19751 := by
  refine prime_of_complete_order (a:=7) (by decide) [2, 5, 5, 5, 79] (by decide) ?_ (by decide +kernel) ?_
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact smallPrime2
      | exact smallPrime5
      | exact smallPrime79
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime75689 : Nat.Prime 75689 := by
  refine prime_of_complete_order (a:=3) (by decide) [2, 2, 2, 9461] (by decide) ?_ (by decide +kernel) ?_
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    all_goals first
      | exact smallPrime2
      | exact smallPrime9461
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime151379 : Nat.Prime 151379 := by
  refine prime_of_complete_order (a:=2) (by decide) [2, 75689] (by decide) ?_ (by decide +kernel) ?_
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl
    all_goals first
      | exact smallPrime2
      | exact smallPrime75689
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime71558521 : Nat.Prime 71558521 := by
  refine prime_of_complete_order (a:=13) (by decide) [2, 2, 2, 3, 5, 11, 23, 2357] (by decide) ?_ (by decide +kernel) ?_
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact smallPrime2
      | exact smallPrime3
      | exact smallPrime5
      | exact smallPrime11
      | exact smallPrime23
      | exact smallPrime2357
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime166214143 : Nat.Prime 166214143 := by
  refine prime_of_complete_order (a:=5) (by decide) [2, 3, 3, 61, 151379] (by decide) ?_ (by decide +kernel) ?_
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact smallPrime2
      | exact smallPrime3
      | exact smallPrime61
      | exact smallPrime151379
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem smallPrime31097989003 : Nat.Prime 31097989003 := by
  refine prime_of_complete_order (a:=3) (by decide) [2, 3, 397, 661, 19751] (by decide) ?_ (by decide +kernel) ?_
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact smallPrime2
      | exact smallPrime3
      | exact smallPrime397
      | exact smallPrime661
      | exact smallPrime19751
  · intro q h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
end OMA.DecimalPrefixOrder

namespace OMA.DecimalPrefixOrder.Suffix151
open OMA.S_oeis_a113890 OMA.DecimalPrefixComposite OMA.DecimalPrefixOrder

def N : ℕ := 0x300bb291761f5e29b2a76cefdf6b2f04e05bb6c9fa01066ddf5a9d5e6a0ee7f0cc9f902cee5aa088772d153a58742de67d1f2788a7ba75e8690345e2d4d4c96fe7085ecfc35a5a35a6b10e47d400bf90012293c76d85ba06a67822ecca9c5cf5040dba4cfc29d6d0ae1d9292c1d8785c072105a1285b676910900780aa3b78ea8ad23edd52c7d5f70dc49e5596374b0ed734862faed28982de630551b74b3484e0d62bec38ac2c1de20c4b031ce233d57e079e4a4a42341a4ff6ebf4b1d3247d44947e7b7f8cc94abe079e1dcaba260a2f53b57a38779367176778c53727f702157a92a1e500d81ef1defd6077add68ef1c15cb79245b20a328838cc4a3c4e37fbb84f9b6479e5878451e144f102faa44552cf557d7782381c2de108db976a244b1234d77e528bfcf973b41b10ddd6871ff122832896ef4cb93cd10642fc90299a7bfbea93a1fb2e97a8ef9c7d9a7394e927148431003fb499a97c76281e71303d00c25c4f57d62c39aecd00c194716a17c24b395588dc035576b0705fbe36c3a51beccd145cd09588034b7c20fda27ef574a5f8176fea38f004a104ed7a6351fa890227f5953c34b1897a0767b322eda968b12d44db69e1110a3e3e6d989da75abaa05e478a1a7de95cb7a7b24eee7be0bb2f09582a61a421b4c8f139cc0ac544e0f8cc838c8a141a6f826e604dfbbfaffdaa6ec4a1adfe84210ebd74f3c95c049355df6a91352275c17e2a6df31d76cfa858b4bf275685c4b732836e5033df949d84299f98d2b488e9395c432bb8431a0b691b240d3e20ace1eedaa5aacae2ee818656c77cdaf79fcdaaf17d420106f16cb5cf8cd5c2367d76a462b0a332ee2314d7ef261b30657d1293a47d3d834328c61c0efa0b4c84de9ecda78b29bc8ef99fed47e8e04d5bbd612f90c24ef0f621c1b5ac334b20918d303abb5aa67dc22ab519925c9bd71d7e085af962afd9899cdea8dbb74f3b0b23f5a28a502cfea27c4074c5068b2e6974c4f3fc57248784a10f04cd105b1e5844de47192c915b7e8948c7164029b9e6df94eb4c4b4360c464d817d772cfb6ce3eb4bfa235752882aeaac6cfa1f40d4d206806e9326719daa4dabc4d054cc01cc4933c7f63f1323ca1e907a3f4d568b3d2bc913c1a416b6fcb8c2585ecb3befbc2f856a27cfe34445b6c0982ed891d6a6833d887e2e412aeba8a2312fabc75bd0914a36136018078ed70fe6a64e703366b804d6fe303a9f730b80470903297d9a1f02c32451c6989a30eb705adeca3ebd3d588307c95e8c2c7b5274f33f51de9d57c511008ef6801663ec90c0305d2df33edf372384fa438c4da5696681c16b21d22e02c4dc1892ac330c7c3aac87cdfa9ef82517eeed55d60db2d92153744b742d0f8e03e33c27abb851a42a63c8d6df60da43eed26bc80d28c72fb51259c60986972b562f590f0ea27a675f00f3748d4391852880ee1fb0771efb9f10a93bb14183cefce3d9e71ff5219bf349edab4bebed34f5d2543c4ca4ef45adac8a0ad2a3d4c86de7b791ee7f9083940566c1db3e40930b63942a51cb953f0c6b2b077d576ef45b1d65a71202bdd510b45db8a1bdd99fd062e6aefc8bd1ce4be0fa57dd95fb4d534f8dc57e1c50dcbd2995fdb0da4dc8b0bad7f8aaf40c687b6ca61cc5a0b17233c4a757bbfc1bc75a75d3dd4a95bb4544b6dd6d8290971c00610dd45f3c2c3e9f60297398e70452f2b381aee3768b50b91b2a4682bdda028be2675ff50bcea63e1a731df30519073a0c120595c9a442554d3f37c2393444d162ff36d4124bbbfafa79992df56671cb1d37273a07878dbbcd908c4bf88312a50d1e2d396f11948ad70d9dddd1555998a3f72bf4257182636f27a1367b2ad0c09d281c237bd8bc8241a3753460639ed6e7516fe5ba8820fb3907498a71b7086181226d4965111f3b2e848359869e0c75bdefca4fec9f43d2440e277074baa459b7052e502b1de7587a4ad13054bd0626c74d6644adb72748cc6bb706897f665d7a479d32c59185fb56962528f773a0bf6b928bfb36211703c116ec369cd0b463680e341e867592fa27dbf822a194479fca6e113b1e07c4f40c9a64e99abfb275f4af4eff7843fb32566594516d7bcbbd6a480512584ddb7a3dd787dc0fe3a3c5e0546ff01caacf6698f232d521eaa552223c5cc2037eecf417e6c1ed723ccdb90a3bac6890d8954078aa2eaf89b2ddb95497c79e76307de7ad86dca75da5dd81add1c5229ce279a78cfa833a55b06454cc52cc507eea34887cbfd45e00b27ad112a4899691c50816f065c595e0631105bcd33d7aadfa600a444b20740eb05bb37db1a07604e8937f1eee0023d2b84423d84e5e27ac1127be5b8902c1593072236533318c7f9d698fc36dc8657757dcf90844b7ca53a435826c9ac449ec73827eace764955ee86ef0e665a232e55987d98fef85372142b90b1012b23e79776ed26090d524022b3ca4261e9c6d7b2b7335e48886b00bed45b9bef14df28334863f7c6559242e055ee189c7ebaf1583d23f9f27b9dcfa14cd805e548684c85856b92a760309d832fe0fd9c1661f9684bcba9ac3632094600653b53db94395e179a84d7d17b6b165f2316b3488184914bb313ac9bc6fe6cf8e135f7df6dde8c58555c2a4487f2048113c6a2d88f760c9bde8943b70f783dc3f46a0dba608d2bf639ece9f863cd2a978fa9b9d0c879cab0b45caad0bf15e6c974c6712435f06759d61c7e87b5596c86d08cd069fe76f63cc1893c380571f6428c19a0f792471a8d56777a9e0e1982449fefd1f000c5560196b3745254ea4957b828171fb1e836b6c77d0b749e645f8172285777b029dcc89e995540b7e978069e659826246f5a4c1b2150b9e19757d111e77522e154221471eba005cb17538326e67c348169c8eee0aeae7f1b288f41ba77fad4024bc807b22c14cfb0414fa96ab8b4bfcf61f8c997df4df8c4c4a82086a3c5eac9f2c32e798fddd190cd6a1a8496e1953eb52d6a2e5b57ee54aa5d277eddd2d08f53eeac6f6a721fe2bd0848c869df4620ea585a2e244b7c38762b885875b03f1e0973d1608159bf5a8a208d3639fa174670a92e077ef7b13810526da1c4f1d92a2d3fc2b1b4a5a07969d1afe0569b2ef21c308db4d1ad823a669aaf49d785d9f356a5f7b8def72606cff982fa611ac6f151c475873f2565f4865bbbbc68cfbb2f518e189c5244899d87a8ea5934be2dfece5bd110c77097250b320e3a00d2d3c93667642d07ed17a947637312199328094ddc5fdef5a379536156368b880f0480ec608f5d17cd99803cd13800613e358cb903d63f2dfebb07a62954904b3836ac285834aab3bbb5c61b14e3f4f69ac5914694aa187b5d0266032feefeda962bd29bdf4d31a0195bd4b7eb1d7ac43d6b3e0cbd7308ce8f431de7cf93bbdafb3d211779e47278d9e4dab42b92d5d1c3e54a0b5c00523bee49e18c3cf2f4a013a7f883acf8a4455927f070009fa2e16ff5e8f590e4f893a271e88d28fda165a9796886d5b5a39c7129f8bf4357041282b896cd94c60d1d451344f19cab07fe0a463e4c92846c34471cc6a93bcfb5781124fa4dbdb7454a91b5cd9caf0c16e8a49beabce25baf10f4697c70d432f43e422979f4dab80c714c283662bed471c58ae71b6e8baf7840fb3d64cd043a3e725c2535653c0432cb470c2464e74728d32f67ab2080275fb0ee28e98fb1490583540c8842a5bea4e1dc5ea0d9e1e339cd22b855672be06b41b9ac28975210ec7ec11b5588d4be2be310947f9b8716b70de75ae55217f0b1d92355d454b025635b1d071a2d6a5f933676a39c07240042d21e6c3c8eb9912fc28cbe71df4e023c506a9609da27506351f42da1e8cde4cbd099ac58153e295bb1e0cd571f7bfd73386067f2d664caeeb219736a160ebd13d26de0da7c1224b823beec8066abea7c6c75849da3e3b7203c179f155acc51a51b02354afc1f25144b453042ed7c77d96ff9aa4b26550183125e46d327bec54ddf5040e8177b40419d203d8977c67a8bb3a395a18a7cea86ad954f496e9eb5d2788ae64bb7a97537c96160ce8144f97423b327d04f1c5326a5dac1bf7da073a383272733aea9d5ab0ba05bfdbdf88b562bca98060334aebfbb4537c92e90ea5baedecead128dab469d9bff4513a7d10cd8508708849f7a6bb97022c19d40ab09a20cad572ed021fe09149479f88d259eb8776f373b4cd9f0abc7ff3bf99df071a8e8252d3a58a627a412fdac9427d217f0d0b157bc79c60af00898c4963f0318ad28c55c0133ce6b4d6801f69134d29cd43f8c237d84c3177b6d7d1014a07e7eefe5b7393fd55db132a83d0e5363a4ae2161c744af64308da84d782c74e5bcaa7e4d764670b6c439387d04f74cd1109276d3b2c79e1fb92e277a149074580eccecfe2151dcc8fa3ba149d4b9af05e7d12f51f4703ac7133dfb1a1fd19e1501122f4378b2de314a9c2bdc058ea117336d35c34c353891adfec3078547c75a5bc775435c3b060b52f591f2a29b0b5d90fbf4b66b554cc34dd5dc0ff875977daa865b080579b45ce66a5c04f46f55382c133440586f1118d599b337e77b5ae61b11cedd0efed95655fe91bc36a83bd714375bcc14529a8b1400a1ee7ab684e2337764ac3437a430ec52dbab248e12b7e21f7343bfc8d19069d0ca07f85927c3780d89eeb1b335b10f7d8e9ed434ad33c5a9ca4799b053248c857d9c3c46270aa62f55e4d3a3225b38869b78e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38b57

set_option maxRecDepth 1000000 in
theorem N_eq_prefixed : N = prefixed 11592 151 := by decide +kernel
def F : ℕ := 851418755510375755870492835550
def Y : ℕ := 0xd0f95f4410059a923e8204d57ddfe85828193995fce180eece099263b414b3cdc986d014a73a966d045eccd44279d4ef8f34b5ce4b002ef3bc29518dee17375a66ad78b381d2b45888b7155d203145015bd7842af45c60184e96637cf8a9f57e175a8f9d27a81b464a851786700a26fb284b6c23349709008c2ad6c0a51da3422d69c6c1e2c3cd827185f798ef9fb770803dcad388cba57cea95a9a97cbb83b4c35e596f1b0caa7d9c9bd00d3857bf3acec4fce58416ca1ab53d7dfd3b9d50f88e4a9fe8f8a6bc0c25c960a286e8d9a07dd32ee48b78d8a92fb143003f4d25b0262b958da466dffb57cc72630c92c5e998c34c3babc8e729756d70f2951db36683e5dfc55fd3febfe1e9686336c72abd1febe24460416344c53becb6fc452416b6fc6ed9f369790c9c46a37412b9a7af723d4cb3e1eadf464ac527ac14bb138369cbb4c3be877974151fcb40dcac23d09d5b4bb37252e3f97eaee4be0a9b0f4b5ee6036c7f1ddc2e79c77307d395278f9796fe7211df172e8612ef0436ba547a476e825b8f8b0287a973772ca6ac988ff69e1fa42bea45449699ea94d45e4eb99061eab114ee41c457e06fb57c1e63456daee064ac8e1b1a77335516174c72880425a87df57a25f359faee26f71243f50ad36b3bc2e024fbccdb0f62097f4b77ece53fde2cd3ca31c541562c726733ba126a58b7dc0f4096679982c2b9d1f5425c8655894d1a50d33f68a1f19a14ed4d49192195629b8e3fab001300df1b118ecd21284038d54ac13037bebe81915d96231f81f12bbcc098fcc93b68782d2dc4d798c009355bb25f841408d59ebccc5dd17128ab075b4b03fe86842b91f002f3fd56764b77871d1a82bd4eaa38ed393fdd22ab23cae4d48f10ac70c724c63d2c6051d81ca2a6a176d7e0ebcae0ba0e0e9b0d4377d66cc3761b8e994596c93492ecffdd179eec513d7e58c7d04be64de4c15c61c63a6b12e99a935e40d082382de4fd8b9e21c9d753870c61a5eb01c66c838406c9b8ddc230278bab07039780912998389ca0e0cc36f8ccaf09122f58d6f90f3623fb58378249f82185f6aaae1bba6c41a215b1bd5816ba0facf53be5e077660e10548dd10dcc350e4f98797310fdfdf7ae41a671cdb8f2b9f55d97dc69926a57958b37a966a3659aded4ae6c58c838e48016ee2b6bfc670463e18508ce9e13840816bf669fbec29ff909be9c7a2ad04d8b823f3381fd91c702964bce31d5ec4584495faea26d8f842b42e66afb64be11bd2a0d6b80dcbbf033aba4b61b3c77af62ae660eb54b3687ec0b8740777a3bcf52c19db1892a03ae2cceef3b12d4bde5d9eb68cbf47a254778a13b910cd29b48a9889e10601a3d29eeb624374c4e448311d93c46e1272eaa30c2467e3637df65276b8d8eea6d49c5039cfa67f75870ca42c7c4a62263cc71745f3ee12de79ac4dcd910bd30555b163cc91bb8e958bd767abc41425aa130a302f56a73c9aff33490c8884ab707257b9bef1512e6b7a476dbeb30d9b09bb9f30f2b60eaee04c98727364bb45ce87fed1b0250ac049cf9848d465df1e368e1f8b4bd7d9f13358cb3d065dae0140696ff972f79ce09d33b3b0cf227c96769a58f2c701b66c8843a9dc381a105807afc0b2b659c788dafd10b53795092dde884d6c9de77372f89c665c799d244308eec3817a06cc54a131a76ecb9aa9dce37ba1d7de03043d742af54dfb5dff1c00ce5edb1fd13a95e029becc550b545079b403f8568490db9d429732b4b961c5ae9de7eddd7dba17ab04f4d31a7965af7b60727cbcd3d99ed2d8f5dec210423a5ee72876ad3887670f17eba0565b9c55819b96ee4e3f674cd6b2e8ec6d19c2e2144dc83224e12d4b58605e6593bc5b69693fc03f983b66347d52dc41bca58b4f47d56cb6bf66caae36eea02ce6ad4cfe4284fa268a9a6cc00b041ae1c1adf9dd4e04aff8ef8e28c7cbc71c44b2ebb036414bb232aa38ddc80308ac0e5e65a52f5fd2ca850f963baf8af3f5276c69c9f65758cbe5e1d342857ec61a3523480fcf5a20ab8ba44b93f7c50ae0db9b29a7236557423e7b0b0bde2bc164ef9976ba9a9d799c66ac788800881cb9f5d4e22d0ca003c60b7ee23937c5afe1ae590daa638aec1fbadec65523c404b1c0f7f9105d2f93e5ea2624fe26ac874a3c4f7f6e585ed12c4cc17d7731fc6cff9655fde9e5e715be179b16fcfef519003b401338076391b0e91f32c384896e7a156ccbe0511627ebcad6f8bb72b0e4e1481887623b0c490be3b47d40160afbeee736959a28bb20cdb8ffb0c676f9cebb2b6feb68caf82d7c0f2c100adcc1721f5b0c2025904c8d502d20fb2f7975a2295ba2f79726a86560cae679a27b7bada8ea59ead37ee47d177dcf275b155ce9aa404610380a1c50eb01b2d3bd86b2d6518bd16b8b33527cfaa8b333814e37a5446ccc128b98494339b088e695afbbcfff87bf8a502111bf2d74d7485e3a42b9dcaa508dbb5d99bef17969cfa50f7f095b704bc34231af02edf610307c231e331dc1ab3d4dfa817cc2393e5d24f43603dacb4b93d390e6197e605fbe6da2050e05a70e7ec173cca95d2ded3d434ae94cd6d28ccafbc4b73e715f2696848151e178d901ef065927404bcb0bc7e6fba513fa96b4111346799b423293d16fb3524b57b004c7955fee205cb6005468a9eb41540306e7c901ea81864fbff8faa280082421d6bc660d1e390a1f42535adaa49320470f4daf487ceb8434d5b7c510cdc3bb18f05120d90cb90f675f054a23add73d892bd797ba9d500fc3bab5472ab2cdd4346fdfd354f5948e3d5510d04b8725216d61be962dfb012808b260b728397fa8c1d7b94d9ec6570c6fa9fd50ede4ecf4c6fe58251ff0fe1422fe2cdeb3fc454917886f876fd0a5045a9edd3efa21a261513b36d0893dae13136a8f613ef8c34628985987576a5240eabb3238432970e027d31e7accb98406d7c2698d98f7b1a21b51bd8b669b8135493afc2e02a8d8b0c14359e075bd16234dcd9e51c649da30768dced51b78f683bb50a5b5d981044614c7e1b03899f2144f26d474fda90323f81eb5f9e306407fa37df1fe2424b226b675be17e6433a5f068bba4920bf7882cae7c8a16eb89e9329b0b298641c05f3d9b955b54db91d9785aedf5c008c28fdfd91a9eb24543fccc15a950a215c7d32fd13745babf0750561549fe2e4f2a4df655a1c8df891b22851cc65fe8d2043062f62b01d4166d6cef7f86672a4b475bd069f2dbf6fb31fa018ff88d50f410bb2735d5f19d96ce91060ed67b69cd02458ac76c5e9c2a509b3a280cb2e40d535e162d734c90e5128f701597f1e292dbd813dd8fb13bdc939bb8dc648da2f56c2b131ae25bc562a7b09a62e2a20183cc25594de9eceec7504583a106eac930f26ba4f2cfa2df4f00a80445ef828c70a84a542935cfb1597a2f5dd5a3e0b3721f202338801e82fe850ccb92c176b4c6db2be9988d0dce5696f319aacf94ba304df6f5318967d7c6f94854851273b7b4e072f3f91f526be664deb569f954c984b1dd3bbf5117be483d143d6f3383479f8564accfef52e53a5c6e57575b43e2562450415f36529683bf559fbefa3bbeca58fb70fef4cc5ea2f8bbcab27836aaa5524a1cc4244537103273461bac6b4f2e75cff4c5adfb9873eed54a2c4b618b421d9bccf5280ab3e97a3b065f4c17d7b5e5f0e34cf6d6a096a54dd858b94c656dfeedb176e001f638061a7b47aafad846c9600504db5c5a7863f8e463949f6129f58e25c991cedb1aecf6ffb617d98029f1b79ade7eed4f1670a20cf495278f75ab60e84809789f937301f5e8d215798d3192dc44953da35f78147453a699ccecaa4c5e804282052561edca8d136618de72de01479edf2f7096798da4edeca42ed422ad2559595ef686acbbff6061f9943c37a293cde0c8e0217405735a4e94e6c15994d2ce6b8f36f77e5116eb3bc3c84e203d321bea63f9c12d7ce876ed6952401fe32e64cd2c76126f5972e70f19259c0f6d5ecd13d755bb96ebf9eca7d4b984db22e9107a5f482e0c6b6f742e85fbc4aa9331597f7484e69e87d17db13b63884e70c912c32050acd6680325d4f85a5308fc3d1d77a1d918006ccda22b51caa28c8cfacb187d34fe85c7ef11ed8d6eb98a0dbe48ccc733e0ef66d8b34fa0bf8bbb854edadb01d4ee114050033a2421b922d8851b9b8d05ba60ff1c78d1ca8627e13bbc96178b44e2574970b81aed7defc531939614b44384e2bd8014fe3ec16da6982e97ad7395f62c8ee942d4f5d9ee3b62c09533fa908da240e42282bf25b2110342bb7664332c5fb7a24e99864cb3566cea1e3cd3e1d590da0dfdc760e52b8b4e70d2149c32320f354d8440fd63cecb0f00c0312c738429442c02f9dcd5670bcf561a98b99a9b97b7f4645309b49e3764c267210d004039275d162cfe4b959b4445903285aae34bb234cc95fbdb54b0d78c5292aff00dc9900d783e25d0a888b6a3121f3d54494f8a80dfa457ff3726c14c1ea18e3a880c58268292c5a692699d740bc3d829e3be3cd66bf06fbb6cd2526ae8e8eaf556dab4d0c384caf5cda5df76e8d839b275e9e2ebbdbc7aebb09c91d76917277dd732cee41b034fd36dd272489d1a0d2ec564a0ed67e748843304f7efe3b0bcdd6d9dc85d97c94331da1ec7c2a5d400329b251b7f9000cdcdb8acc769289f46088f8355f1b6b624900af25251475e3e2b1804fcc1d8a596d577e2cca1ebaafb2a2b0b36d9879569a263d7e154fa75df2247d08429e3991438e178ebfd724757d2540d99324c1127033dbc3d3476bcb326ce25d252548b96dbfc052f5a62a1e319c538d6ad5920d8701f2fa4d67d33b7237ba75c6dadcc23a797629f56ef23a44aa5223d28265fa45b38716f8ebd7351aacd1d92574719b04cbaa3811e211aa16f97d8cc93c40b77576a3907c0b949b20e89abb1f0f4779579735e268460984d026c66c660eac7df4d6c76e6c8dcdce4982195416656be25a7e52991b7d7b113e97a7cb8540da3ed7910deaae2ea940cb9fca00cbc7de6491a589ceb3e57a628b84a6ab4fc0282394b740f49ae08e8b8b71ee3ef88c43d068014307d2d1bd5b707818803dea77bb51514f90c0082044c36e5845b4824893f90bf1dfc82c77493b01f423b1dd89605fccf7358cd656a89e6b8eab3d79cd4a30f30be9e93b9da62c262d7fc86bafcdcdb93d702fcc8aa96361b7ca0a5b7d14b85ed44045003d5b68cb8c6c9097da75f2974b6d11cea6c8b803cc71572da667cf6ce423d18a334e1ed001758e44e7fd959e5499ad37dff48c572a01ad199d053a304b9f29197864d3343395138d3352891e2d3c8cab5ec44e39d6dd70f5b5c330c6e249d227913068b59286d9de98589ab41fa6654e3905b6ed03fdb0e96def70fb0b9137f99f17a82be6676f9bf62341a1845acf50b89d6d04b3e35deda6bb5c206e0e07d7fd8809c19ba71aeceb28400772554ac539182496eeb7d2738e8e753a04c2cf17934aa00751b393a608977f74ffb354dff1cc92fdfc101469c4180885162452f3786c06e5140b5f91ed3ec4f5e381fccf06bc656618450e2f4ef20ea993b0d3c72379bd2749836cc0c5db5e4e92ec34439513bc45c03a377e8c1f48cd546b95bfa66aaff5d2c8bf5f0c4746dc110eaf2c4f67df6b8169e29acb683ae223d9c244e6583bacce0e741f2b5ee89946e0d1d0f1466198893f85762597788b5e82b261061468fe554535ccd7c09ed672233a89dcc9e2e381e9bdebd8c97f750891ccd476415662c6fe5670e9404eb60a3f7d4444d8d06787fc5de5a76084ed43a0a85a5844f78ed415567b667fa17e29ae009498eb82052305fc713e6a61f4e5beb10b1d9a68bb355f57eb0b28d21071cd545009181484a50a1be1abe5544732cc023a161d14339ca1653dc15bb144eacaba26a69ca161ecc5f52a7ed224ab4066965b8377e3008b27a5e6fe7a4de75c0bfa7ae4eb28a4de36dbdaf6de714ec46afdb95a7132601c994ed460d1e975feb35137b3d405bf6dffb444ba2e74369bcee6a7049ab515b0d220a6c2581a5dcc777ce2328c401596fa4aad1c11827de5ab95fb033016c1f5db1015ecdfd93f6153c28b0d4bcc5ab752eec22c1259b86ba108e8f21b3ed5d7053d3da79499bb3f8efc3a135e29da14db23ad124074917385f16e24931fb078b049e4b49ae7a1aebae1bedc99ca6fb64e0c0c0b14fd408e2a15c688d9f31a69eeb2e8261c988f003e5f5c77623f9062d1cda0930a0f53ad249804bc3eb6f44d5052d65afcf78f8b46bbe5e9f728efe35499e8eb51ef59e5b44104440827e21dd8384964101da2659cf1494b2af3446a87cbf6e6209f4dbad80d35be3126a2f4b833ad54b976b97891fda456611fc356f9d329806dcedf3ddeed904162c24eacacd754b69f877164a3f96ab0820a3590e2122d952f8ca2f40933527ad2028a13d95b52355928bcbda9e483ee7bd7941ce02c7c07f9c208770abcd337b1349dc0a03b82be4e0e128763ee744748c0771cf956d7ea4e658617db8bd75c59aee8f4044c032eb6491169674f2eccb486d80a2b7dd41c2dbefd4e9970cc5c2802b5f97a3db854f857c78f5e3f6eecc5a3f9bc801bb97b13eb8cf3767babbdf2df55145f7fd1821784fa2dfbf600222667acc157bf7b0f9e825213f97aa0a641d566db6de7f5f3fbda66ce0a27a09fced7b3f708c05e8eefc1048ac1551b6a0e4f449556c9de8a9c9e454578426f36e50f6684428454f0a942e906757ff81216983334ef9902a137
def factors : List ℕ := [2, 3, 5, 5, 41, 3359, 18521, 71558521, 31097989003]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem all_prime : ∀ q ∈ factors, Nat.Prime q := by
  intro q h
  simp only [factors,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact smallPrime2
    | exact smallPrime3
    | exact smallPrime5
    | exact smallPrime41
    | exact smallPrime3359
    | exact smallPrime18521
    | exact smallPrime71558521
    | exact smallPrime31097989003
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem full_power : modPower 100 Y F N = 1 := by decide +kernel
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151
open OMA.S_oeis_a113890 OMA.DecimalPrefixComposite OMA.DecimalPrefixOrder

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem residue_2 : (modPower 100 Y (F / 2) N - 1).Coprime N := by decide +kernel
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151
open OMA.S_oeis_a113890 OMA.DecimalPrefixComposite OMA.DecimalPrefixOrder

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem residue_3 : (modPower 100 Y (F / 3) N - 1).Coprime N := by decide +kernel
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151
open OMA.S_oeis_a113890 OMA.DecimalPrefixComposite OMA.DecimalPrefixOrder

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem residue_5 : (modPower 100 Y (F / 5) N - 1).Coprime N := by decide +kernel
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151
open OMA.S_oeis_a113890 OMA.DecimalPrefixComposite OMA.DecimalPrefixOrder

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem residue_41 : (modPower 100 Y (F / 41) N - 1).Coprime N := by decide +kernel
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151
open OMA.S_oeis_a113890 OMA.DecimalPrefixComposite OMA.DecimalPrefixOrder

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem residue_3359 : (modPower 100 Y (F / 3359) N - 1).Coprime N := by decide +kernel
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151
open OMA.S_oeis_a113890 OMA.DecimalPrefixComposite OMA.DecimalPrefixOrder

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem residue_18521 : (modPower 100 Y (F / 18521) N - 1).Coprime N := by decide +kernel
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151
open OMA.S_oeis_a113890 OMA.DecimalPrefixComposite OMA.DecimalPrefixOrder

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem residue_71558521 : (modPower 100 Y (F / 71558521) N - 1).Coprime N := by decide +kernel
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151
open OMA.S_oeis_a113890 OMA.DecimalPrefixComposite OMA.DecimalPrefixOrder

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem residue_31097989003 : (modPower 100 Y (F / 31097989003) N - 1).Coprime N := by decide +kernel
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151
open OMA.S_oeis_a113890 OMA.DecimalPrefixComposite OMA.DecimalPrefixOrder

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem factor_congruence {p : ℕ} (hp : p.Prime) (hd : p ∣ prefixed 11592 151) :
    851418755510375755870492835550 ∣ p-1 := by
  rw [← N_eq_prefixed] at hd
  apply order_divides_every_prime_factor (N:=N) (F:=F) (y:=Y) (fuel:=100) (by decide +kernel) (by decide) full_power _ hp hd
  intro q hq hqd
  have hlist : q ∈ factors := member_of_dvd_prod hq all_prime (by simpa only [show factors.prod = F by decide] using hqd)
  simp only [factors,List.mem_cons,List.mem_nil_iff,or_false] at hlist
  rcases hlist with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact residue_2
  · exact residue_3
  · exact residue_5
  · exact residue_5
  · exact residue_41
  · exact residue_3359
  · exact residue_18521
  · exact residue_71558521
  · exact residue_31097989003

theorem factor_lower_bound {p : ℕ} (hp : p.Prime) (hd : p ∣ prefixed 11592 151) :
    851418755510375755870492835550 < p := by
  have h := factor_congruence hp hd
  have hp2 := hp.two_le
  have := Nat.le_of_dvd (show 0 < p-1 by omega) h
  omega
end OMA.DecimalPrefixOrder.Suffix151

/-! # Reduction and Frobenius in the Gaussian quadratic algebra

For every odd prime modulus, Frobenius either fixes the Gaussian generator
or negates it, according as p is one or three modulo four.
-/
namespace OMA.DecimalPrefixOrder
open scoped QuadraticAlgebra

abbrev Gauss (n : ℕ) := QuadraticAlgebra (ZMod n) (-1) 0

def reduceGauss {N p : ℕ} (h : p ∣ N) : Gauss N →+* Gauss p where
  toFun x := ⟨ZMod.castHom h _ x.re, ZMod.castHom h _ x.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [-ZMod.castHom_apply]
  map_add' x y := by ext <;> simp [-ZMod.castHom_apply]
  map_mul' x y := by ext <;> simp [-ZMod.castHom_apply]

theorem reduceGauss_star {N p : ℕ} (h : p ∣ N) (x : Gauss N) :
    reduceGauss h (star x) = star (reduceGauss h x) := by
  ext <;> simp [reduceGauss, -ZMod.castHom_apply]

theorem gaussian_frobenius {p : ℕ} [hprime : Fact p.Prime] (hp2 : 2 < p) (x : Gauss p) :
    x^p = if p%4 = 1 then x else star x := by
  let : CharP (Gauss p) p := charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  let w : Gauss p := QuadraticAlgebra.omega
  have hw2 : w^2 = -1 := by rw [pow_two]; ext <;> simp [w]
  have hw3 : w^3 = -w := by rw [show (3:ℕ) = 2+1 by rfl,pow_succ,hw2]; simp
  have hw4 : w^4 = 1 := by rw [show (4:ℕ) = 2*2 by rfl,pow_mul,hw2]; simp
  have hodd := hprime.out.odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := hodd
  have hsplit : p%4 = 1 ∨ p%4 = 3 := by omega
  have hpower : w^p = if p%4=1 then w else -w := by
    rcases hsplit with h|h
    · rw [if_pos h]; exact (congrArg (w^·) (show p = 4*(p/4)+1 by omega)).trans (by rw [pow_add,pow_mul,hw4,one_pow,pow_one,one_mul])
    · rw [if_neg (by omega)]; exact (congrArg (w^·) (show p = 4*(p/4)+3 by omega)).trans (by rw [pow_add,pow_mul,hw4,one_pow,hw3,one_mul])
  let C := algebraMap (ZMod p) (Gauss p)
  have hc (z : ZMod p) : (C z)^p = C z := by rw [← map_pow,ZMod.pow_card]
  have decomp : x = C x.re + C x.im*w := by ext <;> simp [C,w]
  calc
    x^p = (C x.re + C x.im*w)^p := congrArg (·^p) decomp
    _ = C x.re + C x.im*(if p%4=1 then w else -w) := by
      rw [add_pow_char,mul_pow,hc,hc,hpower]
    _ = _ := by split <;> ext <;> simp [C,w]

theorem gaussian_order_divides {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {x : Gauss p} (hunit : x * star x = 1) :
    orderOf x ∣ p-1 ∨ orderOf x ∣ p+1 := by
  have h := gaussian_frobenius hp2 x
  by_cases he : p%4 = 1
  · rw [if_pos he] at h
    left
    apply orderOf_dvd_of_pow_eq_one
    have hg : x^(p-1)*x = x := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega),h]
    have := congrArg (· * star x) hg
    simpa only [mul_assoc,hunit,mul_one] using this
  · rw [if_neg he] at h
    right
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ', h,hunit]

end OMA.DecimalPrefixOrder

namespace OMA.DecimalPrefixOrder

def fastPow {M : Type*} [Monoid M] : ℕ → M → ℕ → M
  | 0, x, e => x^e
  | f+1, x, e =>
    if e = 0 then 1
    else if e%2 = 0 then fastPow f (x*x) (e/2)
    else x * fastPow f (x*x) (e/2)

theorem fastPow_eq {M : Type*} [Monoid M] (f : ℕ) (x : M) (e : ℕ) :
    fastPow f x e = x^e := by
  induction f generalizing x e with
  | zero => rfl
  | succ f ih =>
    simp only [fastPow]
    split_ifs with h0 h2
    · simp [h0]
    · rw [ih, ← pow_two,← pow_mul]; congr 1; omega
    · rw [ih, ← pow_two,← pow_mul,← pow_succ']; congr 1; omega

theorem gaussian_factor_order {N G : ℕ} (hG : 0 < G) (y : Gauss N)
    (hu : y * star y = 1) (hpow : y^G = 1)
    (htests : ∀ q : ℕ, q.Prime → q ∣ G → ∃ w : Gauss N, (y^(G/q)-1)*w = 1)
    {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hdiv : p ∣ N) : G ∣ p-1 ∨ G ∣ p+1 := by
  let : Fact p.Prime := ⟨hp⟩
  let f := reduceGauss hdiv
  have hnorm : f y * star (f y) = 1 := by
    have := congrArg f hu
    simpa only [map_mul,map_one,reduceGauss_star,f] using this
  have horder : orderOf (f y) = G := by
    apply orderOf_eq_of_pow_and_pow_div_prime hG
    · simpa only [map_pow,map_one] using congrArg f hpow
    · intro q hq hqd he
      obtain ⟨w,hw⟩ := htests q hq hqd
      have hh := congrArg f hw
      rw [map_mul,map_sub,map_pow,map_one,he,sub_self,zero_mul] at hh
      exact zero_ne_one hh
  exact horder ▸ gaussian_order_divides hp2 hnorm

end OMA.DecimalPrefixOrder

namespace OMA.DecimalPrefixOrder.Suffix151
open OMA.S_oeis_a113890 OMA.DecimalPrefixOrder

def G : ℕ := 279097480933592
def U : Gauss N := ⟨(0x25634a75047ab4102035189f417fc500f1617d9efc5347f70d55c58a9b847d7c49fcbafc774996b0c4f49930f322d463f1d153e8759089a819a4bb87797b5cd11e5a191cbc0b2975fe850ca1bacf2c2e21584f5c3c0d8aa92d7b09d4d46583c0cc8fb17783874e1d16ff44bf4ad02d4ba1c8ccc6ec42fe4b073555dc2acd4103ba0d1c70f0eb6af38b6a0382e260fb7dae6ee9612fa3a664d7746cddf4f3fe68731ae3183579cf31cde5845df4c117924999644f4ea14aacfe712fa6f99afc164f61d13e816c9759eaf81a4bc459a406936144222b414293c3efcadf3c85878c0e6cf374ff6571615b15f249b88a94f26a8745359f2a1a88de7a8c079ab2eeced6db3c06487fa091e9ee248fb9b42db1ccf37e07688ab02e0537f5cc3f5dbade3eb5716f243b3f0b5fc8251c5702d3170b6a498a7cfd019d598ef740ea76ba43b4d9c9345a226d5ea9974e72611dcff01941a0277cf15fc70ab0ef45cc59a88673e9a6a1cf178420dcc5d0a0bbc7c08aa5fea4552e062b9414dd177e19b217ed6823e939c5252e432696254e47ecd75b9c46ed12d388d11a8a150db908f60c550d2bfebd2a7bdfa3079edcdf11f63fbccdb4ce70e497fb2b58695f829302498e7d63153eb7ccb302021531fa107a7e60b262167f719f5535886a6da952d55a7b7eb8ecf5668352e9f953815cefe15d182e67f1b2b6c389b44b5ebe257511eaeb4674b5467ff7a31fbc249b3654627116ecb9f02203705ae6d6db2ba6a4487ad9ff8740499e7953b8952f0c1e0d47ba1a4b604db3d8ffa382373c3e7ce7ec88c2f81d5a4d6952fa9699eee116940f19be4245c98cc81004d43be0c64157e9913b27e9adfedf98e8a9e95264906f1e3779dfd9793265db1b4dc4c6133cea8fc2ba874b7c04054de7df83d294e089111e35bfba86f2bfe0cd17dcf4a050dca64956fa421bf75fa42c76624c89428973fb3072dd1e18fa8ad67ddf446a1df7b3f22c19ba9a79334353f1b8468852bb6a6b4470a639a7ef056bc43d36822b640045100559e5145c812ad5db49630c4cf2bab5e9862450e605ecdd90da1a69a162a4e7db007e54407df5d9c9b5840cd05345354a0d378ecb0fa9d5f580fe49e26abeadf37684f4d47468f6aa9f9d765ff9edb2c2afc7168518351ecd580b6618b014fd35212fc3b9e58c16575a7d28943f3a82347cb2d1c65e2ffe4082c394dcb3222c9b7414488292483d48d013d41216ae3667b5ad16c3dd6b99659d6c6edf630143286a397d1d124c7166ad9591e5968d794591a9b04bb917eb963ddde1f9b154c57e2c9d58a21444f31f1ba190187aadd70ebfa8be075b9f9e8cebbc87298040c49fbd5049154b9426107151b89dc66a2ba1d7df1ad63b6efad7840e61f4eaf8ab558f93234b1981d59d6fd671ebaae3948ecab085961c543268c9f1f8d4f87d99dd0bf0455769092eb25b9b95897b65102cd94f066d86d4da9dbd943852172168e1382280510d03c86176ec7f22df1a8e650a6f87da9479ac4eb8e46857077039644a9868b47a7fe184059d5c72a751a62290bd6c5ba3e0884dafe188c480e8741292d5fd2c8b49853047b52d11a7681e8d98748cae6b98474fed6d9b8776a063186a00ce3ad30b12667d6a4f68263d3c0569cf86580f07c8bd76707d3518f6ca91e8078d8875a2f9fffb5ab31e429b2ab3706fb05be0030225fa6171bb192e71d72f15794893d5197a7db6b0b90d9911dd450d1f080d2fe7adef7bd554af0433d1bb8e392ce66cc89b0c3fb0a1d7c606f0d87da058ec92c31aa7c71b7c991f837a6c938e28df4ddbb3fb378805464c8a52c46dcf58ee044a09ed254e4b559b9bd20cccf242aff9538f2a53821ff2441317e1ce9c644cd62fc8a23217b0afac6992931382116fa7a2119f66d6f66174117e52cd75e51ff94816f86672607743c89ae2ed150a8d24be3365fc4736c1691210fefbb02c8bd6560726048ed192397797a814d0c8c7c11857e4a14445a370cf2d36064ad230bfd54e680b8ae7bb9932eb81c777ce7982eab662b4739f89763a1060d132d5ceb49a2c7a82e5aab91c8237547ee39767d611a1f03e481228363dbd85e6344596865edb93ca220f1fd3d43008cef538bf9179c76ecd10f541aac6563043d0340381a309457253f970ee71daef199f01b9d388513a6e26594a0da9a411c5a94043f46d158f7cccb5fd88af58cf5f5a1966b22028e62e4048378e0ff4a776d52998961545f0f8301325e7fc4661f183bb660da0e80096fbb8a0a84761dc02c7816e82cee151171f158110f4917add33f72fb32a8a06e3a12ab22b93c3a27abad320a9e120caf4a3f9cf5dda3708fc173b1eb9284ff01668bb15a42088ee57920b70a179ee19c292f1785d6f9fa92efa392a2e5af10dbf3eadfc780edd836ce3ec7b2d96f3373eb5c2ce66e4b4e77ce9c226abc0523237d36f3d85b9f38633b1b71b8832cde01130b7649be79f934641a0ff2d7eb19dbb0317de2a811a45c7a2f47dbfec4b0ae87898eeef236bc0c35ea82356ea9a02f3f5813a34c37959d29d4bd3b7db9cccc6c0ebebeba938f289fc1fadd711efc2a338f968758be0d34cf7b7e84627c2c6d209e914f6e2dca2a3b1b8c9574552518bb4140576f726023236a3e7eb03dee7ad17813d3f661ba77b43a0662fcc0b38b28c5fb66692d796cf164b9c525b3874b037b0b5a7bcb5abec438cfbf50a209630ca530e1a71dacd68ffd2315d083c4c660e7a6c6db554900c2a1a8801aa05e2f9f3052665549ec4b17d49328fa7b27922f3fb3611c7f792f1b60ef0bef5a35f8d284ac9100214add76fcf65f94d8d9b53e4fb5e2ce4604fcb1a1a5cc0d2ee5c8d0c4accfff14245e8cdc07c0db660129f050b3c0cfea15100411e5e89105931c23af150d501e95c01608e44f0c9751f2f4c8ef493e9de65e808e0c92bb9fb62ca2509aba636024945114ec44f5004456480189cb5862fdc98383aa07bb6e7e64472e5b6f9d900cbc4ceb905679fb7fdfecd7de617c77968a1b35fd1eae82b4e4bb7b7455d1e687408ba7c81615414c9ff5e864e2bf418424fd39504d737f88f0f0e15d45db48ad183f2fef812b65316f365073adb3d8ffc855d094b4428660fcb26ec7a2f68fe9ad4621d40cb6119ffae201f2d9838ddc551383148286cfd3eaa87fd91c1007b4d89c2c16b5251dd353a259b3d887fcef7b22154f3cdaa874737b5a64488e58891b77debbbf0fbe1dd7749cc410dfff0018b584a28c52432608e0c65a86915eb52e7b133a8a8770df280abca85d08c93c8ae2bd5f487854b0bf79115c4d6b17853d10faadf18b383ec3a67ab30b870ab04fef3a10488a69dc468f4e283234ab554e7d8b9c2a67abd292f673a66c7e03978efe9b748307a0a73661943685379e68657466afedc8b26116a3e4eaecac2ad24df04c3a30965b45010aef8a6793226feab5d66cfe6e0c399a69b110b499768fa11e375ef84c9c77139a76864e3f665ead74849ac713297ef89441b95296d8c4e00d2f5067304d480f7dee5d1b236306acd6ad4c65479facab62c2cf0dceaeda5e2bed7a73061896bb5cfb3e0752869487adc2ed4339e12a19ba7a3dda1cd7094f03952861132f37e4b3237fbf2efec2623aea69cb88f5d62d790225df98670a71b6854658446a9e165bc4d66b8a76acd6dfed5bd0f7565ace239c2a0a0706e92026e1e19c845af0d83ef565d94be3b486fb24fc465828b00cd11692da77b478dfe5fcae08f9f88a102e278c7a6faf2309fc33f874dff135f8b06a1466a706cfad8bbd41ef0e2a42a0b888e28fcf2a99a4263c9dd49950bd94ff3cd58c49a0d2f32ffa26ceb280b9904537404b845102c304ad57605a7fd9039cce78383f1ec144086e914052442327f8b3e86aec3a6a8eeb61139a69fa9c95007320767a3b8dbedcc471a93721fe4d9177cdc86b813ca2ff9e3d1cd9b19ca6d734e4b06f79d4406b1713ac60f0af0e7fce27823b1dbd61b6f77936730c767297a9b2e668dcfdb75a5cbc97d92c0bd34e6eeccac30d93837aebc374e03974aa92da45a89b95095d3fc0285b130f47819734b9639d727a934924dfe800ecde1c285b6be7697291eea54e5288eeffb513365621cb0858bec039b6dbc1c126fa206ec43000c0c080c7300a03c3a5ce28be8f66f940afd331d02282400b3da9a025d9fb5cd616049a4aac5aa220a980a058ab2e8398280eeac162b4837315035ca55a73374f4a1e11083e8be55c4ec60daa0cf751a763e3bdae7091baca1aeb537204ccd7e25b77b83bdddd0188a225ac3b0185527d22a7a9dc5ac0d3eb10f3244339c5d946f14dd769935f59e9bd51aea9c6dbbf3f1695ae6dd96fb129479e48123882e4a89e120273e1e28925c60938d64a21002bb1fa24b597a1c9f03804d9da4778c4e935fd6f7bf640f82afc1638a731dd711da3d9420d1e7b50c9dcca5a34310f757bd417cb00ccacc87e90f8d46f6bd3354f6de01d42714610f02d335291d2d458299914935e31fbdcf9a79cbd9d10366734195e6cd80993b48e381673547a43f7ed179a24d42441f173548fce34890b9f206d700ce1bd0421385f65a1f31bd9390a3595f1f2e1fd08e40b14fff4c89e083a2fc8186b7a1ee3025bdc9db9879b6101d883917ef7d025a8394ce65804abd78f4d6e140a93e09468de398cd183f45e8ca4ff4ad83d4cbe61209a3886c7efcb73d4563b7b0cd75a00b01df4bff45e8ada09455eebd50dd62245564e95a8b04897be64b6e393ae8705b4eb377bd2f58832db4afca0760770cd602289b448e808dbe94283be3af254ef52df902d1fd6c7af2d850f6b62c49933c97c5d2ddd43c6da8b169d5a6e70afbe8ba66660302f500206ca7b67ad1fbacafc98fd756a7bd12ec2de24597fb0c712b029317a9618c011fb1ec3af468d604b831bfedc389871aa529c8ced179b22b2900bf8ebdf43b6a63dfd6eef819fc0422e7138dfab7b1af7a18ee6c8f1d7df9338d528566ea8030b247c85074d22c4863ce3b2cc99e33d5621104c87471c5fdc0344f877d0eeb99fc68af0833f51ec208c9eba830524785fed948644b1bcdf870f5efab4c0dbc802ac392f4bc42a466774e19202440e9e9917adf51cb309b3b0b2086e5e0e8f1b57056b74bcb5bd3d355b4ebfc67c01933d1c98b50e81632491b327d946890ae7971bbd71f6b0454f0c3127652b9d2e0f5d377277ea9295522da049921a2281c77edfc4e33504d8fe1c9bee85bc3b125f893c8a939265f6ebecd477ddfaa3d1feccaa07266fb836dfc015542103fd49aec4625298f2292aebc5d6b4b51b96b224c7090fd43ae68550715b37202e2f8bda592a9740dabb55eb34c991778672db8ceacb8fbfcc5349b472284c4ba6c6cd491240c9aa5bb689915c93faa6135f73a3612762a15c19ec4b0e90a037721016a3a84349fe995b04a0ea4e21618a6fbeca3791306768cb65812601156e8824eeaee0faeef9438d4bbc443abccce6a6438a25556a20bed8e5740238fc3e9f4b6615c5aedfd219d54fb075c65d3defedbcf236b09587c5d4d2ef9b2bab97a0930f88b3058018f7ff39a05fe98123d83ed2884db5d877e012ba5d065a2bcfc0fd37bf013be890d896e56223207a4b7927958435c8e8cebd06d9477ba81815fc4cd8bd1cd2b3bb4f001f8e5743f3b27070d45819ac1cf80525d063cd48b586bb0456a8863669592d786f0d380da05f86bbf974818bda012d52aeac6b9230497b963e1c9fc517a4e7ac60ca0c261b1f0ebc5efe149d76faa437ff37c01fe1c3b783adbc5e00947fa033fac7b6876a1f71f714b44748a4377d474002c7ea2c11603f22e9c31a241d436c3a151ca2a2cb53f6a2961ffa2f319d0fba0d658ca479153bedfd3efd515afe0bcd05209d3bce395a28540a06ac1594774b3bf72fc830b61488f9d7fa558512f6444257da8c1c46b980c0115fe694fb69b15d93ec87b5c7d35f9c455e5a524f95433984adfa6636c590508cdc7a531df42d02e1d6359d35dfcbe22e27d5c302b573b02eb96a4dd87e50c261b1a3bab1d2e2926b22a2b8b281acb890d9648c561a97f202acc79b2ebe5c12ffbbd864292759f31dc6f82c2b2f1e9c21f6790a292114dc031ce0062aca2e1a667754e81d3ba4cd3d296c70dd5f4c66d1f2a22861417d430d2db12c8a12d1aa97b1e8707054304a488a795c3414ed3b479b4aa6a5b02172fcccf6af3371e88bc3101a0d8abcf0fbb436433d287336b9b0d4986e74e5867af126c6bb57fc867b039ea1b45055614dedcc8d58d8aa3a01a2f8139362d1cb5535f530e08920632293c2215cc9e97fece345e7f3e26ef5c218a07f7b05012211c3e7b70f1d2a81bf2b074da40d0aee5daf131541de1dd202ae290a9a022a060797fdbe12d76918457669f7e842b5f31b632801e679601c3e273556de9a062d34bc7853769f5a672035df340b6e9dac5740c35b5d7c1773886a9d7424731804c6f3a091d3c25a458200c0f681cce89b68625da0d15fd25e81e71f4071b8f161840e6f2ee5e69911d4c70f67d1ca97a1431c42785d7132fc05895af895f322d788aeae18a2d082f2df65c666bcaa4c6f7c2ea0dfdc4cfea31ba57c3dcc946c33d7284ae849b3ba53cc39f2f5b9c69d5f2601e1fb0218e9c95db18f2bbcae5342bb61641d6177bed28215476c9ae8a530d2239d852c2f216a5262b367ee2313983d790454652301fcb500735ea5099a579cfd2fbd9e599d60507586bc65a6a20aa0954c7ba860c209ededfb832bc0598f358f29476d8efadcea50e : ℕ), (0xad10e5480dd79cc05bd415fd14c0107fe3e527ed1a4ed49d808c14b78d4245bc50ee48eec976a7788d5fd2e011282950c4e13ed674c8b26ce51611780573fe6a1679489358822b1b470519f2b0cd7fc17e1d030a22cdc0628da573b08c2f4c619150b2e38e79f9b21bcb16f330336a4bd363b1af85fb03f0fac6d260aa8e327a9217f629970078dbae024b86a1d234f9fa1b17b406ef465aa83ec2040ec962c74990a9b43f1972f8ded8683be5cc88e113452d111864d985512af2895764846b876313c03e549c3448cb64e2c68edae0540b19bc89fc75e67734d6e76aa077c9080811a89b170ee90c6abfa038cbd7284abab6f6b4e9570265f21ebf405bcbf46ae5412c40566e9f29b841849859c6b555045a1436837359f2a0cc2d27e3745f74fd5c674bc95a063350ffad43a2ede69533b648b0dd9513a79c2b9cada50d6b50b4d441f257c3607875df9d3756843f1f28353d374e90f3e0e71f6da45930edd2ce26e21f2c1d940741881e85fe9cf5a42c5e6929431655d736e034eafdf9c53ea8b0897ce00e78cbfd967db367bdd8ec1fa1ff5d579dd11874de3a24c0de18396dcaf6dcfbf33030feea22ea0f1d5fc3350b9845c973d3b916262dc1fbc9bfe9dccda7d6b38db9daa8c644f8e80cd068995565d9f6fe079532555ab9cdad461a179d8fb0c6cc0aa90b14bf29b58b8601fd73a1e8a5755868518652878ff94d7f5607dec087451b5af9d715b760d6a90f3fd2ed588d7369237c3e8e40076968e1ff56af0185fd512297fc5d9912ee571bcd2710eb04b4f4ae831ff6f8b9664674f8234c951ddfaea7f5e73cc3296453ee2a1c76481f7d4a90e01d6d65276bd96f619f85950f602b248337f38eeca424f356949ca4cf8be6344662a5703dd2d2b8f98c974271bd94da17decd562682ef91b529d5a1cd63df02a64da89dc8088e3758e693c36a4747978fc2ea830f7e1f59e849d12522cbdb3c748e55b82892516569a2ab94f50b2043fb1b38b0757f1b06a1bf874c0aa79a71e4d1d54538376a8d9911db2770adce7421f49fb0cc2f476c4a765aa44a3616b330e58073364a82d15a24450db407cef84e0037c15bb2268ea79058fe4884386335a43937541466aaed00d6507dc3e38aa60e812d9bdf43dee7921cfba7a3abf7a5819e59d2506ddff7689899c99f67aa81cf038f3f22de3176dfcba9a8301f46bcc22105678280561742254bfadfe77e9c8967ae1e7a588082d777df50559c0ee1464cfb287205658ffe379cef1f795b6271fff67c382f97d90f0708344a7f025f3c94abab4663a690ba2a085b4df8750f256f9256279fd9b101b9d0f7ab6d867297d99c63dfffc077819f48c68f415a0829bfbeeda99759ebf061d2b461a282e92d03b811d808072cf2689b2d00d7a16787ddd042fd08d319bbbb71060f8c574787f1b662a26eb04ec9cd988ac55502d44e71859ba676614c0bee26fda02f24f8a4a393baed7ab9234754805832b6798b28b208089706373ae6e8b61eed751772beeb6132925eee945a30fa55b8886fb0c26e88b8581a6bfdc8101ae8a1952d6bc15a82f3808ea64d6ea4d0fbaa4f2973c6862c4c7de204eaf8022a53206e916fe4e61c9e046a33345cd3a0f6db10242fec61bba8088ac0cd47d6d885191d5b3eda2f1cca4272923c4539eec3bb87b30a020f1949159a6dcaff8947405dfd5558efc8b02652fd9e4ded12522f611e43eee25bc4d4c396c66a239770911504ea570d8dfc044653d03ab675fcc5e1deb6444deb94a7f40ecd8c5c9446b3c5b56ab36dfa4887d29439ae409e21de600052471e493890ce4512cac4310e3dfa802995d8964ee9846291395f74b01bb888f95c4d63fb14e4a73417bba10d5033d0839285d501126ee3683c5b16e600675881641e2ba98c2857722b7da79839230bccd6074370e92942ec88893d298a06904150a1cd254d29847b10dd186f9aca685c99711681e599980a74e15a528f9106f346c19672529d4fb55b7b58f78e2c69e11198511e619bd6daa69dc7ab3a72e7524a4c034ef2ca489e4228c09670a25398bd502fdec891f2af65a060c496d25e6c10eece4a8e1e7f37d149813aafd33a31248922f8b4e406018a98080158281f70f8031dd92e06d2acc56533f22c6544fa65b4ebddb6c972c2fee4c6c6f61bc41f798dd318f129df8eccaedaef39df87a2c6aa63577c5a38eec8aa7a2984e74c0c4dbf905dfa902a9ca893eaa32844662908c6e1891a4cf038f9af1dbcc630d11e93d93bf729dc44dc11a83879f94be7dc227d86c99ee784c2b4bb34ff1d7f7eb7d4957e999d6348fddb352c3ccf03526a90e90af9a84eaa5c52c1779d6af760df3f7156d16dd838135fcb7d9c7dc49dce50620ae28485541be3441b508a9f5db0d3c8e1904b7d76ba6282968ff8dd1d4e79129c15bf7e1550cbaad11a820df19513c248a0d55794386f8f4116983e5a63f0b38447ae80b9ea9095adcb077a75b01c004be887c83ec058b3bea7add3097f77561bb9a6f0b1f3254a2526bb03fdda2f8afb2fa3b2319c6d4babe2edb59bcc22b57bcaaedc31caf26ddef69231a0ffe39d38786ff0773dbf920077af6cb4e92fa799838db72fe3c3d1ce3f6c08bd51872a1b884e247109a7ab6b46021e7d708513bd661d89f3239ff433fbd45986a027e67116bdd19c6dfed5e7d160337ff4b8ffa860a0782967e8ff29e918f246edbdea7df492bca80abc6cfb13f747ee4d43d6083a93b543e6bff6a3aec648f0f50272afd37789171a0957f8a5d45d50a9d1e07a603f434eb175a335fc6790903826d70deb94c59ce663ae7917a7c4909deca975b2897866f68f4744152e547101dc5b3c0d3a29875a727bed1af7b5dc18eb765e38a1c6975029a50b34544db438567208061d4742796bcd78a0af1b4ca231992e7249680f3da25cf5910081b8be32e4702eb5d345990699861b1a117c4ded66dbff2c151778afdfc55ee55b1e796401367865e59ca46f88cff1c2e6526ed0fd9c8fc3ad86856b15f2023650f9efc591c351a3e14018a4f09c5e4dab9fbda4e77065680f47521bbf84032c8f67a90ea5a16bcc3cfb51b3860b0ff526b9b46442e9b91cdb389e31e1b243f07c40e03ab558b6deadf2cf8b787c42cc1f6d7cad8fa3c5d6468e1ff6e0b6e479aaabfe6ad7a44aa406ae6906b3455c2ae69f7b3545cd9fd4ab90c9d451dff3354590a8757824188294532b30ca1225254f3bf3798d8f74fed0b817212d31e1b4032270666cef5dc28038201e79cef637fa1552040d2992999f5400a986500151c772bd0be1067c95acc637d48c711272e7525ae2c374d72f1ae6e8afa95ea31bafffbed722308f1ef96e079ecb757247c3fbde52dfd0197a8f00c93a3648153a0499799a0817ddf20e7b2a11a527fa5a3305700a49683b74c970a761685168aa784be6477888a34b7931d9985e2bcd239743414abc826aba4beacef81fee3e570a2a12bb81376ca71b91c447a0da7afa9fe5ac26d1d34f3ba9bd5fd1dc5cb527d8dbdc27ff782c0fdf66c57ae6a6d1f0d2e97c3fbd475d0941e8098fd4de03ad466e26c3092e894c90da29377edaf16049e694620c8d0776c8be5c0a261eacfe4c43309304c99316eee364eccb06a9c112c510bf82478ec5652df3c18699c49fa47143778c5decb1e913e010c6cc44fb7b349c9aedb38cd4fb1312b1da41d6666fbfabd4ef9fc5e9784ea0207cb9a99eaad3fa1be0002d684cc206e2684575de3b3c71a3f0afaf9640c00ffd9e10711702f98d07aec1f872d73b0dd067d6f4df4378c1482f1b003057bd0050dde17cf1ddf2beb68f00f1aa524d6a1bce7b7411f1f47c65456cb3b53c22bc3f7e86d70ae85a55d3bcf843f78835b2b2959b9b370e7b54c26b6760c92fe3a0f961164379e04acb977f17828bfe5e45c97d1b8f60caf766f3cf0f571ff3321c4310abe1fe8a34dda776b9960426d680e57ff7979e4052ab5544a4de646c6d0d98e61c658b6632764e100f6024c744799face15140c2b8410bfe5b87fd86df7f410137e2786ab36c5b059a6a9c7494c54a380d737207955ce7154e11a7e2d1f3a62d9194b4f52888c18b4d86ef9f71334df5762d225d828598bb17ab1a1cefedcd8028e224c06860b81e5becbfc67c25b09128687ff0867bacfefc8effe204bf1e3cf964b97f478e89a11cc7d8cb70f5dcf9096a89a87e15b073b1c71a22fc41dc3cd5393b4da1c8e278c44f10225a7597a11712f9a3b9b45e5168eeadfd8900a7c5c65bf80e49f54953d7549d5b5ca364410ad32c84addec6b97bd9efd9100426d87049a0e91014b95063e9926bb7c332d3bc191dee1708ff81324820abc10e008451bf29d59d15f5a295d000266b2d5b8ff3920ad3c1cbd8ad30000d322eae9cbb1f51352edba38f0c1aa6e0708ac1800241663eb5f63b43b568122f4cfeca7659512b134688d3c0a818ccd1ecd3f3f22867764bd0d24b53130e5c0d0f75cce14598808b75ef450501e369f196050194bb453b984e2622d43e0c27524385e36126a116b2348c7f6e4d282f04481e00f202cdfe099a68170f89eb87cc1f4a59c265441db2e4621cc9db47f144c1f818da3581b95df3e1fe61aa8439b10f58eda9a3e3998087900ea94b568b4d3b751e7e9dc98a9866b4a0818b8595e7800087741f97d25f468bb7c1b191546213c32440df34cdc9e054edda37b8f874219e298c52a6af914e84dd6aa24b56042935c9687644bd248fd8208fe3e2dc04f741c4772f64ef5ba8602822d13a1cdc905504fc842cea39d451b38bbc97bbffac80ea451bc312d24df8ee31891fc500c512f976ff0326db3cfa5a04cd615358f687f5716b74a35c82bfc69edb6fd490a36f2df0a7907f8d85d743d762aa3924bf9ea2f47630fbfbe5c0e69c17d8dc29364624b64adc4e2b0b2539059e040d76759e575c777dfe498ede155e5db1485bbf1a5fb8621d08da31374126ca5345445066313cba92b45b94df1da60c42991894a4b0a33e41327852c72ec5f6bbb7829be5eb0bbc19a84430ec8cafd1757317a900e4b8600f2da4ca93ca46235d6a88291f20c1ec608596d3cf39648fde86d7968de8b91a5d39b44959fe9fee17cab131f68a11afc4edf52f046853a4d4b0244ff95451a619ec37265fe57af7a09a7a0eb41467b4a1ef9554b7228e531e7c1471a4f1bbe95fc823c7c3d29c1c02aa46d7c9d5f26c60ccafab595beecccc6823f6d410567125ec1f57535f09b198c788a7035de35885b92201756d46ef4c5f58587a6074eb51775e0a7bc7e2c0f50bb2e7c675a609689ab7ef0cc0397f5bf6d1348156b676a3ac96495fe503828f6d03c423f28aa47bfd41fecf3a63272dc9b036fcacd85cd9cf2e87196848bc4ab4fec475195d3d1fb887e66f1194d614f3e97306467d66adc8a51af0bcba8116808d573332f2f9062991805a320936799776d31856ebca4076a42dd96491c07e570b32bd09751d57a3a5a0e93839d3e9ccf1e344251db621a236cad767c16b44ce6504d42bf3ff393e3b097cba20a73ede85db3e2e42257885330bd5c933473805868de95736378c08105d86aacaa21976dac19020cd1512194d90d155e4a4ea4acfe3765e16063b8966de137c700db0f551dad972bace6ee76937cafcfcfd58d1524792db501d5e90985fa83992774a48ef207cdb8e4efe7f7395c6dec4405932a6e07bec4c54ff28b97be5cd43b6fb08d86c307cb2f357fbfa8045b0feff7e17aea6a5d9618a76197d9654998af6d325d145a763abb33090a9a9f9a4712e38d44d48e9f1d904c8eac9e17725d29408506c193f7250e25c8374b30b62dc645f8bcc807573fbb53008fd3c917638f3feadee3c7e85215396b4d022e85fb47b1d1169ca2c89b955bb4c7f01a5bab787c71cafe1c435cbed8c38c8a003375eb0934c89a36a77bc65ee48ec72832c00b6f6bf6f8b41a96b5a77cba99b38b9638eca7cf16c639cb202418f1f809991f6340acb7b71ae806956683688dc59bf1cc03fcc80ecb3dca074739cfbcfe390214d2ab4e486019a4bc65d5eabd0ed9f4e31225d8ae90c0249f18fc64444eabcdc26a706d0a9c5e615bc0f5cfa000a745eed4c9860ca7b49a4365c3794b52023e96e1d44e9141e2dc2d3d12db4ef489775cd4023a762f708f9c5190d4cad9e625301a4cea01d4c53f2c8b2d839259f922da1dbf077a145949ea9cbfa044b4b195630a4e4eaf07e2eee27fbc1aaadbc5359073a08eab84c148ae13750d56ee53be20153aa8be99a59cd405ed6964a278f0a0fd21dbe4673dff769b53a3d8056d8fd12cb9354a9e85de162a869b1204cb269f4b02aed6c4299783a4102310ce83aba3ba6c84f87c79f938124ad19d4aa2832b95c3ce61f82c7ccafb6a61eb47902ab65530b0b069c8a6ec445a642fe2b399ad4debd9905df91b637ab1b25a5ba8daee2168c4c8fb8ca14d762dd11b5323f90f047fde8a50927f8b08abd76731d2d0a80559922eec5c2ec8310574bba2b73a7763cb939aa3c18b616cabe660e8f3f36b395f32830ce4e9b73d348f27718773635d8c68faa417622ffcad13b6206da33484e5a86527a2d833fc66445d985458a39fe5951abf83e30217cf0acd3a9e48046fca3efb831d19dcf66ff1fc719443141b65dd00c5d6b5f4fd14d3ea8f063f4d24fc3c84f9bff537d93cc2c59b121d31cc83be34d657695a85ce60f2f380903b70a3eb2f3a3a5ebf6e37df2c45f1165b144487f354a586ea9383096f4b63b412f7deed7ae1cebb9a3774ceb43e5dfb1098daabb0 : ℕ)⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem gaussian_norm : U * star U = 1 := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem gaussian_power : fastPow 50 U G = 1 := by decide +kernel
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151
open OMA.S_oeis_a113890 OMA.DecimalPrefixOrder

private def InverseWitness0 : Gauss N := ⟨(0x1805d948bb0faf14d953b677efb59782702ddb64fd008336efad4eaf350773f8664fc816772d50443b968a9d2c3a16f33e8f93c453dd3af43481a2f16a6a64b7f3842f67e1ad2d1ad3588723ea005fc8009149e3b6c2dd03533c1176654e2e7a8206dd267e14eb68570ec94960ec3c2e039082d0942db3b4884803c0551dbc7545691f6ea963eafb86e24f2acb1ba5876b9a4317d76944c16f3182a8dba59a42706b15f61c56160ef10625818e7119eabf03cf2525211a0d27fb75fa58e9923ea24a3f3dbfc664a55f03cf0ee55d130517a9dabd1c3bc9b38bb3bc629b93fb810abd4950f2806c0f78ef7eb03bd6eb4778e0ae5bc922d90519441c66251e271bfddc27cdb23cf2c3c228f0a278817d5222a967aabebbc11c0e16f0846dcbb51225891a6bbf2945fe7cb9da0d886eeb438ff89141944b77a65c9e6883217e4814cd3dfdf549d0fd974bd477ce3ecd39ca74938a4218801fda4cd4be3b140f38981e80612e27abeb161cd7668060ca38b50be1259caac46e01aabb58382fdf1b61d28df6668a2e684ac401a5be107ed13f7aba52fc0bb7f51c7802508276bd31a8fd448113faca9e1a58c4bd03b3d99176d4b45896a26db4f088851f1f36cc4ed3ad5d502f23c50d3ef4ae5bd3d927773df05d9784ac1530d210da64789ce60562a2707c6641c6450a0d37c1373026fddfd7fed5376250d6ff4210875eba79e4ae0249aaefb5489a913ae0bf1536f98ebb67d42c5a5f93ab42e25b9941b72819efca4ec214cfcc695a44749cae2195dc218d05b48d92069f105670f76d52d565717740c32b63be6d7bcfe6d578bea1008378b65ae7c66ae11b3ebb523158519977118a6bf7930d9832be8949d23e9ec1a194630e077d05a6426f4f66d3c594de477ccff6a3f47026addeb097c86127787b10e0dad619a59048c6981d5dad533ee1155a8cc92e4deb8ebf042d7cb157ecc4ce6f546ddba79d8591fad14528167f513e203a6283459734ba6279fe2b9243c250878266882d8f2c226f238c9648adbf44a4638b2014dcf36fca75a625a1b062326c0bebb967db671f5a5fd11aba944157556367d0fa06a69034037499338ced526d5e2682a6600e62499e3fb1f8991e50f483d1fa6ab459e95e489e0d20b5b7e5c612c2f659df7de17c2b513e7f1a222db604c176c48eb53419ec43f17209575d4511897d5e3ade848a51b09b00c03c76b87f353273819b35c026b7f181d4fb985c023848194becd0f81619228e34c4d1875b82d6f651f5e9eac4183e4af46163da93a799fa8ef4eabe28880477b400b31f64860182e96f99f6f9b91c27d21c626d2b4b340e0b590e91701626e0c495619863e1d5643e6fd4f7c128bf776aaeb06d96c90a9ba25ba1687c701f19e13d5dc28d21531e46b6fb06d21f76935e406946397da892ce304c34b95ab17ac8787513d33af8079ba46a1c8c29440770fd83b8f7dcf88549dd8a0c1e77e71ecf38ffa90cdf9a4f6d5a5f5f69a7ae92a1e265277a2d6d645056951ea6436f3dbc8f73fc841ca02b360ed9f204985b1ca1528e5ca9f86359583beabb77a2d8eb2d389015eea885a2edc50deeccfe83173577e45e8e725f07d2beecafda6a9a7c6e2bf0e286e5e94cafed86d26e4585d6bfc557a06343db6530e62d058b919e253abddfe0de3ad3ae9eea54adda2a25b6eb6c1484b8e003086ea2f9e161f4fb014b9cc7382297959c0d771bb45a85c8d9523415eed0145f133affa85e7531f0d398ef9828c839d060902cae4d2212aa69f9be11c9a2268b17f9b6a0925ddfd7d3ccc96fab338e58e9b939d03c3c6dde6c84625fc418952868f169cb788ca456b86ceeee8aaaccc51fb95fa12b8c131b793d09b3d9568604e940e11bdec5e4120d1ba9a3031cf6b73a8b7f2dd44107d9c83a4c538db8430c09136a4b2888f9d974241acc34f063adef7e527f64fa1e9220713b83a5d522cdb829728158ef3ac3d2568982a5e831363a6b32256db93a46635db8344bfb32ebd23ce9962c8c2fdab4b12947bb9d05fb5c945fd9b108b81e08b761b4e685a31b4071a0f433ac97d13edfc1150ca23cfe537089d8f03e27a064d3274cd5fd93afa57a77fbc21fd992b32ca28b6bde5deb52402892c26edbd1eebc3ee07f1d1e2f02a37f80e5567b34c79196a90f552a9111e2e6101bf767a0bf360f6b91e66dc851dd634486c4aa03c551757c4d96edcaa4be3cf3b183ef3d6c36e53aed2eec0d6e8e2914e713cd3c67d419d2ad8322a662966283f751a443e5fea2f00593d68895244cb48e2840b7832e2caf0318882de699ebd56fd30052225903a07582dd9bed8d03b027449bf8f770011e95c2211ec272f13d60893df2dc48160ac983911b29998c63fceb4c7e1b6e432bbabee7c84225be529d21ac1364d6224f639c13f5673b24aaf7437787332d11972acc3ecc7f7c29b90a15c858809591f3cbbb76930486a9201159e52130f4e36bd95b99af244435805f6a2dcdf78a6f9419a431fbe32ac921702af70c4e3f5d78ac1e91fcf93dcee7d0a66c02f2a4342642c2b5c953b0184ec197f07ece0b30fcb425e5d4d61b1904a300329da9edca1caf0bcd426be8bdb58b2f918b59a440c248a5d989d64de37f367c709afbefb6ef462c2aae152243f9024089e3516c47bb064def44a1db87bc1ee1fa3506dd304695fb1cf674fc31e6954bc7d4dce8643ce5585a2e55685f8af364ba6338921af833aceb0e3f43daacb64368466834ff3b7b1e60c49e1c02b8fb21460cd07bc9238d46ab3bbd4f070cc1224ff7e8f80062ab00cb59ba292a7524abdc140b8fd8f41b5b63be85ba4f322fc0b9142bbbd814ee644f4caaa05bf4bc034f32cc131237ad260d90a85cf0cbabe888f3ba9170aa110a38f5d002e58ba9c193733e1a40b4e4777057573f8d9447a0dd3bfd6a0125e403d9160a67d820a7d4b55c5a5fe7b0fc64cbefa6fc626254104351e2f564f961973cc7eee8c866b50d424b70ca9f5a96b5172dabf72a552e93bf6ee96847a9f75637b5390ff15e84246434efa310752c2d171225be1c3b15c42c3ad81f8f04b9e8b040acdfad4510469b1cfd0ba338549703bf7bd89c082936d0e278ec95169fe158da52d03cb4e8d7f02b4d97790e1846da68d6c11d334d57a4ebc2ecf9ab52fbdc6f7b930367fcc17d308d6378a8e23ac39f92b2fa432dddde3467dd97a8c70c4e292244cec3d4752c9a5f16ff672de88863b84b928599071d006969e49b33b21683f68bd4a3b1b9890cc99404a6ee2fef7ad1bca9b0ab1b45c4078240763047ae8be6ccc01e689c00309f1ac65c81eb1f96ff5d83d314aa48259c1b56142c1a5559dddae30d8a71fa7b4d62c8a34a550c3dae81330197f77f6d4b15e94defa698d00cadea5bf58ebd621eb59f065eb9846747a18ef3e7c9dded7d9e908bbcf2393c6cf26d5a15c96ae8e1f2a505ae00291df724f0c61e797a5009d3fc41d67c5222ac93f838004fd170b7faf47ac8727c49d138f446947ed0b2d4bcb4436adad1ce3894fc5fa1ab8209415c4b66ca63068ea289a278ce5583ff05231f264942361a238e63549de7dabc08927d26dedba2a548dae6ce57860b74524df55e712dd7887a34be386a197a1f2114bcfa6d5c0638a6141b315f6a38e2c5738db745d7bc207d9eb266821d1f392e129ab29e021965a386123273a3946997b3d5904013afd8771474c7d8a482c1aa06442152df5270ee2f506cf0f19ce6915c2ab395f035a0dcd6144ba908763f608daac46a5f15f1884a3fcdc38b5b86f3ad72a90bf858ec91aaea2a5812b1ad8e838d16b52fc99b3b51ce03920021690f361e475cc897e1465f38efa7011e28354b04ed13a831a8fa16d0f466f265e84cd62c0a9f14add8f066ab8fbdfeb99c3033f96b326577590cb9b50b075e89e936f06d3e09125c11df76403355f53e363ac24ed1f1db901e0bcf8aad6628d28d811aa57e0f928a25a2982176be3becb7fcd525932a80c1892f236993df62a6efa820740bbda020ce901ec4bbe33d45d9d1cad0c53e754356caa7a4b74f5ae93c457325dbd4ba9be4b0b06740a27cba11d993e8278e299352ed60dfbed039d1c1939399d754ead585d02dfedefc45ab15e54c03019a575fdda29be49748752dd76f67568946d5a34ecdffa289d3e8866c284384424fbd35dcb81160cea05584d10656ab976810ff048a4a3cfc4692cf5c3bb79b9da66cf855e3ff9dfccef838d47412969d2c5313d2097ed64a13e90bf86858abde3ce30578044c624b1f818c569462ae0099e735a6b400fb489a694e6a1fc611bec2618bbdb6be880a503f3f77f2db9c9feaaed899541e8729b1d25710b0e3a257b21846d426bc163a72de553f26bb23385b621c9c3e827ba66888493b69d963cf0fdc9713bd0a483a2c0766767f10a8ee647d1dd0a4ea5cd782f3e897a8fa381d63899efd8d0fe8cf0a808917a1bc596f18a54e15ee02c7508b99b69ae1a61a9c48d6ff6183c2a3e3ad2de3baa1ae1d8305a97ac8f9514d85aec87dfa5b35aaa661a6eaee07fc3acbbed5432d8402bcda2e73352e027a37aa9c16099a202c37888c6accd99bf3bdad730d88e76e877f6cab2aff48de1b541deb8a1bade60a294d458a0050f73d5b427119bbb2561a1bd21876296dd59247095bf10fb9a1dfe468c834e86503fc2c93e1bc06c4f758d99ad887bec74f6a1a5699e2d4e523ccd829924642bece1e2313855317aaf269d1912d9c434dbc71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c5ab : ℕ), (0x0 : ℕ)⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem gaussian_nontrivial_2 : ∃ w : Gauss N, (U^(G/2) - 1)*w = 1 := by
  refine ⟨InverseWitness0, ?_⟩
  rw [← fastPow_eq 50]
  decide +kernel
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151
open OMA.S_oeis_a113890 OMA.DecimalPrefixOrder

private def InverseWitness1 : Gauss N := ⟨(0x1805d948bb0faf14d953b677efb59782702ddb64fd008336efad4eaf350773f8664fc816772d50443b968a9d2c3a16f33e8f93c453dd3af43481a2f16a6a64b7f3842f67e1ad2d1ad3588723ea005fc8009149e3b6c2dd03533c1176654e2e7a8206dd267e14eb68570ec94960ec3c2e039082d0942db3b4884803c0551dbc7545691f6ea963eafb86e24f2acb1ba5876b9a4317d76944c16f3182a8dba59a42706b15f61c56160ef10625818e7119eabf03cf2525211a0d27fb75fa58e9923ea24a3f3dbfc664a55f03cf0ee55d130517a9dabd1c3bc9b38bb3bc629b93fb810abd4950f2806c0f78ef7eb03bd6eb4778e0ae5bc922d90519441c66251e271bfddc27cdb23cf2c3c228f0a278817d5222a967aabebbc11c0e16f0846dcbb51225891a6bbf2945fe7cb9da0d886eeb438ff89141944b77a65c9e6883217e4814cd3dfdf549d0fd974bd477ce3ecd39ca74938a4218801fda4cd4be3b140f38981e80612e27abeb161cd7668060ca38b50be1259caac46e01aabb58382fdf1b61d28df6668a2e684ac401a5be107ed13f7aba52fc0bb7f51c7802508276bd31a8fd448113faca9e1a58c4bd03b3d99176d4b45896a26db4f088851f1f36cc4ed3ad5d502f23c50d3ef4ae5bd3d927773df05d9784ac1530d210da64789ce60562a2707c6641c6450a0d37c1373026fddfd7fed5376250d6ff4210875eba79e4ae0249aaefb5489a913ae0bf1536f98ebb67d42c5a5f93ab42e25b9941b72819efca4ec214cfcc695a44749cae2195dc218d05b48d92069f105670f76d52d565717740c32b63be6d7bcfe6d578bea1008378b65ae7c66ae11b3ebb523158519977118a6bf7930d9832be8949d23e9ec1a194630e077d05a6426f4f66d3c594de477ccff6a3f47026addeb097c86127787b10e0dad619a59048c6981d5dad533ee1155a8cc92e4deb8ebf042d7cb157ecc4ce6f546ddba79d8591fad14528167f513e203a6283459734ba6279fe2b9243c250878266882d8f2c226f238c9648adbf44a4638b2014dcf36fca75a625a1b062326c0bebb967db671f5a5fd11aba944157556367d0fa06a69034037499338ced526d5e2682a6600e62499e3fb1f8991e50f483d1fa6ab459e95e489e0d20b5b7e5c612c2f659df7de17c2b513e7f1a222db604c176c48eb53419ec43f17209575d4511897d5e3ade848a51b09b00c03c76b87f353273819b35c026b7f181d4fb985c023848194becd0f81619228e34c4d1875b82d6f651f5e9eac4183e4af46163da93a799fa8ef4eabe28880477b400b31f64860182e96f99f6f9b91c27d21c626d2b4b340e0b590e91701626e0c495619863e1d5643e6fd4f7c128bf776aaeb06d96c90a9ba25ba1687c701f19e13d5dc28d21531e46b6fb06d21f76935e406946397da892ce304c34b95ab17ac8787513d33af8079ba46a1c8c29440770fd83b8f7dcf88549dd8a0c1e77e71ecf38ffa90cdf9a4f6d5a5f5f69a7ae92a1e265277a2d6d645056951ea6436f3dbc8f73fc841ca02b360ed9f204985b1ca1528e5ca9f86359583beabb77a2d8eb2d389015eea885a2edc50deeccfe83173577e45e8e725f07d2beecafda6a9a7c6e2bf0e286e5e94cafed86d26e4585d6bfc557a06343db6530e62d058b919e253abddfe0de3ad3ae9eea54adda2a25b6eb6c1484b8e003086ea2f9e161f4fb014b9cc7382297959c0d771bb45a85c8d9523415eed0145f133affa85e7531f0d398ef9828c839d060902cae4d2212aa69f9be11c9a2268b17f9b6a0925ddfd7d3ccc96fab338e58e9b939d03c3c6dde6c84625fc418952868f169cb788ca456b86ceeee8aaaccc51fb95fa12b8c131b793d09b3d9568604e940e11bdec5e4120d1ba9a3031cf6b73a8b7f2dd44107d9c83a4c538db8430c09136a4b2888f9d974241acc34f063adef7e527f64fa1e9220713b83a5d522cdb829728158ef3ac3d2568982a5e831363a6b32256db93a46635db8344bfb32ebd23ce9962c8c2fdab4b12947bb9d05fb5c945fd9b108b81e08b761b4e685a31b4071a0f433ac97d13edfc1150ca23cfe537089d8f03e27a064d3274cd5fd93afa57a77fbc21fd992b32ca28b6bde5deb52402892c26edbd1eebc3ee07f1d1e2f02a37f80e5567b34c79196a90f552a9111e2e6101bf767a0bf360f6b91e66dc851dd634486c4aa03c551757c4d96edcaa4be3cf3b183ef3d6c36e53aed2eec0d6e8e2914e713cd3c67d419d2ad8322a662966283f751a443e5fea2f00593d68895244cb48e2840b7832e2caf0318882de699ebd56fd30052225903a07582dd9bed8d03b027449bf8f770011e95c2211ec272f13d60893df2dc48160ac983911b29998c63fceb4c7e1b6e432bbabee7c84225be529d21ac1364d6224f639c13f5673b24aaf7437787332d11972acc3ecc7f7c29b90a15c858809591f3cbbb76930486a9201159e52130f4e36bd95b99af244435805f6a2dcdf78a6f9419a431fbe32ac921702af70c4e3f5d78ac1e91fcf93dcee7d0a66c02f2a4342642c2b5c953b0184ec197f07ece0b30fcb425e5d4d61b1904a300329da9edca1caf0bcd426be8bdb58b2f918b59a440c248a5d989d64de37f367c709afbefb6ef462c2aae152243f9024089e3516c47bb064def44a1db87bc1ee1fa3506dd304695fb1cf674fc31e6954bc7d4dce8643ce5585a2e55685f8af364ba6338921af833aceb0e3f43daacb64368466834ff3b7b1e60c49e1c02b8fb21460cd07bc9238d46ab3bbd4f070cc1224ff7e8f80062ab00cb59ba292a7524abdc140b8fd8f41b5b63be85ba4f322fc0b9142bbbd814ee644f4caaa05bf4bc034f32cc131237ad260d90a85cf0cbabe888f3ba9170aa110a38f5d002e58ba9c193733e1a40b4e4777057573f8d9447a0dd3bfd6a0125e403d9160a67d820a7d4b55c5a5fe7b0fc64cbefa6fc626254104351e2f564f961973cc7eee8c866b50d424b70ca9f5a96b5172dabf72a552e93bf6ee96847a9f75637b5390ff15e84246434efa310752c2d171225be1c3b15c42c3ad81f8f04b9e8b040acdfad4510469b1cfd0ba338549703bf7bd89c082936d0e278ec95169fe158da52d03cb4e8d7f02b4d97790e1846da68d6c11d334d57a4ebc2ecf9ab52fbdc6f7b930367fcc17d308d6378a8e23ac39f92b2fa432dddde3467dd97a8c70c4e292244cec3d4752c9a5f16ff672de88863b84b928599071d006969e49b33b21683f68bd4a3b1b9890cc99404a6ee2fef7ad1bca9b0ab1b45c4078240763047ae8be6ccc01e689c00309f1ac65c81eb1f96ff5d83d314aa48259c1b56142c1a5559dddae30d8a71fa7b4d62c8a34a550c3dae81330197f77f6d4b15e94defa698d00cadea5bf58ebd621eb59f065eb9846747a18ef3e7c9dded7d9e908bbcf2393c6cf26d5a15c96ae8e1f2a505ae00291df724f0c61e797a5009d3fc41d67c5222ac93f838004fd170b7faf47ac8727c49d138f446947ed0b2d4bcb4436adad1ce3894fc5fa1ab8209415c4b66ca63068ea289a278ce5583ff05231f264942361a238e63549de7dabc08927d26dedba2a548dae6ce57860b74524df55e712dd7887a34be386a197a1f2114bcfa6d5c0638a6141b315f6a38e2c5738db745d7bc207d9eb266821d1f392e129ab29e021965a386123273a3946997b3d5904013afd8771474c7d8a482c1aa06442152df5270ee2f506cf0f19ce6915c2ab395f035a0dcd6144ba908763f608daac46a5f15f1884a3fcdc38b5b86f3ad72a90bf858ec91aaea2a5812b1ad8e838d16b52fc99b3b51ce03920021690f361e475cc897e1465f38efa7011e28354b04ed13a831a8fa16d0f466f265e84cd62c0a9f14add8f066ab8fbdfeb99c3033f96b326577590cb9b50b075e89e936f06d3e09125c11df76403355f53e363ac24ed1f1db901e0bcf8aad6628d28d811aa57e0f928a25a2982176be3becb7fcd525932a80c1892f236993df62a6efa820740bbda020ce901ec4bbe33d45d9d1cad0c53e754356caa7a4b74f5ae93c457325dbd4ba9be4b0b06740a27cba11d993e8278e299352ed60dfbed039d1c1939399d754ead585d02dfedefc45ab15e54c03019a575fdda29be49748752dd76f67568946d5a34ecdffa289d3e8866c284384424fbd35dcb81160cea05584d10656ab976810ff048a4a3cfc4692cf5c3bb79b9da66cf855e3ff9dfccef838d47412969d2c5313d2097ed64a13e90bf86858abde3ce30578044c624b1f818c569462ae0099e735a6b400fb489a694e6a1fc611bec2618bbdb6be880a503f3f77f2db9c9feaaed899541e8729b1d25710b0e3a257b21846d426bc163a72de553f26bb23385b621c9c3e827ba66888493b69d963cf0fdc9713bd0a483a2c0766767f10a8ee647d1dd0a4ea5cd782f3e897a8fa381d63899efd8d0fe8cf0a808917a1bc596f18a54e15ee02c7508b99b69ae1a61a9c48d6ff6183c2a3e3ad2de3baa1ae1d8305a97ac8f9514d85aec87dfa5b35aaa661a6eaee07fc3acbbed5432d8402bcda2e73352e027a37aa9c16099a202c37888c6accd99bf3bdad730d88e76e877f6cab2aff48de1b541deb8a1bade60a294d458a0050f73d5b427119bbb2561a1bd21876296dd59247095bf10fb9a1dfe468c834e86503fc2c93e1bc06c4f758d99ad887bec74f6a1a5699e2d4e523ccd829924642bece1e2313855317aaf269d1912d9c434dbc71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c5ab : ℕ), (0x23ab9f28cdbc51db5b10794259305f44f8da63c785365013bd6e13b7913a7a8d58686d9cf608a0a94a4728e96b2fc14f46cdc5054a06e7a3ca013e51b53ffe72bf49b35f56aa088144593e6c6d2461d51635870e6faba8f59bfea83c7ecd33f58f78d949641f885b43d53bd0001b8dd9b8f7276e80a70e43d3670c37614d25390704e2a8e1098ce49d406cac1a75df9229adf57f671ea8dc8567b7116f1052cb255dfb2f3bb841c1c79b3ed5959e71df312464acdb721c11476d11927060451b95885012fdb1a50556cebd03c0ef0ff76bb368a5b6b23edd0156bd1612c89c3fe1afcead7e889f2e810705c63241839bd5cd55aee6714e82c16ffcbf60df33c7e4861bb3f0e9beeaca669d57798d87876104403ecb9b312eec4e6a4b92d56a7dc6155edb896f66ee5b9235d5fe544ded5f0f4c577f778a2669bcce20183a7ad3e3f3167069e2767bd58d18f8f92b7057de23b00f40f74dca38837acf5a8714d71697c8f7594ecc58adb504debe57a71268a245a5112a4ee45a565ebfaaa7e12be19c9ac064585fca7c5e7a826f73905bd3887365f5379c255071ec531511a301e270917e34971fecf50221fea6fe6d8033a60b6ebad928379a6d312290d4202bcaea740bfbaada3a16742a8fa0dca4780fb074dfbd84c6b2f83e587deaed424371116491634b54920398d53ddcaaa8cb9fd55f501b41f49a95c2a49a04e9c996928bb2601c3fa6badf9c3d3923533e45f330db14d2375be33991908beff5bf811a7d63844dedea834bd8bd8f15125de353a1e35929ca49f6ae9b9b0f2506c85c346e2fa7f7e745fb7982bab4ae7caab7fedcd6a9bcb1e8bd96e8dfd43738596197e717f29e915eb0a5d053dcee4654b10eefb88d58eccf0f05cdfa187f79d30e5660d28f79a2351f224141003d3b79cb57588de2e7ee9d84b48c39c224454499e701ebe528fa37f531849c3f3c5b8708e703f96a94fb71329f7544ca6e214e36920d578f1d7d6e43ca230bddd02eea8b60f1653c36e51ff6a6715991a475d2a8c0bd13bd87282e44647877c8a0131be457497fdf1f4f418dfd1b7fdb0e50e92be50f24831420af05a32ea127e82098223112158e5110f754f0afe7072d15287a95a34bfa22bbfdfe546ac69f5328272d979eb10f8ce4a79d2ce5da090be6ba5cfce7b205b749a29a873e51ed8ebda0098d85c7fdb91a15b995f66c61b966332e4a3df1e0590d0be23b0c6c94346bc1fb133361ad37c8314e1e62b20d968f431b255bca5de98dbca404738f069247a107aa465fce020c04b62bb2d3843d072269b9bd522050660b2dbe9f5d6f9c0969f5715c4a998e76770179324619f596e6e10dba83cdffd5e24813d70821103da503813504e4a261c2f072a7a4301c6f99dd986a29b9191bc06b83f08e5906319f3b98a9a854a85ae1a0d7a07042b6ae1b88ea810beab93c046e3f0845b5e673a402753361efa93f2c43bc4cf5feb0535ad62fa8ed03db5715ab93568d359cefc718c828136dd400ec20cc33d3edc7e9856f2e062fbe35bb76326040b52e733c1a58f5215888514fe5badaad41bebd96cdd2f9c06bc07588d8daa78f9d9deff19a28e09886fdde784d2a9f3736cf71f5aec346a1432e76e88469a145897847712ff0480633fbbf4a2681a61f3b670454b559a97ac039c2b9835f91665e609fa90ef5305e23f9708a0f78d84e2ec609cb35d11142fabf8ac380b66d90e27748c12928d93e918e8f9bd2abab3fb71359f2a9ba1886598daa216f70ca31a4937740264a0fda60514f4835cf7190f8699df46311897bb9ac31967352ca1b964709b280a5fb500ec1ec9591386b41342d5ac2b35525a0785f7b6046a0f09e007942551cd10cf09a8f61586f99f772ec35650be5e3a2155298ec6251119e06617695758fe4640f24795f7cb30f2a549ed921c6a0ff9f8a1cff345cde41dcfa52a52c959d86d4547b9456c2165c8accef0218242d680e819d798a0808759577a4e4e80e664afaa5b31ca90459fed345165344c23ef2c681375f987541c6e5bd7247f3f436e51406f2adda76ffb3d68441ac82c6e4cf0285f9a8862b0fc962cf8a5f2a1d18103a895bb4d8d98a43c806d0ef56d232cee81ab0f32658b602e38ec26852e4466c3c1d15eb1bf830178581ce7a7a01eb47852c16a74f72e3ef3780f6dc7f58b4ddcf79374337d6be8afb85a3750359bd7aa261fa9cfddf3271bbf98f4b0ddf000c21319bae22cc6f585b5434f645660a91d646c8cbad77b09349003f4b3732a709006ee6690d2e0c58d9160802d8590223e93ef59b8351da40c531707dc8bcb47d914b4e9035d4797383ec0d0628c51c11f6bd1cde4138247bfec7a6065ec9103b5441317817a008dc550015336d8de713c276a176f4eb5b2aa7838942f37cb98cf96b19b9db707c2ebbfe3e1b852468173efc6b0fff4856a9f19d35ad31bc20f247f400dc24654815e6861c32cb1c6a996399b57fdbae2abdcbf088a2c61e02163b8956f41798bbd0be354b3936556d7a72363f39e5af922605b8bc61e90dda428f7e5a11eb6f6f807859da63f7020e40f1bfdc5d365630803efdadb803baef2fa51941ff5d590b51bfb277ca8c8b4669ed3489bfd6f92e2b5a633cf1e3c6f0c1e0df159cd61a650f955fc33d1f4ce5f790996da96e7ab1415d3429edaa132cd01e87327bcff01801053ebf0f8f431112137cd64faee1bf17d6efff1205b6ce5442fe1cc4bce7ce5898d33880a62b458966de3f67f0cfb0f58c04f106f997c1b1f50d74e5e722a3350c4d9464418c90d0231f3f61448287d62eee65742988985da8a70040789a128624f3806c8ec35f7c669c8a56284aeaa6ae36622419e126c242ac534b6f138588cf6d19a24a64a23aa23c04de92a2c50e60a4ed4601a191a48bfe30b4176f2b699d0b1e579abc63a80799e897d4041e8093278fffd86449cc9e5df9ac4aa859f3bab0b340ad0c30e9b802ca8c532e7a50845c81bf4300b26ff66466d99fa4747309a52131f39dfb5c2806dff52dc64da419146369890a405ab7f3544dee6b91018928a6f907c0ecf020b18c28631507db3ed540b75b61bc28ac5b8c75cd0aa17c88dbb162d6be1e1b172e97da55e360fd9a01cd6df8d66a11fc674d566db332f0fb2cafe6897ea6cc340bf3cf2e6548427593bea22c05db03f8904a0a92b59cb40fda9eadf9d426f5d540d12371d19de798d1f7badaea8061e0f7b70fa0ff14935fd949763d3d8a673c9e684c3966e980c1f3fb0ed8e18df8246c8eb98a023ee14a7445a14f574963bb70150d19e6d3c16786ce96f178f84b94be91080e6d5d1e9c1e50b0ded37f24fa4b86cf9fb75017861f099db54d037dabacc157dae7bbc95603472f69fad90394381961ff464155c547f891b763182559beeba92f615446f58a7acf907f13111325c1c41fcc411276254e22b46f395bc041b37d2a743468098b5e145e7248e1a72481fb3e8e052080b2d461add6d24da688603fb76e494d05d5445992b65790ed7342255a59a49a94d31d2e996925c29e89dac982adc2a09a785c1d039167205a5acbea500e81fce8294ef47521c6e09a84d5b871c47b1348d41a83251faf4632a49d350b82a1a7db807a7866867a1cd91517244e7163fbd6144ec43428d85f917d6f8554bc09bd23277c415697d3bf4056a5d40bb1973237ae1b5c8188cfc2e17c197964caa11c7e4723beabfaba16b44da52a5638dafba89a19ec33658aaaf85ce1de56d4546476a9583eb4bf5cda38183b6f09bce0fb8583d7700d1887757384b0cbc3dadceb50fb49a307a6d8821e39d73467caa23de227fe78382ddbe33a1c4e6d16b22d5956308254a9746fda53cf7f438a593e985163a10152e40e783343a45ad6856061a2e1e2fcf5312ed0b51d6cc4cc9cd2faccabb2492b1f67059e3d28012b918013603d30bf9901a4530f54d2d1b20988ea3232a054cd91c8f4390e986c0e96e92cc6845958dfdcf5f3df8865b57f5d859a1ab81f467865f9f8efc90934186b7e07ecf4792f08170f4bd4489dc8c8a6aec9e3546dce09a75d08eacccdc66042c7f6cc2f92bebf239d2bbddd1590b20cca249b1806952249276174c7b8b4c6d02c226da08be7737acb6438fd76164d86b5973f32b243f27cdd5222b97f17f6870895c9792267ad29fd93a109246301e7c82d7c6241a92732fa64be13f098ae45715bdd483090b3afda357ab8d902bb02db732e8e5874e1d710ad70844f002281de37870523509ecdb039eb369e3732059e2361798e32f3815463ceeb44e7a8479981b359d42aff5207911bccdda9e064758784169b4467bd7640615dd02b01481eaf58ae30a83ba158458e622b407bc240ca4022882b00a6eb54d9d6096a5cc321b9b9132aa737a49914584c007220f0410233aa490d53a09f92216583576db0ce208cac427a0c96de0475885dd2a3c55b605586fe25739e8d9b88aa695454a47408a580ed6d4735b426a7deea6b7506704dc3cc077e48d89c2ee53316340dcaa282000d787ce69c593d0dc45262264960f349d3a5ed8d831109420b4b7a8ad4f3e1725d9b1ceb16ed00c965a4a7c0bf27fa833dfb201252ad5fb5a2ef48c4bd56a7822c74bffe11e95e3b982eef883d9bbba653c56d0942227d68921a5809f4977e8a17957377100fc822f6c5280d44fbbfa5f32683b38529d54fba57e18ca8debbefd29d26fa3e68fcf9f66f58cf3ac398e3f19869f4ac2cc40c456f7b6e5c9a16a3dfed1bbf25a5742ce5d952d22eb17f6a9e82cf9eddb00adf53dd71332ec4a40c95def477a5b0ec81e9bc8fe80cdb162b4e03354df1bcfb5dc96cf5b7b058df21654774a36172ae5953b87dce88c04fe8e9b9aaf068a66da10fcc7f1d5e509e2125f31d97ecccb05cb3592a43461d7c05fd68069aa2280bd9a979b00d1a86a47f75a56acce6dd1bc6f4e53076755ba0284168c101c9361f39d7e47363483afb4b56f74f9ab2d311220dcaff9b54b85178c84e1513ac93082ccfe940075030e6a2b407b252de978f15635cfdd842dc23123ee877f5cc89b7fb4e2e97e0a0eeb80b3320a5c141888c664da9efc6484250627915678f983eaf6bc9cb580c377e39dac0e3983ed99b5cc7cb2e7038d32d4f6c8910224bbe03d21ab72a65daf191c9be3597127b2864eebc28c6f4e1127f68df286d77d470eb28188bba816bd01bcbee8853b5c58e52376af4e7bb8fcd9713f29862b8be16f460df27c1265786b07fc62ff2dbb5340acc9c7a4c4baf89516e2cf011aa6a2f08fb008192d3ed4a7e0061bf26658def379872d0b4063d9cbf3150da4b0ea5869f8cd3d782fd099509186d7178ded10fefa03bfb1779363190a96ce128eabcdd61b9191eb14ab740c58c3aa0e1ff5d75c0d52266101ac7e839c681859ab911381693adaba28a87b5a74618f313240e2fc18e198c987380fba03fbc17baa73a89ae8100db902cd0cd8e85f469947811b4b90d1a991cc60109e65774a579040673e9c99ff0c24a911140152fed3d76354aacb17c0a7183f3d29e9b8868234c4906976a6a6494d8a61ef8267100582682a57752813fe9d96331a6237c74d89f71dd5f610454b761a957c19b352022ab9d4573e4c9aefee78f2afc523c460f7e0b3e5e8edef7457b1e533de68c0c653746d401b8f6d6cac2bf12f9f920135e183f1d96429de5393f2e85c12b90e8adbc6989a4c0339939be535ca4e7745fc57910806019722c7bbf37e99e05e7c679796994788f9ca5780dc32893b2dda877214003a82f3743623f986754edf3e348fe25f9f24aff56b5cb45fc32b0d750fbb65294d1dad5897ea9e74644dc4b492e1d65f6cea09face4a952b037cb8e5543f4ab6aa4134fd3927b52841c037236529929335680ee6634fd3bdf389e7a905bf8e98c86d4f4d64e0144caf387d9ce4365897e10817e3413f77eaa7401e9cdde0edf164a5ed64c45d3637a52be2a98d8deee8c5cce57e8036950d255305976b96d7085bbc79e1fe570e2c6f25950c414bb925c3cd33fb80b55bbbc408bb73906e79a2459051bca48d6684df4f39a10b1d52137eb1cfb3537bbbbdcb13aff4d4e0762d53ef0399b32b0b64ab1ae7e6d3154a9f840d4765a0e536248161341a899c0189ea36e6e15809bec02daff6a8e1c56531ba28eb40a75580fd89f2f00f2074dfca71e9ef18d1d608e43e1eb4188a21a4503bd59c548eacfb0f4d726e0686b510ad6a2b73b632277ab65ab9a4d6afff4c7bed02de59cae7ddd39f525b79ef046c9d9ea5e5585a1e2713a21e3dc0caecb2fea907bc6639fc18777f61d68ffb0b9032b9816ade4b60dc9a77dfc342d21808f68d0c5c7ced4710b487c6ae36636d80dc8bbd49eb5fc10a0cf29761fb1bc4d58ae8dc2104beeea40977399aeae84485ccdbd27a127abc6328a418e4adf02c9209411d73330fc2df418ea0a2c7204d891c1441293d7d61b1c57d860afe30bf68271eda23c5bbb0b7e9c5a7ba817e37e84bc3cbb298f084a70e19c75262d9e10e1acc788d353ab17437f70962b375283a2ec498b6875e264173dc5ca28e362ec1bf3aab7b66b059c961493d5ca847a9af613a4a6e8258963b1b1edf40dae967c6e32d786be050d87910b69c6572f232580f5b23d6d790eaf2bea93d8f26a96a5b265f13e0e763f5bb79298a3f98cba59889e65466550cb2891276bd2d8bc0cf4fa162988f8109c0791ae014c8d8c76ad25fe4219d3b1e17c301f362b69fc940db793c65f476644b2be6f5da83629065b7357535cb13ed1d47e1ea4f692e9274d97b878 : ℕ)⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem gaussian_nontrivial_19 : ∃ w : Gauss N, (U^(G/19) - 1)*w = 1 := by
  refine ⟨InverseWitness1, ?_⟩
  rw [← fastPow_eq 50]
  decide +kernel
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151
open OMA.S_oeis_a113890 OMA.DecimalPrefixOrder

private def InverseWitness2 : Gauss N := ⟨(0x1805d948bb0faf14d953b677efb59782702ddb64fd008336efad4eaf350773f8664fc816772d50443b968a9d2c3a16f33e8f93c453dd3af43481a2f16a6a64b7f3842f67e1ad2d1ad3588723ea005fc8009149e3b6c2dd03533c1176654e2e7a8206dd267e14eb68570ec94960ec3c2e039082d0942db3b4884803c0551dbc7545691f6ea963eafb86e24f2acb1ba5876b9a4317d76944c16f3182a8dba59a42706b15f61c56160ef10625818e7119eabf03cf2525211a0d27fb75fa58e9923ea24a3f3dbfc664a55f03cf0ee55d130517a9dabd1c3bc9b38bb3bc629b93fb810abd4950f2806c0f78ef7eb03bd6eb4778e0ae5bc922d90519441c66251e271bfddc27cdb23cf2c3c228f0a278817d5222a967aabebbc11c0e16f0846dcbb51225891a6bbf2945fe7cb9da0d886eeb438ff89141944b77a65c9e6883217e4814cd3dfdf549d0fd974bd477ce3ecd39ca74938a4218801fda4cd4be3b140f38981e80612e27abeb161cd7668060ca38b50be1259caac46e01aabb58382fdf1b61d28df6668a2e684ac401a5be107ed13f7aba52fc0bb7f51c7802508276bd31a8fd448113faca9e1a58c4bd03b3d99176d4b45896a26db4f088851f1f36cc4ed3ad5d502f23c50d3ef4ae5bd3d927773df05d9784ac1530d210da64789ce60562a2707c6641c6450a0d37c1373026fddfd7fed5376250d6ff4210875eba79e4ae0249aaefb5489a913ae0bf1536f98ebb67d42c5a5f93ab42e25b9941b72819efca4ec214cfcc695a44749cae2195dc218d05b48d92069f105670f76d52d565717740c32b63be6d7bcfe6d578bea1008378b65ae7c66ae11b3ebb523158519977118a6bf7930d9832be8949d23e9ec1a194630e077d05a6426f4f66d3c594de477ccff6a3f47026addeb097c86127787b10e0dad619a59048c6981d5dad533ee1155a8cc92e4deb8ebf042d7cb157ecc4ce6f546ddba79d8591fad14528167f513e203a6283459734ba6279fe2b9243c250878266882d8f2c226f238c9648adbf44a4638b2014dcf36fca75a625a1b062326c0bebb967db671f5a5fd11aba944157556367d0fa06a69034037499338ced526d5e2682a6600e62499e3fb1f8991e50f483d1fa6ab459e95e489e0d20b5b7e5c612c2f659df7de17c2b513e7f1a222db604c176c48eb53419ec43f17209575d4511897d5e3ade848a51b09b00c03c76b87f353273819b35c026b7f181d4fb985c023848194becd0f81619228e34c4d1875b82d6f651f5e9eac4183e4af46163da93a799fa8ef4eabe28880477b400b31f64860182e96f99f6f9b91c27d21c626d2b4b340e0b590e91701626e0c495619863e1d5643e6fd4f7c128bf776aaeb06d96c90a9ba25ba1687c701f19e13d5dc28d21531e46b6fb06d21f76935e406946397da892ce304c34b95ab17ac8787513d33af8079ba46a1c8c29440770fd83b8f7dcf88549dd8a0c1e77e71ecf38ffa90cdf9a4f6d5a5f5f69a7ae92a1e265277a2d6d645056951ea6436f3dbc8f73fc841ca02b360ed9f204985b1ca1528e5ca9f86359583beabb77a2d8eb2d389015eea885a2edc50deeccfe83173577e45e8e725f07d2beecafda6a9a7c6e2bf0e286e5e94cafed86d26e4585d6bfc557a06343db6530e62d058b919e253abddfe0de3ad3ae9eea54adda2a25b6eb6c1484b8e003086ea2f9e161f4fb014b9cc7382297959c0d771bb45a85c8d9523415eed0145f133affa85e7531f0d398ef9828c839d060902cae4d2212aa69f9be11c9a2268b17f9b6a0925ddfd7d3ccc96fab338e58e9b939d03c3c6dde6c84625fc418952868f169cb788ca456b86ceeee8aaaccc51fb95fa12b8c131b793d09b3d9568604e940e11bdec5e4120d1ba9a3031cf6b73a8b7f2dd44107d9c83a4c538db8430c09136a4b2888f9d974241acc34f063adef7e527f64fa1e9220713b83a5d522cdb829728158ef3ac3d2568982a5e831363a6b32256db93a46635db8344bfb32ebd23ce9962c8c2fdab4b12947bb9d05fb5c945fd9b108b81e08b761b4e685a31b4071a0f433ac97d13edfc1150ca23cfe537089d8f03e27a064d3274cd5fd93afa57a77fbc21fd992b32ca28b6bde5deb52402892c26edbd1eebc3ee07f1d1e2f02a37f80e5567b34c79196a90f552a9111e2e6101bf767a0bf360f6b91e66dc851dd634486c4aa03c551757c4d96edcaa4be3cf3b183ef3d6c36e53aed2eec0d6e8e2914e713cd3c67d419d2ad8322a662966283f751a443e5fea2f00593d68895244cb48e2840b7832e2caf0318882de699ebd56fd30052225903a07582dd9bed8d03b027449bf8f770011e95c2211ec272f13d60893df2dc48160ac983911b29998c63fceb4c7e1b6e432bbabee7c84225be529d21ac1364d6224f639c13f5673b24aaf7437787332d11972acc3ecc7f7c29b90a15c858809591f3cbbb76930486a9201159e52130f4e36bd95b99af244435805f6a2dcdf78a6f9419a431fbe32ac921702af70c4e3f5d78ac1e91fcf93dcee7d0a66c02f2a4342642c2b5c953b0184ec197f07ece0b30fcb425e5d4d61b1904a300329da9edca1caf0bcd426be8bdb58b2f918b59a440c248a5d989d64de37f367c709afbefb6ef462c2aae152243f9024089e3516c47bb064def44a1db87bc1ee1fa3506dd304695fb1cf674fc31e6954bc7d4dce8643ce5585a2e55685f8af364ba6338921af833aceb0e3f43daacb64368466834ff3b7b1e60c49e1c02b8fb21460cd07bc9238d46ab3bbd4f070cc1224ff7e8f80062ab00cb59ba292a7524abdc140b8fd8f41b5b63be85ba4f322fc0b9142bbbd814ee644f4caaa05bf4bc034f32cc131237ad260d90a85cf0cbabe888f3ba9170aa110a38f5d002e58ba9c193733e1a40b4e4777057573f8d9447a0dd3bfd6a0125e403d9160a67d820a7d4b55c5a5fe7b0fc64cbefa6fc626254104351e2f564f961973cc7eee8c866b50d424b70ca9f5a96b5172dabf72a552e93bf6ee96847a9f75637b5390ff15e84246434efa310752c2d171225be1c3b15c42c3ad81f8f04b9e8b040acdfad4510469b1cfd0ba338549703bf7bd89c082936d0e278ec95169fe158da52d03cb4e8d7f02b4d97790e1846da68d6c11d334d57a4ebc2ecf9ab52fbdc6f7b930367fcc17d308d6378a8e23ac39f92b2fa432dddde3467dd97a8c70c4e292244cec3d4752c9a5f16ff672de88863b84b928599071d006969e49b33b21683f68bd4a3b1b9890cc99404a6ee2fef7ad1bca9b0ab1b45c4078240763047ae8be6ccc01e689c00309f1ac65c81eb1f96ff5d83d314aa48259c1b56142c1a5559dddae30d8a71fa7b4d62c8a34a550c3dae81330197f77f6d4b15e94defa698d00cadea5bf58ebd621eb59f065eb9846747a18ef3e7c9dded7d9e908bbcf2393c6cf26d5a15c96ae8e1f2a505ae00291df724f0c61e797a5009d3fc41d67c5222ac93f838004fd170b7faf47ac8727c49d138f446947ed0b2d4bcb4436adad1ce3894fc5fa1ab8209415c4b66ca63068ea289a278ce5583ff05231f264942361a238e63549de7dabc08927d26dedba2a548dae6ce57860b74524df55e712dd7887a34be386a197a1f2114bcfa6d5c0638a6141b315f6a38e2c5738db745d7bc207d9eb266821d1f392e129ab29e021965a386123273a3946997b3d5904013afd8771474c7d8a482c1aa06442152df5270ee2f506cf0f19ce6915c2ab395f035a0dcd6144ba908763f608daac46a5f15f1884a3fcdc38b5b86f3ad72a90bf858ec91aaea2a5812b1ad8e838d16b52fc99b3b51ce03920021690f361e475cc897e1465f38efa7011e28354b04ed13a831a8fa16d0f466f265e84cd62c0a9f14add8f066ab8fbdfeb99c3033f96b326577590cb9b50b075e89e936f06d3e09125c11df76403355f53e363ac24ed1f1db901e0bcf8aad6628d28d811aa57e0f928a25a2982176be3becb7fcd525932a80c1892f236993df62a6efa820740bbda020ce901ec4bbe33d45d9d1cad0c53e754356caa7a4b74f5ae93c457325dbd4ba9be4b0b06740a27cba11d993e8278e299352ed60dfbed039d1c1939399d754ead585d02dfedefc45ab15e54c03019a575fdda29be49748752dd76f67568946d5a34ecdffa289d3e8866c284384424fbd35dcb81160cea05584d10656ab976810ff048a4a3cfc4692cf5c3bb79b9da66cf855e3ff9dfccef838d47412969d2c5313d2097ed64a13e90bf86858abde3ce30578044c624b1f818c569462ae0099e735a6b400fb489a694e6a1fc611bec2618bbdb6be880a503f3f77f2db9c9feaaed899541e8729b1d25710b0e3a257b21846d426bc163a72de553f26bb23385b621c9c3e827ba66888493b69d963cf0fdc9713bd0a483a2c0766767f10a8ee647d1dd0a4ea5cd782f3e897a8fa381d63899efd8d0fe8cf0a808917a1bc596f18a54e15ee02c7508b99b69ae1a61a9c48d6ff6183c2a3e3ad2de3baa1ae1d8305a97ac8f9514d85aec87dfa5b35aaa661a6eaee07fc3acbbed5432d8402bcda2e73352e027a37aa9c16099a202c37888c6accd99bf3bdad730d88e76e877f6cab2aff48de1b541deb8a1bade60a294d458a0050f73d5b427119bbb2561a1bd21876296dd59247095bf10fb9a1dfe468c834e86503fc2c93e1bc06c4f758d99ad887bec74f6a1a5699e2d4e523ccd829924642bece1e2313855317aaf269d1912d9c434dbc71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c5ab : ℕ), (0x7c6a845da65bc7025723cc8ee41a7e36bb1e282949f5f38d5848c2dd3269172a6706ee316f1cc119035a81efcd4d12c08f801f568b8e72cc53bbe0837ca852bdc6d010e298346d499d9aa505f0ce872e31cf3c9c6b71722cd6625ae11f262e9727d143f8f408cdd0a2c0edecf7a12d82c90241c6b14764cd353a14144ac82f5991686dfe00bddf9b54ace97467a5cb2c302a40d3a9caddfa04ec6a9ca9e9c2bf1d3601a2f8d8167e6ebeb5272751b02a34e0668eadf17a80a89e87a48f51cb1be56588f59bb96af95667e946e874aedcbd17f88f3aea365595e7400b3d64d7c6d1c8ab3430f6199051c3895e1ab77fa2066bc71df6a14e8cde10ab1ed14cf014b61243cc8ae3b84a266b55aa0f53be053c85a1df2c8231a366ba3893067a961713b3be2498331505db83afc7415bf10fffa9666f979ad3c004eb8697b9a6c85c679ca26300512cdc57d7869f2aa32e735087f75b63f3e4c971731e6e6dea1568dabebb98ed3a86d04be0ea3588845a797bedec24509389cf46f38e71b32d6a471b98e997bc5601d5d6cc443e2c72191ed911394af7fc2d5bf4876a5abe2b94839092b996dd6236fcfd71a24938e535a39e3b77ec4316b2214ebc57f53651b979c9f323a2a692e813a73a639826b78e73e7f3217732f36928fbbf0b38b8066896c651b6c9ff65103e6e41cbd462a489882cf159aa30057a398778818eae6036e0accb792d5e1be597532814e20efaf737f2423ecbece6bd9b22d47176388ba4e50aedf8c28a34509683a3bb5800cc47211a5562c03c039b90229bb0a0d91d99dd2354489bd2473569fc34780f75926c02e39e619ae845b7945f450636380061d73d590bd25db781f7729c86728f2a62261ad435c6bf94ad348264c62e50eea2b5bec4a9a9512baafa2c7755f5a3784fc47160679d86cc594c2ad80f965a7ed9362d31bbb7dd332876b5bc65276dae474b403590d71c2bdfd60df10b74451d4a6164145ef2267b671553dd8499ae515a3aa0347ae5c6c34ac19c714eaf72b16b908b35bc41bad9a77d716174b8ed1eb399260cb1b3310e375324fd0d2c533043048fd11c75ec8d7921e21911b74cc819fc2c3d3dfb7cf558063b9a40c56f01542b4ed9b97cce5c41ad7cca51e2717cc82b55d2bb44acea0697fd55107be50c2a276c3df20cf7d26f8f21e6ecb4d8e80c63a5bb25a9254d305f0f7ad2bc1f1dea4f540f82301cd6aebf1af0e9b502444e4b84a6bdf51ecf962df8718dd44a45762fa57a5b97149361fa57a10b8187789dcd115baa3b77223c2fec96bdceac218005c1eb4c390d8ee4d8027ff5edf132aac876f28a05cbc6d21cea72aa1a2abc2c6fe5a7446b64afbd588f54f1c5d2c4f91b8c92d7f0bf699fd7ec793b5ae156c78f2c02a914a2cb2e64cd14bcd0248df81a6d77715abfb67a02b9b85f963db33fe34003587111bef36565821649f50cdfb24e011a7484ed955df650dfa36abf8ef4fb270b4a358f64faf1ca8211f2083b1624ae7938e7084c31e7264149d545b3f2e4c9729988a7da931b4cabb363aec82bc29f791d005bcde7d7ab98d9889015ff9f73c52b6b473f5d88aa87c378610ecdbf7d89e10adc5c1111bd0bd3ab1ebee97d7a80b9f963f522cf6a51ffbd84e646bdc457fa9eec97f013cc0e620601937e8f01bca0e777cc81c3970ad8270b0c0315557b73a6f97999821abe736c1aa106c070df1ce0b15e79c814df327ef5308eef46f32b5aee34121a8d53068673c3aa5f96c60aa0370dc89d2776c4c320190b20595d89e4255b7f8066190e90cdd77666902cea8278d6b0d98b5ccff5683a39bcf8c5a0404ccb9b92912fd0cbac0bd0eb257ae9e3b6336769245ecc6863e2c66a5876f8ab52d3f9d0d7c633e790e09e05e8424b692002af91276ae080eab237a3d85e12d726f1e1b354329029a72630f76d3ea146389b12c013e806e4ebabc0c78fe547a8faf8a9e8be6d4d272caa541d265c1f0dc8c7aff58eb50de24be6388f6a0c831cbeb0d1100870c43fa138943269b9dac79e59b50de3f3c9cf01be24b8a620b17f18125433686e9f163f27a41c10cfa5941529cf4eccce5d21478f4f9fac94374b6961ed2c7101ee5817ae562a61c99538d4563bf51e3c5e0a354e9b73e752ac0784dd70274a76b630cca60db36ad36dfaa6ae08372908444cedda4582384ecdb3859d7e4d0de2410154eade43f0355ddc6e80c1f5bdb0e0c42eae961c93c5c2821d52dcec957fa1916cd2befd98f574400107b774c5723d6a77bf2acf5dd21ef587968b3261987a2455a42666e116bd4a5f9b489b40290e46ed598a883dc576fda6bd8e7191378752fb67a8e72d41ec6b522aa3acb521d18e3dd7a132044758865e964aaec1cfc6b9444958ba86b5afc71864ecb6a87caff9933516a21ba3a2aea28ee9e42abfe6d7ee8cee24a23c921a1706182198f87fa0f3e9b6938e391bc9870617040f5cbda842f0c1b878fc164b81d2046c4cd517e9c2a943a55e58707c05c478e672e856010e808d20ae0b7c422cdc19fc8f340edb85e6669da849dea1e94f4e57231ab4043c84ef53ccdf59123e65893d403c44ff5bc65e5ed781cf54908e83c77a285c0023eb1f71286d90de17d6ca4ce9425e8b4c2f5901793648cf519d43cd1176792bcc3676c2b1154a3910d075ed57bd72e6b1aa55118738ef9418d956f644f8091dc17ae1c5a0fa90b37a6c55e9dd0ffdf92795e61ece8885149d26b69e0a57e4ffbdad6f37e051514abad284bb46577af3a9257010130fa33d7a13ebe58a3b4164eeee6d3544069b283c11f56d04e46bb8194fc793ed1d320ca120340ec38d1a4ba8f1941987eccfcfe230f32e34819830838507cf5d9407baf667437b686c9ba2fdd3451d1b3a23fe3b1f808e56e2407d020e68eba1caff4d303601776e1f25a322d6a566c8f8dfa9edcfccb17508779164d5459d099c30023978bf1ffe20998ab1d0aafc3bb7a4dc5252806933009f9eab5528a603dd7930c6cf6acda0a9d96b0c8e4afab9645afcdccefafe256162502460fc99f6a3d96c4efd732d90d0eb12d0a64b8d5da0d361137e1605a4c5f31f9b629ce9e0b03b07bab3e9a8ba9c6cf7daae4bb414c7e9bfd6c1cf3383ad6c9392a888728a6c4a261fe9ebdbf52965f1fb165e456ff760022d57f938fdd3e5c41241fcf98a4f752cf32fb7268be70c0477155a3c6e96e73a278341b7b36b23169403d9a3153acceb3dd5689d90e8ea1de9ce2e975012698a8affd019909a21271196381cfa770f561ddc6874fec5ad6b08d10f1ccad7f6674ceeec0ee15081bbf14ffc96850887a4c5018738f160c584d06f1891e60fd59ed41bd21c0a16335d7aea42358f809353c4e31b389b7a5b6b640b647ea9117ab0a1b2509718b50eb9658b5569b47d8743b62be9c04d562076e91d5d0e7b1d35ecd74e862a038f1489a1bda38f70f2795920dc9a0fc65d288738f166f40313097d341b985df50b6645516b551e719371b622f2a4919ce877c4ac6ee15080a4eb73555f0b07f81590deefd9e94eddc6fdc1e4718802ac5b6b2acc839792a459ade8b690c15ca4e43dca387abbe2327b1e17bd8add502b41bac91af6b3b4268c461008007c3ebad1c7e6396b9eebea177546f9660400575c9090931cf05ec87979cc269d6f969c056cbcacc62a1e2014d4e20b4e14fe24db33255976a7c569024bd7e9f71d3d96e9589a1b03485e9cce486dddf1c31f28d6cdd46b64a0e6156ac8a6bc16b29f1b9511d4e9ded7b07990888360ddc7ab9f03e0d2bd60ae3e493e192740bea098a0e934fbd724be37438fd56283ca43165f1f4630798c80d6d7c33ac46617696c756b22d74db9629a4d91c3f1f621ac1e049bc9224136d2b976291aec827bb65c2a8b7c11b03567849db69f3202beaf943a9b7c268480d389d7fd246affc41a98d18a14d4577e8027fbca630702e49d9bfc8eb801002fe3cecfac9b913d5e5fe40a485ca85002d76e7955ef012932f778eefa7627bab0baf1eeae6852812a8793aa73bfc73e394e84c44f028e86397586777456c4b56501566b3fbbb51536dda4fcef4e0e9c2e63f2c7c06605b9aa6128ff8bda7a72760e97e0e0946097e78148463776561c872ecf51deb9155744984f8c183854e1373311c943c72ae56e243f8b1be6b93539b2a9f9c74650ff6bea71d25cc962acdffe66124d5aa7aa3075be5bb62d788b8567127ec6f2f3e42b2464ea23603f8037a2ccd9fe5fe8a0e09199d0a9a65a261d05e7c2d214548ec65ac531fb496d2f80a8fa9f989c694d03936365094b6e908534581e1d79cd898c407234847020a9d2a71ce6acdf536059068818148e873db8166711c01a43f37ad2aae638fc5b0dffb285ec573128c5473b08c0b3a22ab304b4f68b060d407e592b343b3e739c51467f37115e17177311dec4414b5ebcc1ce15b9216c0ae992c96c893d5b63e9cf9c5b025d172abafe195c2a38c54dcfd08b81e7035c3944062237635f22f9ea92a3e4b633c737d32f1e29c85428419a355a4ce5b13b58dcdab06a81b0fc0807ce25e8bba898d64d587100d9ccfdd5ad95bf04d6487169c85b825e6a9ed69f41d0026bccb608aa4e080209e52e4f770e3a1216ab1a4816a016e93a2103e9c8948af9c36ef0619090a03b140323309bc3a116ec0e64d8331d9417c13dc0b34a8ac08b255b9553832701dbce352d0aabf90c0fedc566866f54e9261af0cb46207c7bdf5fb28e08c4ed3a208b50bb2361be3479ca8e93c032b5d0271a72e8628ebb67f5cd308eeb8caaab8d3b9e95f9ba152e9d1b935d508afa364d87f12bb6e234e478da7a4027098e766107725030285b6a333d2a1da109049fb856bcb0ccf65b7a9406d3508de19315845b9b4fc9873a0fe49baaae3d222e24e65a0549b464255999fa22ec91a99cc8a5fc2f37dbf4f235a5baad0d88ce568eb036c8e82cc3ed862e276f2288d578d8daa8d655888176c87d6b3cf42e1fbe82ab3b13250b487841246abc618a88cc480ebcd2cefa2d2a536535e82d5b86a734e5f6e5d52906e5cd20f0544d42c79e8c8dd50c9774c794f48b085a6a35edb0d2813ea97125c083ee8bf23d15fd180342fe3fc6375d177834702bb848a94eb719e7d59e96732884215d69bf2c54663aa99e5c5012154831b8d6e8a267ffeb432eeab2c155e60b89a01ac7fa2e6610029cca3882b48500e38ed99319e5080599c0c3021c1aee687276a8ac249569b47215e82cce5adf70888670510ef85cae4875745871cf14eec6cedd631427c50471eaa978a839fd7ec967ea4a4247b6d05d7589d4d384f311b0cb5ee0bd5b0c0273812bbb0408d039770335b5333ace7c1d4bae8477b5b00298248d543fab3832df7b80abcffcaf6197fa53e7bb7d94862c6a7e793c5eb0a92f7bbf61e2c24bc6b033f84e9e79469dadc361022f7f74a909e43f491e6d663ed07e36107a563a4b980a85f6dfde855b74b72385310e2f4141e878f47c924936a087b74ca55139d177f140f6a85a9c016a89c8d30fa3b2e3bf8ac03e1623672160f46d5eb07572dded039eb0175c4c6756a0c9262131e2de92e7b93f35a982d0ac8247bfd67ac1cbdbcb0c4896ec72d76d3d768be9cd032d94fe2ce22cd81d04ba456197f7d82e91eb5593854b236afeb738d2977c2094dfed5bb511c353d8b936577d14e5fe0b8bbb71721129fe190632d852a15d7b5cfb404aecefb6b964ed51452aefd4bc5986e5e417bd3aedd9ba25bce6c53e06e54a5b5e7096c02e2f491ba75c2df0e649e891f750238797ea4a658a0b496704239f62633fda2662952ce3f00383655a7dd0e36212b5b4e741cf3b27624ca8921a86e05dc28c78ed0afa741712ebf666a7e9e7acaa57929f6bb413173a9a643ba03705a60161467689ae707876c318358a6c1750cb29100844c2ce71407b974d0825f76f60c4eacadf99bd4ff8386bb9e94226297672bbe6eba06137173e894279997dbc5be0620da889dcc9309427c025706f7921f7e9197c4b7d0b5f29b86ffc7956b3ce3bda4826e2388263f2bcb1700dc4c5fb2c23fab7f4e97bacf14654cd52edca75c9f7b4383dc3698ca961da20f34865e060f6df32216ad50d37e54379659a246779cdf94af56666764cafd74810d19841f41844071e94eb24d2f127cf5651b087e55980caef473fc4e1ffb9ee32c3562ba1ac69a8c67910cc2f16f467213ddff395c7ed6cacd4a92e8639d6d4c5e46833433ee82e0e58c7195b3d645750e4b1e41c414e9d563971b7fe5ec2392fda3f0d606cc81ecdcc673c47b236139bcc6310b0dd5da9b411cdf657ab92f9fd822a15d2e1131afa16e7127174871533acdfc14f1ef5ec74a899e4d2c8aa0829a5809df5871b1436f3751ab1222947fd5ea017c080c684f366ee24cd6e134bd50e48cb7f8ba5a6b9da220efea42e297a422947b45b3b75abcd31b1ed628680c1b9515445ac47a1b733c20553ab0786b33293558fcc49955861304acf6a1831900b3bc565f11dd3e4580ca80aa8ceb25b81d50fd5b9da1e270837c86c6799e646243aab49d20c02f7cce5ef0aa68d76843c65d60559d06eb8234ae346da5a9a1ede56ea85a239de36660750dd5857d925d6b3f725cc191221142b6841caf464509b5f1e5a5bb49a968b14c4a30e4ed310effa294821ffc6e8ca2b6225c12e4ebe44e6120a8337c0bca95f39860087e665ec2f59fe97767cea46d4608c8c2378b7c6c5378b4d93ee48e446a20acb943fcc406dfda70dc54d6fa4ed5afddf5f7981c125c376c60964050def0 : ℕ)⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem gaussian_nontrivial_11047 : ∃ w : Gauss N, (U^(G/11047) - 1)*w = 1 := by
  refine ⟨InverseWitness2, ?_⟩
  rw [← fastPow_eq 50]
  decide +kernel
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151
open OMA.S_oeis_a113890 OMA.DecimalPrefixOrder

private def InverseWitness3 : Gauss N := ⟨(0x1805d948bb0faf14d953b677efb59782702ddb64fd008336efad4eaf350773f8664fc816772d50443b968a9d2c3a16f33e8f93c453dd3af43481a2f16a6a64b7f3842f67e1ad2d1ad3588723ea005fc8009149e3b6c2dd03533c1176654e2e7a8206dd267e14eb68570ec94960ec3c2e039082d0942db3b4884803c0551dbc7545691f6ea963eafb86e24f2acb1ba5876b9a4317d76944c16f3182a8dba59a42706b15f61c56160ef10625818e7119eabf03cf2525211a0d27fb75fa58e9923ea24a3f3dbfc664a55f03cf0ee55d130517a9dabd1c3bc9b38bb3bc629b93fb810abd4950f2806c0f78ef7eb03bd6eb4778e0ae5bc922d90519441c66251e271bfddc27cdb23cf2c3c228f0a278817d5222a967aabebbc11c0e16f0846dcbb51225891a6bbf2945fe7cb9da0d886eeb438ff89141944b77a65c9e6883217e4814cd3dfdf549d0fd974bd477ce3ecd39ca74938a4218801fda4cd4be3b140f38981e80612e27abeb161cd7668060ca38b50be1259caac46e01aabb58382fdf1b61d28df6668a2e684ac401a5be107ed13f7aba52fc0bb7f51c7802508276bd31a8fd448113faca9e1a58c4bd03b3d99176d4b45896a26db4f088851f1f36cc4ed3ad5d502f23c50d3ef4ae5bd3d927773df05d9784ac1530d210da64789ce60562a2707c6641c6450a0d37c1373026fddfd7fed5376250d6ff4210875eba79e4ae0249aaefb5489a913ae0bf1536f98ebb67d42c5a5f93ab42e25b9941b72819efca4ec214cfcc695a44749cae2195dc218d05b48d92069f105670f76d52d565717740c32b63be6d7bcfe6d578bea1008378b65ae7c66ae11b3ebb523158519977118a6bf7930d9832be8949d23e9ec1a194630e077d05a6426f4f66d3c594de477ccff6a3f47026addeb097c86127787b10e0dad619a59048c6981d5dad533ee1155a8cc92e4deb8ebf042d7cb157ecc4ce6f546ddba79d8591fad14528167f513e203a6283459734ba6279fe2b9243c250878266882d8f2c226f238c9648adbf44a4638b2014dcf36fca75a625a1b062326c0bebb967db671f5a5fd11aba944157556367d0fa06a69034037499338ced526d5e2682a6600e62499e3fb1f8991e50f483d1fa6ab459e95e489e0d20b5b7e5c612c2f659df7de17c2b513e7f1a222db604c176c48eb53419ec43f17209575d4511897d5e3ade848a51b09b00c03c76b87f353273819b35c026b7f181d4fb985c023848194becd0f81619228e34c4d1875b82d6f651f5e9eac4183e4af46163da93a799fa8ef4eabe28880477b400b31f64860182e96f99f6f9b91c27d21c626d2b4b340e0b590e91701626e0c495619863e1d5643e6fd4f7c128bf776aaeb06d96c90a9ba25ba1687c701f19e13d5dc28d21531e46b6fb06d21f76935e406946397da892ce304c34b95ab17ac8787513d33af8079ba46a1c8c29440770fd83b8f7dcf88549dd8a0c1e77e71ecf38ffa90cdf9a4f6d5a5f5f69a7ae92a1e265277a2d6d645056951ea6436f3dbc8f73fc841ca02b360ed9f204985b1ca1528e5ca9f86359583beabb77a2d8eb2d389015eea885a2edc50deeccfe83173577e45e8e725f07d2beecafda6a9a7c6e2bf0e286e5e94cafed86d26e4585d6bfc557a06343db6530e62d058b919e253abddfe0de3ad3ae9eea54adda2a25b6eb6c1484b8e003086ea2f9e161f4fb014b9cc7382297959c0d771bb45a85c8d9523415eed0145f133affa85e7531f0d398ef9828c839d060902cae4d2212aa69f9be11c9a2268b17f9b6a0925ddfd7d3ccc96fab338e58e9b939d03c3c6dde6c84625fc418952868f169cb788ca456b86ceeee8aaaccc51fb95fa12b8c131b793d09b3d9568604e940e11bdec5e4120d1ba9a3031cf6b73a8b7f2dd44107d9c83a4c538db8430c09136a4b2888f9d974241acc34f063adef7e527f64fa1e9220713b83a5d522cdb829728158ef3ac3d2568982a5e831363a6b32256db93a46635db8344bfb32ebd23ce9962c8c2fdab4b12947bb9d05fb5c945fd9b108b81e08b761b4e685a31b4071a0f433ac97d13edfc1150ca23cfe537089d8f03e27a064d3274cd5fd93afa57a77fbc21fd992b32ca28b6bde5deb52402892c26edbd1eebc3ee07f1d1e2f02a37f80e5567b34c79196a90f552a9111e2e6101bf767a0bf360f6b91e66dc851dd634486c4aa03c551757c4d96edcaa4be3cf3b183ef3d6c36e53aed2eec0d6e8e2914e713cd3c67d419d2ad8322a662966283f751a443e5fea2f00593d68895244cb48e2840b7832e2caf0318882de699ebd56fd30052225903a07582dd9bed8d03b027449bf8f770011e95c2211ec272f13d60893df2dc48160ac983911b29998c63fceb4c7e1b6e432bbabee7c84225be529d21ac1364d6224f639c13f5673b24aaf7437787332d11972acc3ecc7f7c29b90a15c858809591f3cbbb76930486a9201159e52130f4e36bd95b99af244435805f6a2dcdf78a6f9419a431fbe32ac921702af70c4e3f5d78ac1e91fcf93dcee7d0a66c02f2a4342642c2b5c953b0184ec197f07ece0b30fcb425e5d4d61b1904a300329da9edca1caf0bcd426be8bdb58b2f918b59a440c248a5d989d64de37f367c709afbefb6ef462c2aae152243f9024089e3516c47bb064def44a1db87bc1ee1fa3506dd304695fb1cf674fc31e6954bc7d4dce8643ce5585a2e55685f8af364ba6338921af833aceb0e3f43daacb64368466834ff3b7b1e60c49e1c02b8fb21460cd07bc9238d46ab3bbd4f070cc1224ff7e8f80062ab00cb59ba292a7524abdc140b8fd8f41b5b63be85ba4f322fc0b9142bbbd814ee644f4caaa05bf4bc034f32cc131237ad260d90a85cf0cbabe888f3ba9170aa110a38f5d002e58ba9c193733e1a40b4e4777057573f8d9447a0dd3bfd6a0125e403d9160a67d820a7d4b55c5a5fe7b0fc64cbefa6fc626254104351e2f564f961973cc7eee8c866b50d424b70ca9f5a96b5172dabf72a552e93bf6ee96847a9f75637b5390ff15e84246434efa310752c2d171225be1c3b15c42c3ad81f8f04b9e8b040acdfad4510469b1cfd0ba338549703bf7bd89c082936d0e278ec95169fe158da52d03cb4e8d7f02b4d97790e1846da68d6c11d334d57a4ebc2ecf9ab52fbdc6f7b930367fcc17d308d6378a8e23ac39f92b2fa432dddde3467dd97a8c70c4e292244cec3d4752c9a5f16ff672de88863b84b928599071d006969e49b33b21683f68bd4a3b1b9890cc99404a6ee2fef7ad1bca9b0ab1b45c4078240763047ae8be6ccc01e689c00309f1ac65c81eb1f96ff5d83d314aa48259c1b56142c1a5559dddae30d8a71fa7b4d62c8a34a550c3dae81330197f77f6d4b15e94defa698d00cadea5bf58ebd621eb59f065eb9846747a18ef3e7c9dded7d9e908bbcf2393c6cf26d5a15c96ae8e1f2a505ae00291df724f0c61e797a5009d3fc41d67c5222ac93f838004fd170b7faf47ac8727c49d138f446947ed0b2d4bcb4436adad1ce3894fc5fa1ab8209415c4b66ca63068ea289a278ce5583ff05231f264942361a238e63549de7dabc08927d26dedba2a548dae6ce57860b74524df55e712dd7887a34be386a197a1f2114bcfa6d5c0638a6141b315f6a38e2c5738db745d7bc207d9eb266821d1f392e129ab29e021965a386123273a3946997b3d5904013afd8771474c7d8a482c1aa06442152df5270ee2f506cf0f19ce6915c2ab395f035a0dcd6144ba908763f608daac46a5f15f1884a3fcdc38b5b86f3ad72a90bf858ec91aaea2a5812b1ad8e838d16b52fc99b3b51ce03920021690f361e475cc897e1465f38efa7011e28354b04ed13a831a8fa16d0f466f265e84cd62c0a9f14add8f066ab8fbdfeb99c3033f96b326577590cb9b50b075e89e936f06d3e09125c11df76403355f53e363ac24ed1f1db901e0bcf8aad6628d28d811aa57e0f928a25a2982176be3becb7fcd525932a80c1892f236993df62a6efa820740bbda020ce901ec4bbe33d45d9d1cad0c53e754356caa7a4b74f5ae93c457325dbd4ba9be4b0b06740a27cba11d993e8278e299352ed60dfbed039d1c1939399d754ead585d02dfedefc45ab15e54c03019a575fdda29be49748752dd76f67568946d5a34ecdffa289d3e8866c284384424fbd35dcb81160cea05584d10656ab976810ff048a4a3cfc4692cf5c3bb79b9da66cf855e3ff9dfccef838d47412969d2c5313d2097ed64a13e90bf86858abde3ce30578044c624b1f818c569462ae0099e735a6b400fb489a694e6a1fc611bec2618bbdb6be880a503f3f77f2db9c9feaaed899541e8729b1d25710b0e3a257b21846d426bc163a72de553f26bb23385b621c9c3e827ba66888493b69d963cf0fdc9713bd0a483a2c0766767f10a8ee647d1dd0a4ea5cd782f3e897a8fa381d63899efd8d0fe8cf0a808917a1bc596f18a54e15ee02c7508b99b69ae1a61a9c48d6ff6183c2a3e3ad2de3baa1ae1d8305a97ac8f9514d85aec87dfa5b35aaa661a6eaee07fc3acbbed5432d8402bcda2e73352e027a37aa9c16099a202c37888c6accd99bf3bdad730d88e76e877f6cab2aff48de1b541deb8a1bade60a294d458a0050f73d5b427119bbb2561a1bd21876296dd59247095bf10fb9a1dfe468c834e86503fc2c93e1bc06c4f758d99ad887bec74f6a1a5699e2d4e523ccd829924642bece1e2313855317aaf269d1912d9c434dbc71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c5ab : ℕ), (0x1759ffe8f46c8f32d029420e71c435f57af89044f5e029fd98d5c1c56592a885dbf71e98a2de3b1e249b201085f8d7700a752ba60e3c476644f4620dcce15e738624a76195e6db473f5a69bd58824516a093fc7aaceca74647532635e7f38b32c35d0788c2754dea9403912965847b74a34b056f4dfb28bf86b4f81c2155a4558d59d2af3740d8cff6262a218969e1f7ee1d1958b7c34b7798f3afc0f498e9b866f00d89810679abd969f42c4294d8b6b0b2843c32415eb2d54e25294052a580d89347b8dad3b66298da8037271690393fa285319ec4d4c9332763568994a7856aa5610c85d0f1d2f3045cc23bbd09eca0e9825c86e23e3a6d960f00c20a9d725c07269ccf7bcf92712b2e4a9afda835b489ed901e81b1aafb99ce8e4dedca4d388d0b9bf5ccee84aaca52fd13784125fa33f02b86bd235ebabff9518669068b006bb471cbc5b186e34f35494d0dea2bd71889ce13eb4953fa23e85ffdd377bf05797c14ef90a4f44ef0db38a5d151c27fe02eebcbd88d42ca7a6a029187e8b865f9ab320c4655cd48ce8ff7dbf1aea5f2209eede2bbfc9672703faef2d397c4e993f48cb493b3a340e19ceb924defc3ce7cb215ce4ae3b5ab61aaaf911b01bbe755ddd604d33b033524e27b2e7f8967ba15e4d8a67685bd5f4b77d0cf4c4b0c41a89cfae85f35efa336b9b2db8a8e034b10c9d3267230a2d35719b4a5dadf1fe781086a5bfab9db2e9e81c758f28add55dd71ae46174f14a3f9bab8d205db48a2c27818b0f3790fd35847a0a4f7f8a3abf6ed8d310a63f5447faa11a3702efe0b54ffe7fd015a612c0b7b273c123ea4562264a0a2a3e01e8cb7324215965a71cff933a5e48627d250144c6d9bfe04577c2a9d9c41b74b07103ccdd7a060bb143cf127563504b818ea24a56015a9eeb9bfe9d4be521688a3145470757dafe0892082992a044c409b5437e095251d3cb7b40440c0bea84e8c3b02bc99023eea7eca6b6ca1941802d8a5084427c3ed406490d29faf67867b6f8a2c27a3bdb0648f0c936aff673bfbfd0d5d613d895eefb9720a20d721fc62041dd1b8146215375b44a76b104cbadf082af0c8401cb88ab49022b01fe861957f1438a6bebd3128974dba5dc24325ce2f245da03c2ab7e996e8826aa1526595d4e6b92f0ea637f19b87244a6f0e85c72cb7e27caf2bac574a256b9834d6f96117ebe36b3752b65b2f2069e3d7009b1775e6e8954e3b3a5f7dbc5e6753b33f3c97417928d47032e3027b9797524cfba4fd9d6c923e0c80a8794529473fb7e34adab80862dbcd55b3580e666f2f115432deeb71adc56dba8880a7bb1d9dfe3d6b0bdb8426b3a97b18a1d4c0ae90dd9f115975ec10e803d8b0832df32e1cd7b3750f85e74bcaab925e4bc39926ce6451a655f4c3f10b58eb4e6a5ab3f600ae0fc2c3362393db0a11d4965c902cd8d972a96609b98ee0883ba5921216499e70412e3c55b913efb3fc9c33b1363454e4628e68c74d68f6456d697cfff0bc5b98e9739e2a61713c914cb9f0ec1e72141ed38e6fbd7caf0c22e20d37dc5c3209a2cfa60d00016fb4038ac0e1f6b141dd83f6c4a7c38bd954a52f424366e133de259f8021aaccf9427f62a7bf7db7c201233e7764b1b60c826d1c5c97d073c6a54541a9f51688987501e124e95e30c58d7289527e584465f78765acfed835444d9d13917c83a8bc38f0df15a6df7cdcefc50a89b8bef653e0dd9e4238547db65f08cb1c4678b2b2845d64492d96242eab2b399aedde320c1153aa6d648e2ece0aa87f3057453c99db02ee88786c2af592919ad1b7f27d81928cf0a9f7eb3156e262a6f3b740a43c33e4cda7af822cf8546dedbc2fcdd0a4d0ffa5c7166300a9dd2209b835c846249e8910c40ad95c04981fda704292a3a7ee023f4debbd38bc63b8bd9968434a70bf6df83f3a670054e9aaa6fe032efc83cebfc82282879b9fd943e28b7b4c40cabf490e0b6342709e3f19c3ab70313a4ddbb364bd96bb4d91df56f98e40a1e5e2481cb94064b8325ecb6aa9475a011e213d38b2453f86494ba4923e545d7db274656186e318189e4a6fa7dc22735d8d9748ecda253e0895abbf68c64d63ae606d18777d4fd59500b2e01936f5480e40544319bea0916104f67ae3c5a2e8a2f7e037e1970ce26655b68e221a97d8d102e30e1b5098d1afa3302191ab8434ac9939d2ac52880d6dc42eb81bd1561c926712136be934537bbac6f0d4ecae7f4ecda1c3e28cee9565181d1386a85dcdcb2c8a9f1220e064d7e211a738b13e880d254552634b0bd34e27cc4798ff20774a52f1201e4a828af45fe2d5c3396d3f9333f6ea90787f21f3e4e22a5c64c0e0e8ef9a0f17039d4e316d1f2c1f7e7961ef160be3c9ae0e135c4795c0870a4de8d438347321965ab1930063b7cbbda4212b1068fd508d2e7f7b24ee6f2397df6254f4df224b8293811a43690fc6c47ef524c3a3cd3700c432b9c1b966ea94d0c70b7abc8b23acee983580c6c002ac3d93b88f675cfec0835d00d5438b1d167be4060327750d8e767bc4b277da0861ecef971312eb865aa99698934492757a4e76903f2408cbc2154834e1730cc4b94865ee3f91de12faf19ec485bbedd36446d5caf7d41953ec1cd1ce77d09a10a6cec5d325f7bfef5d37ba26405eab5c10931a753a053e162418f0b9b254f379f2734de8294e8efe6482dd2606322249abf0aa85cf5269fb4fd13658287a89bf3d3afb9faa744246229991d31d080380ed71cb1804750efbac52b594d3fc7f633421ca85984ae93b5fed41f5f0f02ef238e59f8ffe8c6399fec6ab188a5d3abddeab02182c5bbb9c948ce50fb0fccb7045a38477e4f77ef992410a2d875fec1034d54f31ccbf472e13b6466642220d7ae54299d30fc042014180d710a9979aa51e4daf2dfb36ac1c50b7732c68aca42240597b958157eb824d63da130d5f214f69a5558f61a1bb3b80d393c766b942c40c2cef60fbc965fef780a62424acae17a8817632c940613cf3b7f181bfad1d23e9dc11679e239e0ee620aa32d3a731a2f1cd457cb306de8869eae4e1c495131887f9a6173ee0b2ce41ffea702eb5a5916d3f5ad443d94290b71bc2d040530bec1ecfc3a21548c6d81f48e1e3ac069ece692a7b2f95febb3fde52fb456c5aad3a68c2503f632499fb6906a17ce9f649c90018410f0c76e09dcb3a4e55b565c1072f430eed4b926a6165e751c0aba0e230368663f13d2014c21c9d2b5c34780995975afbe133303a03908b903e10eb48af622829264ffabc45925618966cf8a9fecaf33a54c75d274b638b2eebda2b75a0dabd0360421066d9e10df7ad42263997e363b5f4d51f02944c3e38a2c76b5c5a43fd8f2617e2c824e5114f69252c9666eee1de3697ff8209016e5d30453e0acd4dabf58db079e2b8d165f90d519355ff39e39b26f0d5d5dfb1164e513fd5dc0b76da800d2cf6bfa33b9f77ac9f94eb34df50f4d830be23a7e0db713d11d7ff3453fc724f3a64fa4c722f55c8c18c76d060b6dd584c0a1245e1a89c94b78220b24129743ac4d3cb8565b7cbb3877b6d6ef9bb9c352c1c27de45f730caa42e54d73fc072dddd3bf9a8d39ce663b4ddb9443b6a06cf99090d5435985ab9161789a51c5bb1f4ec7b2cb1e1af8f34c81e8bb7a5d086e4b37bbbfc5c74a2e9c1e296fc9e2e8ac357c145aa572c7481c31c641a76c6996179f0cb8a520e08d58f6b9de47603fa36f9d64f3074ad0af92b63dc624a224fccdedc5f61f0b46d26046ab99f8d24ee6f8d26cd2318ed2b336d095a37a846c5d413f98ee1395892213a8cd7a2febe6e690122d198d82f016cdbd0417f57d4730fe051f1cb71f34af99ac60418b9d726ee5e6bfb6e91ed977e53c04d239efa836a6ecfff2ad075f59ed2143989eb158d7ae8a19e3538fee082f4e840160c4d15418aceaafff2e28b149d92e114914aa5826906e89ad772590e0747a1784b9631a6c861ac132cad8d49f3c9dc546153c886fcff21768c9b7dccc5a1486d072b2b14c8c2bdcfa822916bc2969047a1efe48d137ab72c0832b4467cbcd3bb1e977073e3920b962a66c5b61ed02dd2a9a3d6e1f8103ff915dc8437cbd1139888fd462818a0d47b7d54cb07aa7f900593315609ecd5bd070ed6f46a81ae08445069d3fa656b3653d66a52d50594ac73be7d5b67ffcb492d8eca003d7dba35c5c300aaa8f319fcc8d7d5b8e5126d0b6ac531aeab7514dd0a8cf3e75d30fe0d71681ff4f7069013a1235483740ea6ac0fbb28ba4dd9903a398ae4f418e6a0373436acc3eade83e8230dd7f95038906a78471e614f8d31dbd1e377a1a801368dfc5f604e498e27ec3cfb2f606b0759bc6ecf2451e8d5c3c142ee1fce99943ac2404af5743bd7b9e7b5d2ae0f14ef7a7b14fe5871082e32dbbc966a23083485ce61ac037cd9c8a52bcc5c42c5497efa707f99c5d940ddd295b85362a8f476afb8efb054546c7818a29a60e4ae99543dcec983980a3a4e58bb0b5f9cb3e14308b3305427b7f48bdd586131d517dd4b7aa969d90dbf790594e1b35b5cda6baf56610404025fc3f44fe6a272c839fb5af9153349e0fe83fb04236aeea5e07fe44cebc41c0cbd3aabf7ad13b14d3cd54efc36be3101b1ed5ec21f75db3a95a2658b83b034374ec31f4fe27b8b35bbe121354dd0ad8956bd1f979c1b7f8a37dfc28aa4a47f62347f124466b200ab9322b0c127e54659682ce8c8e63b55662f6db6643a927b306d945de1fb4c3a6b02a08907e31b4a5d248c402667e8e1bfd47e0aaa8ee7be69949a97d3363b03c10695ca55374db99ce5e8ccb08caa9105bba2d04baeafb2deeb374db3e20ceca1c034749ccda252cd1ae4fe90d05e16664f35a42cf123291e984f7675cf3c6f897a27e7d5247f53d681fe52d65a61daf87c31a8cd6f8787bd651d6b803f154b6f385bb4b0cfc365b39f7741f0f02801033bd6e7221f38a80d79636cde0d6deedae4f4d89ef2844e71e45e8dcf13815c537758f6079aec2a816ad3eb9ddc1c665e227d328f62b255c3f6627f19604bd6eac17ae2a8caf20048e992d014ea74f0d3fc0bf0c36bedea67e9dabbcbcd8c7623b78e1c7a0994cf3f693c499bd0a2b1c36dc6298be5352e6809776abafc019dfe2f191f1316e6eb6915b4f2658921860fe67775e71c0bbd277c0bfe8a045076218109001bf4b1576eef55b2f3b61046270b99b0a0f820ef471c5f66fcd7cb2dfe9fbd21847f2a94b68dc94407e161358720712ef2c768d015686a73c78b1d79f62d04d21104819744ed8af3d84ca7a0dc45022260757fd8bb76192c85eb031c5bb7978e73484bd1d37cb0f363ff040059edd116ff97fc57fec353c855e513f64f554857fa8343531443cecb0019aed7aeacc4e81655168f8928d1fd4b485fe6d09521b260ee90d3534bf591843940aa04431f95a98fad496c1b7077442e5fdadb869dd5d9df2c30867a7636035914a4671e2627ee7082f815280fb94cbd9c1bcd4423d5591a2213374da20a2e3b5f04a6f83485c999ae01e0bc52a2a3e850fb864e03d7e3ba9961e71a23aa301c145e1a8aa2463bf7f54ca02768fb6cf050a9e62a0c5a0b3d2e70a17dc1476275f6e511b563174fd83bb6a05e6ff8e02639e8297c8c12aa88b55fada27e7b4326bb11fcef2cd0c5963a09976400f1dc08da0c840f83a6b447e983477b4b026ece0131bd444fc4906c6f52c4fa04837200e43f924d15a9481cd2daf8c066967634bff69aec4265099fa682d20ab55b3dbe66ca8aa7f516db943ad0cbbdd7dadc524512baaa67eaff606cb0f4a581a85853649c54a54b52d9175f6d9f48fe884d4229fda1a8b62e520dd219f27f4b2d876a975df4937f7466d49b7e4dfdd165d6f6a9ee731feeda00bf5a155c6204d08d90af35360be4025c41dd34fae43ef169c299d07caf75dbca220c1cc4b0f8cc272b6a3fb7913b4d42cb6df848a016dc5c0dc44eb7b40a7090febbcd5bcef509e1bb608cdb3c8914f266b2b96f5151e30f8d4ba35e59e6cff9779fb9ba9f59d212bdc62b0cce5a1b1ce1fc32c4243f3a72115619d7d972a1aeb0ca40f180bb008d845084a4eecd7289ed9fd8b195873c7eef74e08eb14c08d40a3d1a24e9ad164b1037055c957168f0ae9b8a01a51c2eadf13164dda21bfc4d0cff5dd62726566e7a4e849da68ff919d14420260004a5fb0d1aa23706f0791dfd915fd82568f7a717c2fdc8dc54c48f3b77b10a68c8e29493deb3cc459ac1f413a67149b73f59952088a2976791321698851ece8be3987a535f58e0aaf0b721e99bbe772367de64a202899b28b7434ec7bc1753f0bef06710be7c0151e4f343c5e2fda1d9649e9826f3dfb278c7c64fc862031cfab11a7011c3c34dba6e305cca6b964732acae6f76d84b2fb3b39a0a6776b1cb250d2fa22ce567e9b8a4a8545b1a162b7856fdbcf06e2d3a2de7e870e514159eb31bdcf4426e4d5e0a622198a9a5376da8bed8ba4e5b3f666cbb5a3fcc230d5cea1e849863e81ac64e026efac4a2e93a51b50f4c80825fa54d57846925647d52d2984dc4656d7f7a12c7c3446a626b845b010587ea83740439deb6233837ec81f29823bbc67514c4a577ed942310f9772e6454ee56c40757cdce9b60a7141b558f486dac1b806f3bd267ca997961a67f15e5f98fb60fde5ae251ed8b9b7a6ee112d738a85387e02fcffed1abfeee18b3c1fba977fd0177b1a360730c5af8ae8bffe4642ff20c65c3b3cc04c8efc7142c0fa6ae0fc3057af522a7e96b867840d918c3b18503085786 : ℕ)⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem gaussian_nontrivial_166214143 : ∃ w : Gauss N, (U^(G/166214143) - 1)*w = 1 := by
  refine ⟨InverseWitness3, ?_⟩
  rw [← fastPow_eq 50]
  decide +kernel
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151
open OMA.S_oeis_a113890 OMA.DecimalPrefixOrder

private def gaussianFactors : List ℕ := [2, 2, 2, 19, 11047, 166214143]
theorem gaussian_congruence {p : ℕ} (hp : p.Prime) (hd : p ∣ prefixed 11592 151) : 279097480933592 ∣ p-1 ∨ 279097480933592 ∣ p+1 := by
  have hp2 := factor_lower_bound hp hd
  rw [← N_eq_prefixed] at hd
  refine gaussian_factor_order (G:=G) (N:=N) (by decide) U gaussian_norm ((fastPow_eq 50 U G).symm.trans gaussian_power) ?_ hp (by omega) hd
  have hall : ∀ q ∈ gaussianFactors, Nat.Prime q := by
    intro q h; simp only [gaussianFactors,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact smallPrime2
      | exact smallPrime19
      | exact smallPrime11047
      | exact smallPrime166214143
  intro q hq hqd
  have h := member_of_dvd_prod hq hall (by simpa only [show gaussianFactors.prod = G by decide] using hqd)
  simp only [gaussianFactors,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact gaussian_nontrivial_2
  · exact gaussian_nontrivial_2
  · exact gaussian_nontrivial_2
  · exact gaussian_nontrivial_19
  · exact gaussian_nontrivial_11047
  · exact gaussian_nontrivial_166214143
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151

/-- The two order congruences restrict a divisor to one of two residue classes.
The smaller nontrivial positive representative provides the explicit bound. -/
theorem order_crt_classes {p : ℕ} (h : 2 ≤ p) (hF : 851418755510375755870492835550 ∣ p-1)
    (hG : 279097480933592 ∣ p-1 ∨ 279097480933592 ∣ p+1) :
    (∃ j : ℕ, p = 118814414941279863055496239717352280663397800*j+1) ∨
    (∃ j : ℕ, p = 118814414941279863055496239717352280663397800*j+
      23037042074426660201992698721114458558274351) := by
  have hp1 : 1 ≤ p := by omega
  obtain ⟨u,hu⟩ := hF
  have hu' : (p:ℤ)-1 = 851418755510375755870492835550*(u:ℤ) := by
    rw [← Nat.cast_one, ←Nat.cast_sub hp1, hu]; norm_cast
  rcases hG with ⟨v,hv⟩|⟨v,hv⟩
  · left
    have hv' : (p:ℤ)-1 = 279097480933592*(v:ℤ) := by rw [← Nat.cast_one, ←Nat.cast_sub hp1, hv]; norm_cast
    let j : ℤ := 112491499919379*(v:ℤ)-343168173881305345585018971869*(u:ℤ)
    have he : (u:ℤ) = 139548740466796*j := by dsimp [j]; linarith only [hu',hv']
    clear_value j
    clear hu hv hv'
    have hpos : 0 ≤ j := by linarith only [he, Int.natCast_nonneg u]
    have hp' : (p:ℤ) = 118814414941279863055496239717352280663397800*j+1 := by linarith only [he,hu']
    lift j to ℕ using hpos with j
    exact ⟨j,by exact_mod_cast hp'⟩
  · right
    have hv' : (p:ℤ)+1 = 279097480933592*(v:ℤ) := by exact_mod_cast hv
    let j : ℤ := 112491499919379*(v:ℤ)-343168173881305345585018971869*(u:ℤ)-1
    have he : (u:ℤ) = 139548740466796*j+27057240547417 := by dsimp [j]; linarith only [hu',hv']
    clear_value j
    clear hu hv hv'
    have hpos : 0 ≤ j := by
      by_contra! hneg
      have hh : j ≤ -1 := by omega
      linarith only [he,hh,Int.natCast_nonneg u]
    have hp' : (p:ℤ) = 118814414941279863055496239717352280663397800*j+23037042074426660201992698721114458558274351 := by
      linarith only [hu',he]
    lift j to ℕ using hpos with j
    exact ⟨j,by exact_mod_cast hp'⟩

theorem order_crt_bound {p : ℕ} (h : 2 ≤ p) (hF : 851418755510375755870492835550 ∣ p-1)
    (hG : 279097480933592 ∣ p-1 ∨ 279097480933592 ∣ p+1) :
    23037042074426660201992698721114458558274351 ≤ p := by
  rcases order_crt_classes h hF hG with ⟨j,hj⟩ | ⟨j,hj⟩ <;> omega

end OMA.DecimalPrefixOrder.Suffix151

/-! # Restrictions on every prime divisor of the 11,595-digit 151 candidate -/
namespace OMA.DecimalPrefixOrder.Suffix151
open OMA.S_oeis_a113890

theorem candidate_factor_classes {p : ℕ} (hp : p.Prime) (hd : p ∣ prefixed 11592 151) :
    (∃ j : ℕ, p = 118814414941279863055496239717352280663397800*j+1) ∨
    (∃ j : ℕ, p = 118814414941279863055496239717352280663397800*j+
      23037042074426660201992698721114458558274351) :=
  order_crt_classes hp.two_le (factor_congruence hp hd) (gaussian_congruence hp hd)

theorem candidate_factor_lower_bound {p : ℕ} (hp : p.Prime) (hd : p ∣ prefixed 11592 151) :
    23037042074426660201992698721114458558274351 ≤ p :=
  order_crt_bound hp.two_le (factor_congruence hp hd) (gaussian_congruence hp hd)

end OMA.DecimalPrefixOrder.Suffix151

/-! # Kernel-checking whole arithmetic progressions of possible divisors -/
namespace OMA.DecimalPrefixOrder.Suffix151

def screen (N a L : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => N % (a+L*n) != 0 && screen N a L n

theorem screen_sound {N a L t : ℕ} (h : screen N a L t = true) :
    ∀ j < t, ¬ (a+L*j) ∣ N := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [screen,Bool.and_eq_true,bne_iff_ne,ne_eq] at h
    intro j hj
    by_cases he : j=t
    · subst j
      exact fun hd => h.1 (Nat.mod_eq_zero_of_dvd hd)
    · exact ih h.2 j (by omega)

def spacing : ℕ := 118814414941279863055496239717352280663397800
def firstMinus : ℕ := 23037042074426660201992698721114458558274351

def clearRange (start n : ℕ) : Prop :=
  ∀ j, start ≤ j → j < start+n →
    (¬ (spacing*(j+1)+1) ∣ N) ∧ (¬ (spacing*j+firstMinus) ∣ N)

theorem clearRange_of_screen {start n : ℕ}
    (h1 : screen N (spacing*(start+1)+1) spacing n = true)
    (h2 : screen N (spacing*start+firstMinus) spacing n = true) :
    clearRange start n := by
  intro j hj hj'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  have hi : i<n := by omega
  constructor
  · convert screen_sound h1 i hi using 2; ring
  · convert screen_sound h2 i hi using 2; ring

theorem clearRange_append {start m n : ℕ} (hm : clearRange start m)
    (hn : clearRange (start+m) n) : clearRange start (m+n) := by
  intro j hj hj'
  by_cases hjm : j < start+m
  · exact hm j hj hjm
  · exact hn j (by omega) (by omega)

end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151
open OMA.S_oeis_a113890

theorem lower_bound_after_screen {t p : ℕ} (ht : clearRange 0 t)
    (hp : p.Prime) (hd : p ∣ prefixed 11592 151) : spacing*t+firstMinus ≤ p := by
  have hdN : p ∣ N := N_eq_prefixed.symm ▸ hd
  rcases candidate_factor_classes hp hd with ⟨j,hj⟩|⟨j,hj⟩
  · have hjpos : 0 < j := by
      by_contra! h
      have hh : j=0 := by omega
      simp [hh] at hj
      exact hp.ne_one hj
    have hl : t ≤ j-1 := by
      by_contra! he
      have hr := (ht (j-1) (by omega) (by omega)).1
      rw [Nat.sub_add_cancel hjpos] at hr
      exact hr (by simpa only [spacing,←hj] using hdN)
    unfold spacing firstMinus
    omega
  · have hl : t ≤ j := by
      by_contra! he
      have hr := (ht j (by omega) (by omega)).2
      exact hr (by simpa only [spacing,firstMinus,←hj] using hdN)
    unfold spacing firstMinus
    omega

end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part0 : clearRange 0 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part8500 : clearRange 8500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part17000 : clearRange 17000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part25500 : clearRange 25500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part34000 : clearRange 34000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part42500 : clearRange 42500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part51000 : clearRange 51000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part59500 : clearRange 59500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part68000 : clearRange 68000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part76500 : clearRange 76500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem block_0 : clearRange 0 85000 :=
  (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append part0 part8500) part17000) part25500) part34000) part42500) part51000) part59500) part68000) part76500)
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part85000 : clearRange 85000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part93500 : clearRange 93500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part102000 : clearRange 102000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part110500 : clearRange 110500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part119000 : clearRange 119000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part127500 : clearRange 127500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part136000 : clearRange 136000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part144500 : clearRange 144500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part153000 : clearRange 153000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part161500 : clearRange 161500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem block_1 : clearRange 85000 85000 :=
  (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append part85000 part93500) part102000) part110500) part119000) part127500) part136000) part144500) part153000) part161500)
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part170000 : clearRange 170000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part178500 : clearRange 178500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part187000 : clearRange 187000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part195500 : clearRange 195500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part204000 : clearRange 204000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part212500 : clearRange 212500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part221000 : clearRange 221000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part229500 : clearRange 229500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part238000 : clearRange 238000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part246500 : clearRange 246500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem block_2 : clearRange 170000 85000 :=
  (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append part170000 part178500) part187000) part195500) part204000) part212500) part221000) part229500) part238000) part246500)
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part255000 : clearRange 255000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part263500 : clearRange 263500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part272000 : clearRange 272000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part280500 : clearRange 280500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part289000 : clearRange 289000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part297500 : clearRange 297500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part306000 : clearRange 306000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part314500 : clearRange 314500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part323000 : clearRange 323000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part331500 : clearRange 331500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem block_3 : clearRange 255000 85000 :=
  (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append part255000 part263500) part272000) part280500) part289000) part297500) part306000) part314500) part323000) part331500)
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part340000 : clearRange 340000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part348500 : clearRange 348500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part357000 : clearRange 357000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part365500 : clearRange 365500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part374000 : clearRange 374000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part382500 : clearRange 382500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part391000 : clearRange 391000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part399500 : clearRange 399500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part408000 : clearRange 408000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part416500 : clearRange 416500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem block_4 : clearRange 340000 85000 :=
  (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append part340000 part348500) part357000) part365500) part374000) part382500) part391000) part399500) part408000) part416500)
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part425000 : clearRange 425000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part433500 : clearRange 433500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part442000 : clearRange 442000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part450500 : clearRange 450500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part459000 : clearRange 459000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part467500 : clearRange 467500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part476000 : clearRange 476000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part484500 : clearRange 484500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part493000 : clearRange 493000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part501500 : clearRange 501500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem block_5 : clearRange 425000 85000 :=
  (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append part425000 part433500) part442000) part450500) part459000) part467500) part476000) part484500) part493000) part501500)
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part510000 : clearRange 510000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part518500 : clearRange 518500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part527000 : clearRange 527000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part535500 : clearRange 535500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part544000 : clearRange 544000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part552500 : clearRange 552500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part561000 : clearRange 561000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part569500 : clearRange 569500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part578000 : clearRange 578000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part586500 : clearRange 586500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem block_6 : clearRange 510000 85000 :=
  (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append part510000 part518500) part527000) part535500) part544000) part552500) part561000) part569500) part578000) part586500)
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part595000 : clearRange 595000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part603500 : clearRange 603500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part612000 : clearRange 612000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part620500 : clearRange 620500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part629000 : clearRange 629000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part637500 : clearRange 637500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part646000 : clearRange 646000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part654500 : clearRange 654500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part663000 : clearRange 663000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part671500 : clearRange 671500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem block_7 : clearRange 595000 85000 :=
  (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append part595000 part603500) part612000) part620500) part629000) part637500) part646000) part654500) part663000) part671500)
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part680000 : clearRange 680000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part688500 : clearRange 688500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part697000 : clearRange 697000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part705500 : clearRange 705500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part714000 : clearRange 714000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part722500 : clearRange 722500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part731000 : clearRange 731000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part739500 : clearRange 739500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part748000 : clearRange 748000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part756500 : clearRange 756500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem block_8 : clearRange 680000 85000 :=
  (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append part680000 part688500) part697000) part705500) part714000) part722500) part731000) part739500) part748000) part756500)
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part765000 : clearRange 765000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part773500 : clearRange 773500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part782000 : clearRange 782000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part790500 : clearRange 790500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part799000 : clearRange 799000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part807500 : clearRange 807500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part816000 : clearRange 816000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part824500 : clearRange 824500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part833000 : clearRange 833000 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
private theorem part841500 : clearRange 841500 8500 :=
  clearRange_of_screen (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem block_9 : clearRange 765000 85000 :=
  (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append part765000 part773500) part782000) part790500) part799000) part807500) part816000) part824500) part833000) part841500)
end OMA.DecimalPrefixOrder.Suffix151

namespace OMA.DecimalPrefixOrder.Suffix151
open OMA.S_oeis_a113890

theorem clear_first_850000 : clearRange 0 850000 :=
  (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append (clearRange_append block_0 block_1) block_2) block_3) block_4) block_5) block_6) block_7) block_8) block_9)

theorem candidate_prime_factors_exceed_10_pow_50 {p : ℕ} (hp : p.Prime)
    (hd : p ∣ prefixed 11592 151) : 10^50 < p := by
  have h := lower_bound_after_screen clear_first_850000 hp hd
  exact lt_of_lt_of_le (by decide +kernel) h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem candidate_minFac_exceeds_10_pow_50 : 10^50 < (prefixed 11592 151).minFac := by
  apply candidate_prime_factors_exceed_10_pow_50 (Nat.minFac_prime ?_) (Nat.minFac_dvd _)
  decide +kernel
end OMA.DecimalPrefixOrder.Suffix151

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem OMA.solution : OMA.R_oeis_a113890_R1_H1_R1_H1_R1.H1 := by
  intro p hp hd
  exact ⟨OMA.DecimalPrefixOrder.Suffix151.candidate_prime_factors_exceed_10_pow_50 hp hd,
    OMA.DecimalPrefixOrder.Suffix151.candidate_factor_classes hp hd⟩
