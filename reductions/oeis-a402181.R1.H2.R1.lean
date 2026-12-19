import OMAReductions.R_oeis_a402181_R1

/-!
Reduction oeis-a402181.R1.H2.R1 of step H2 of oeis-a402181.R1
(OEIS A007377: 2^k has a decimal digit 0 for all k > 86).

Settles the entire finite prefix 86 < k < 12588 directly in the Lean kernel (k = 87 by decide,
and 88 <= k < 12588 via a 5-ary 5-adic tree scan). For k >= 12588, lifts 2^12500 = 1 mod 15625
to determine the lowest 6 decimal digits of 2^k modulo 10^6, eliminates 5129 of 12500 classes
(41.03%) with a zero in their lowest 6 digits, and partitions the 7371 surviving classes across
H1..H4 by k mod 4 via Nat.testBit.
-/

namespace OMA.R_oeis_a402181_R1_H2_R1

def H1 : Prop := ∀ k : ℕ, 12588 ≤ k → k % 4 = 0 →
  (0x12f35a4dbffdae3ff5577c0deabfcfb193befaecf79d53f5fabbff7f55ce760c19f7927ffbe38bef95dfb3eaafc1f465aca6bbf7fd18f7feaaefc3857b17632b7df0cfdef2a3f7f514befe827cd70973af08d5fe563ffaab3e86f51fe7f88bdd3d757eee89ccfc5dffbbaaff3a860efbeb3b7dd5cdffcaefdde557e8fa32d7db5d3fff845bf95773e78abd8bf197aef0e7fdfd735bfa8adf7f456a7f84bdd7976ffe639ffd54df424aafb3bc65edbebbbed654ff7caeef5fc56e9dc3057d751ffafae6fde537eefaabf47d116bedaef77bc63dff8bbbf3e55c45f8cbdf7473fbdeb9f5f9456fbba22f3fc25eebcbb6bfb5cafaa8efa1b955f9fe30f7dd5ddffbaa7db5573b6de8bfcee181befac7ff7d637ff2b3f75d507a3e0cb4f6d67dfe631edfd5ddf9f22d62fc60ed1e39beff5cfc5ea2339fd15f97e02d7565cbfddae7ff5177d05e29f8ff097acfaeeffcd537d5aaaff7f55fe130c1df6c67f73ea93ff95db39e2afd17425af36bbffff18e7ce8eac4d957b15e32e7df1cffffae7f7f5153efe8afc7c0 : ℕ).testBit (k / 4 % 3125) = true → 0 ∈ Nat.digits 10 (2 ^ k)

def H2 : Prop := ∀ k : ℕ, 12588 ≤ k → k % 4 = 1 →
  (0x1af5e8cdfbf56e9f77b7ad69c8bfdf6997f4f47cff8b5dfdfdb77f7245de7b4e1effb2dff95bfdefc9dbb3e23fb5da54bbe4bff7e8dcd5fd6fdfc791ffbed3afbde9deba42fff5f83cbefc8f69f61d72f64bbdfab26fffda5394e41eefb08bf8fb7977c58fdcfedbbf39236f34a70fffd96afca5effee6fdcdf01feaed28fffadffff56f5bffb7afe788ff5f69d7cef4f77da97f5bfd1e5f7c47e2fb0ebd7337eefd53b7ffecebd2122ff3da657d7dbfbfe2d7ff7f65db5c80f79cc307ffecb7fa56ffffd37eeef88ffd76957ff46fe7f295bcffdbf7f3e47e4bb4ebef625fbad43ff5fa872fbb23ab3d875e9d9bff3eaddbfb76f5ed3915fbed32eebe5fdff16bffb5b6eb6c48ebcf69c1fbf6597f2b7ffff1bf757c47feb148bcfeb6fdfc535effcdf9f9f23ff6da70e51d3fde2a5ffcde4717c791fdb6c1ad52cdefad56edbedb78b61c8939b6897f5f6eeff8b5bfddda67f7247de7b421fff92dff85afbffcdfb3b622ff55255fff5bffe6adef77f0eddcf91ffbc93adbd69befb52cdf7fa2c2ef48fed741 : ℕ).testBit (k / 4 % 3125) = true → 0 ∈ Nat.digits 10 (2 ^ k)

def H3 : Prop := ∀ k : ℕ, 12588 ≤ k → k % 4 = 2 →
  (0x1ab5ad8e7b5cc78d27214c63a1af7bd894bdec78dec615ed681c64950d7b5a46ace7631ef531ef63c8933ce8539cb0340b611ef3b98c595e4799c7025eb7b1ab39d8d5b9c87bd0f2348f3a0e47998d53d2c73dc6234ed790a651d017bde80ad6f61c6f730ed6b40f324887bda46356f7b1ea3a90f7b1e4799e743def5918a7b98f79dcc705a7238c13816f5b58959cec73dce43dc9791e479d0763cc46ace3638ef721e76b885330686bded6256f7b1e35a9877b1a07992543d2d4b1227bd8b7b94c7bd8b23ccf2a1ef6ac8d5394c7bce62396d791e678c0b689cc2ace661dca520cf4bc8723ca83a1a26316f5b14d3b98f3b564219c7435ef7b12b7ad0f1bdcc399ad03cc1081ef4b58d5b5ec7b5ea63dec711e67990f5bd646a9ee62ce77314b6b48f13ce05bd6f635653a1ed7390f7a5e4791e741d8b331a372c8e7bdcc79cad0148e3a18e73d895b5cc78dee209ed681624150f395ac62def63def030eb43c8723ce83bdeb2154f731ef2b98e535e0799e702deb3b1ab39d8f7b9887bd2f22c8f300ec7990 : ℕ).testBit (k / 4 % 3125) = true → 0 ∈ Nat.digits 10 (2 ^ k)

def H4 : Prop := ∀ k : ℕ, 12588 ≤ k → k % 4 = 3 →
  (0x1875ad262a52d79de729cc67a5837ad893bd6d585a46bccf784e67bd0e3b5a428ce349caf5b5e573ca733de9518472348f535e533c8c1bde5299c34b0eb7b1a570dad0b5a949da728447720817b98c3bd292916f2b4ed794a653d2c3bde441de961caf734e66bc2733dc871dad6346f5b5e53ad2f23de4399ef4b8e7791a27a9af29de46056e29ccf185c75bd893b86d715ad2bcad384666b92601dac61deb49cab730e77bca33316961ded624ee5b5e51a9af139e1399af4386c4b1a27a9ab2b96d715eb29ccf785c53bc8d33d4d794ef2306f794e678d2a28dc869d436bc8d6b4e769ca333d89305af630ef5a4e15bdaf3bde5319cc4b0ed7b1277ac2f2bdcd798ef01ccb681474b58d1bd6d795eb6bcaf714e67bd2e39de4699ea6b8a7781037bca713c693196f634661b5e56318f3a4a51994e4982f3b10762c272aded79ccd09cce3a1877bd893354d795ee6b8cf284667bd0e3b5ac60deb63cab1b5e15bca723de931cea214c7135e53bc8c13d64391e34b8eb3b1a770daf2b5ad79da72888f124c17bd0 : ℕ).testBit (k / 4 % 3125) = true → 0 ∈ Nat.digits 10 (2 ^ k)

section Helpers

private def M0 : ℕ := 0x12f35a4dbffdae3ff5577c0deabfcfb193befaecf79d53f5fabbff7f55ce760c19f7927ffbe38bef95dfb3eaafc1f465aca6bbf7fd18f7feaaefc3857b17632b7df0cfdef2a3f7f514befe827cd70973af08d5fe563ffaab3e86f51fe7f88bdd3d757eee89ccfc5dffbbaaff3a860efbeb3b7dd5cdffcaefdde557e8fa32d7db5d3fff845bf95773e78abd8bf197aef0e7fdfd735bfa8adf7f456a7f84bdd7976ffe639ffd54df424aafb3bc65edbebbbed654ff7caeef5fc56e9dc3057d751ffafae6fde537eefaabf47d116bedaef77bc63dff8bbbf3e55c45f8cbdf7473fbdeb9f5f9456fbba22f3fc25eebcbb6bfb5cafaa8efa1b955f9fe30f7dd5ddffbaa7db5573b6de8bfcee181befac7ff7d637ff2b3f75d507a3e0cb4f6d67dfe631edfd5ddf9f22d62fc60ed1e39beff5cfc5ea2339fd15f97e02d7565cbfddae7ff5177d05e29f8ff097acfaeeffcd537d5aaaff7f55fe130c1df6c67f73ea93ff95db39e2afd17425af36bbffff18e7ce8eac4d957b15e32e7df1cffffae7f7f5153efe8afc7c0
private def M1 : ℕ := 0x1af5e8cdfbf56e9f77b7ad69c8bfdf6997f4f47cff8b5dfdfdb77f7245de7b4e1effb2dff95bfdefc9dbb3e23fb5da54bbe4bff7e8dcd5fd6fdfc791ffbed3afbde9deba42fff5f83cbefc8f69f61d72f64bbdfab26fffda5394e41eefb08bf8fb7977c58fdcfedbbf39236f34a70fffd96afca5effee6fdcdf01feaed28fffadffff56f5bffb7afe788ff5f69d7cef4f77da97f5bfd1e5f7c47e2fb0ebd7337eefd53b7ffecebd2122ff3da657d7dbfbfe2d7ff7f65db5c80f79cc307ffecb7fa56ffffd37eeef88ffd76957ff46fe7f295bcffdbf7f3e47e4bb4ebef625fbad43ff5fa872fbb23ab3d875e9d9bff3eaddbfb76f5ed3915fbed32eebe5fdff16bffb5b6eb6c48ebcf69c1fbf6597f2b7ffff1bf757c47feb148bcfeb6fdfc535effcdf9f9f23ff6da70e51d3fde2a5ffcde4717c791fdb6c1ad52cdefad56edbedb78b61c8939b6897f5f6eeff8b5bfddda67f7247de7b421fff92dff85afbffcdfb3b622ff55255fff5bffe6adef77f0eddcf91ffbc93adbd69befb52cdf7fa2c2ef48fed741
private def M2 : ℕ := 0x1ab5ad8e7b5cc78d27214c63a1af7bd894bdec78dec615ed681c64950d7b5a46ace7631ef531ef63c8933ce8539cb0340b611ef3b98c595e4799c7025eb7b1ab39d8d5b9c87bd0f2348f3a0e47998d53d2c73dc6234ed790a651d017bde80ad6f61c6f730ed6b40f324887bda46356f7b1ea3a90f7b1e4799e743def5918a7b98f79dcc705a7238c13816f5b58959cec73dce43dc9791e479d0763cc46ace3638ef721e76b885330686bded6256f7b1e35a9877b1a07992543d2d4b1227bd8b7b94c7bd8b23ccf2a1ef6ac8d5394c7bce62396d791e678c0b689cc2ace661dca520cf4bc8723ca83a1a26316f5b14d3b98f3b564219c7435ef7b12b7ad0f1bdcc399ad03cc1081ef4b58d5b5ec7b5ea63dec711e67990f5bd646a9ee62ce77314b6b48f13ce05bd6f635653a1ed7390f7a5e4791e741d8b331a372c8e7bdcc79cad0148e3a18e73d895b5cc78dee209ed681624150f395ac62def63def030eb43c8723ce83bdeb2154f731ef2b98e535e0799e702deb3b1ab39d8f7b9887bd2f22c8f300ec7990
private def M3 : ℕ := 0x1875ad262a52d79de729cc67a5837ad893bd6d585a46bccf784e67bd0e3b5a428ce349caf5b5e573ca733de9518472348f535e533c8c1bde5299c34b0eb7b1a570dad0b5a949da728447720817b98c3bd292916f2b4ed794a653d2c3bde441de961caf734e66bc2733dc871dad6346f5b5e53ad2f23de4399ef4b8e7791a27a9af29de46056e29ccf185c75bd893b86d715ad2bcad384666b92601dac61deb49cab730e77bca33316961ded624ee5b5e51a9af139e1399af4386c4b1a27a9ab2b96d715eb29ccf785c53bc8d33d4d794ef2306f794e678d2a28dc869d436bc8d6b4e769ca333d89305af630ef5a4e15bdaf3bde5319cc4b0ed7b1277ac2f2bdcd798ef01ccb681474b58d1bd6d795eb6bcaf714e67bd2e39de4699ea6b8a7781037bca713c693196f634661b5e56318f3a4a51994e4982f3b10762c272aded79ccd09cce3a1877bd893354d795ee6b8cf284667bd0e3b5ac60deb63cab1b5e15bca723de931cea214c7135e53bc8c13d64391e34b8eb3b1a770daf2b5ad79da72888f124c17bd0

private def u12500 : ℕ := 109376

private lemma nz (j : ℕ) : ∀ x : ℕ, 0 ∉ Nat.digits 10 x → 10 ^ j ≤ x → x / 10 ^ j % 10 ≠ 0 := by
  induction j with
  | zero =>
    intro x h hx
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    rw [Nat.digits_def' (by decide) hx0, List.mem_cons, not_or] at h
    rw [pow_zero, Nat.div_one]
    exact fun h0 => h.1 h0.symm
  | succ j ih =>
    intro x h hx
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    rw [Nat.digits_def' (by decide) hx0, List.mem_cons, not_or] at h
    have hx3 : 10 ^ j ≤ x / 10 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      simpa [pow_succ] using hx
    have := ih (x / 10) h.2 hx3
    rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at this

private lemma digMod (x p K : ℕ) (hp : p < K) : x % 10 ^ K / 10 ^ p % 10 = x / 10 ^ p % 10 := by
  obtain ⟨d, rfl⟩ : ∃ d, K = p + (d + 1) := ⟨K - p - 1, by omega⟩
  rw [pow_add, Nat.mod_mul_right_div_self, pow_succ,
    Nat.mod_mod_of_dvd _ (dvd_mul_left 10 (10 ^ d))]

private lemma per5 (l : ℕ) : 2 ^ (4 * 5 ^ l) ≡ 1 [MOD 5 ^ (l + 1)] := by
  induction l with
  | zero => decide
  | succ l ih =>
    have h1 : 1 ≤ 2 ^ (4 * 5 ^ l) := Nat.one_le_two_pow
    obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' h1).mp ih.symm
    have ha : 2 ^ (4 * 5 ^ l) = 1 + 5 ^ (l + 1) * c := by omega
    have e : 2 ^ (4 * 5 ^ (l + 1)) =
        1 + 5 ^ (l + 1 + 1) * (c + 10 * 5 ^ l * c ^ 2 + 50 * (5 ^ l) ^ 2 * c ^ 3
          + 125 * (5 ^ l) ^ 3 * c ^ 4 + 125 * (5 ^ l) ^ 4 * c ^ 5) := by
      rw [show 4 * 5 ^ (l + 1) = 4 * 5 ^ l * 5 by ring, pow_mul, ha]
      ring
    rw [e]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (5 ^ (l + 1 + 1)) _)).add_left 1

private lemma per (l idx t : ℕ) (hl : l + 1 ≤ idx) :
    2 ^ (idx + 4 * 5 ^ l * t) ≡ 2 ^ idx [MOD 10 ^ (l + 1)] := by
  have h5 : 2 ^ (idx + 4 * 5 ^ l * t) ≡ 2 ^ idx [MOD 5 ^ (l + 1)] := by
    have := ((per5 l).pow t).mul_left (2 ^ idx)
    simpa [pow_add, pow_mul] using this
  have h2 : 2 ^ (idx + 4 * 5 ^ l * t) ≡ 2 ^ idx [MOD 2 ^ (l + 1)] :=
    (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega))).trans
      (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hl)).symm
  have hc : Nat.Coprime (2 ^ (l + 1)) (5 ^ (l + 1)) := Nat.Coprime.pow _ _ (by decide)
  have h10 := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h2, h5⟩
  have e : (10 : ℕ) ^ (l + 1) = 2 ^ (l + 1) * 5 ^ (l + 1) := by
    rw [← mul_pow]
    norm_num
  rw [e]
  exact h10

set_option maxRecDepth 10000 in
private lemma checkedPrefix (k : ℕ) (h88 : 88 ≤ k) (hk : k < 88 + 4 * 5 ^ 5)
    (h : 0 ∉ Nat.digits 10 (2 ^ k)) : False := by
  let M : ℕ := 10 ^ 130
  let rz : ℕ → ℕ → Bool := Nat.rec (fun _ => false)
    (fun _ next x => decide (x ≠ 0 ∧ x % 10 = 0) || next (x / 10))
  have rzs (s x : ℕ) (hr : rz s x = true) :
      ∃ j, j < s ∧ x / 10 ^ j ≠ 0 ∧ x / 10 ^ j % 10 = 0 := by
    induction s generalizing x with
    | zero =>
      change false = true at hr
      cases hr
    | succ s ih =>
      change (decide (x ≠ 0 ∧ x % 10 = 0) || rz s (x / 10)) = true at hr
      rcases Bool.or_eq_true_iff.mp hr with h1 | h2
      · have := of_decide_eq_true h1
        exact ⟨0, by omega, by simpa using this.1, by simpa using this.2⟩
      · obtain ⟨j, hj, a, b⟩ := ih _ h2
        refine ⟨j + 1, by omega, ?_, ?_⟩
        · rwa [pow_succ', ← Nat.div_div_eq_div_mul]
        · rwa [pow_succ', ← Nat.div_div_eq_div_mul]
  let scan : ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec
    (fun q v _ => rz 120 (v / q))
    (fun _ next q v u =>
      if (v / q) % 10 = 0 then decide (v / q ≠ 0)
      else [0, 1, 2, 3, 4].all (fun i => next (q * 10) ((v * u ^ i) % M) (u ^ 5 % M)))
  have sound (dep lev idx v u t : ℕ) (bound : lev + dep ≤ 10) (hi : 31 ≤ idx)
      (hv : v = 2 ^ idx % M) (hu : u = 2 ^ (4 * 5 ^ lev) % M)
      (ht : t < 5 ^ dep) (good : 0 ∉ Nat.digits 10 (2 ^ (idx + 4 * 5 ^ lev * t)))
      (ok : scan dep (10 ^ lev) v u = true) : False := by
    induction dep generalizing lev idx v u t with
    | zero =>
      have t0 : t = 0 := by simpa using ht
      subst t0
      simp only [Nat.mul_zero, Nat.add_zero] at good
      change rz 120 (v / 10 ^ lev) = true at ok
      obtain ⟨j, hj, hne, hz⟩ := rzs 120 _ ok
      rw [Nat.div_div_eq_div_mul, ← pow_add] at hne hz
      have hle : 10 ^ (lev + j) ≤ 2 ^ idx := by
        have h3 : 10 ^ (lev + j) ≤ v := by
          by_contra hlt
          exact hne (Nat.div_eq_of_lt (by omega))
        exact h3.trans (hv ▸ Nat.mod_le _ _)
      have hd := digMod (2 ^ idx) (lev + j) 130 (by omega)
      rw [← hv, hz] at hd
      exact nz _ _ good hle hd.symm
    | succ dep ih =>
      have hpow := per lev idx t (by omega)
      change (if (v / 10 ^ lev) % 10 = 0 then decide (v / 10 ^ lev ≠ 0)
        else [0, 1, 2, 3, 4].all (fun i =>
          scan dep (10 ^ lev * 10) ((v * u ^ i) % M) (u ^ 5 % M))) = true at ok
      by_cases hd : (v / 10 ^ lev) % 10 = 0
      · rw [if_pos hd] at ok
        have hne : v / 10 ^ lev ≠ 0 := of_decide_eq_true ok
        have hdig : 2 ^ (idx + 4 * 5 ^ lev * t) / 10 ^ lev % 10 = 0 := by
          have e1 : 2 ^ (idx + 4 * 5 ^ lev * t) / 10 ^ lev % 10
              = 2 ^ (idx + 4 * 5 ^ lev * t) % 10 ^ (lev + 1) / 10 ^ lev := by
            rw [pow_succ, Nat.mod_mul_right_div_self]
          have e2 : 2 ^ idx / 10 ^ lev % 10 = 2 ^ idx % 10 ^ (lev + 1) / 10 ^ lev := by
            rw [pow_succ, Nat.mod_mul_right_div_self]
          have e3 := digMod (2 ^ idx) lev 130 (by omega)
          rw [← hv, hd] at e3
          rw [e1, hpow, ← e2, ← e3]
        have hle : 10 ^ lev ≤ 2 ^ (idx + 4 * 5 ^ lev * t) := by
          have h3 : 10 ^ lev ≤ v := by
            by_contra hlt
            exact hne (Nat.div_eq_of_lt (by omega))
          calc 10 ^ lev ≤ v := h3
            _ ≤ 2 ^ idx := hv ▸ Nat.mod_le _ _
            _ ≤ 2 ^ (idx + 4 * 5 ^ lev * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact nz _ _ good hle hdig
      · rw [if_neg hd] at ok
        simp only [List.all_eq_true] at ok
        have imem : t % 5 ∈ ([0, 1, 2, 3, 4] : List ℕ) := by
          have : t % 5 < 5 := Nat.mod_lt _ (by norm_num)
          simp
          omega
        have next := ok (t % 5) imem
        have idxEq : idx + 4 * 5 ^ lev * t
            = (idx + 4 * 5 ^ lev * (t % 5)) + 4 * 5 ^ (lev + 1) * (t / 5) := by
          rw [pow_succ]
          linear_combination (4 * 5 ^ lev) * (Nat.mod_add_div t 5).symm
        have vi : (v * u ^ (t % 5)) % M = 2 ^ (idx + 4 * 5 ^ lev * (t % 5)) % M := by
          rw [hv, hu, pow_add, pow_mul 2 (4 * 5 ^ lev) (t % 5)]
          exact (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)
        have ui : u ^ 5 % M = 2 ^ (4 * 5 ^ (lev + 1)) % M := by
          rw [hu, show 4 * 5 ^ (lev + 1) = 4 * 5 ^ lev * 5 by ring, pow_mul 2 (4 * 5 ^ lev) 5]
          exact (Nat.mod_modEq _ _).pow 5
        have ht1 : t / 5 < 5 ^ dep := by
          rw [pow_succ] at ht
          omega
        rw [idxEq] at good
        exact ih (lev + 1) _ _ _ (t / 5) (by omega) (by omega) vi ui ht1 good
          (by rw [pow_succ 10 lev]; exact next)
  have all : scan 5 1 (2 ^ 88 % M) 16 = true ∧ scan 5 1 (2 ^ 89 % M) 16 = true ∧
      scan 5 1 (2 ^ 90 % M) 16 = true ∧ scan 5 1 (2 ^ 91 % M) 16 = true := by
    dsimp only [scan, rz, M]
    decide +kernel
  have ht : (k - 88) / 4 < 5 ^ 5 := by omega
  have hr : (k - 88) % 4 = 0 ∨ (k - 88) % 4 = 1 ∨ (k - 88) % 4 = 2 ∨ (k - 88) % 4 = 3 := by
    omega
  rcases hr with h0 | h1 | h2 | h3
  · have e : k = 88 + 4 * 5 ^ 0 * ((k - 88) / 4) := by omega
    rw [e] at h
    exact sound 5 0 88 _ 16 _ (by decide) (by decide) rfl (by decide) ht h all.1
  · have e : k = 89 + 4 * 5 ^ 0 * ((k - 88) / 4) := by omega
    rw [e] at h
    exact sound 5 0 89 _ 16 _ (by decide) (by decide) rfl (by decide) ht h all.2.1
  · have e : k = 90 + 4 * 5 ^ 0 * ((k - 88) / 4) := by omega
    rw [e] at h
    exact sound 5 0 90 _ 16 _ (by decide) (by decide) rfl (by decide) ht h all.2.2.1
  · have e : k = 91 + 4 * 5 ^ 0 * ((k - 88) / 4) := by omega
    rw [e] at h
    exact sound 5 0 91 _ 16 _ (by decide) (by decide) rfl (by decide) ht h all.2.2.2

private def hasZero6 (v : ℕ) : Bool :=
  (List.range 6).any (fun i => v / 10 ^ i % 10 == 0)

private def checkQuarter (M : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, q, v =>
    (M.testBit q || hasZero6 v) && checkQuarter M n (q + 1) ((v * 16) % 1000000)

private lemma pow_period_12500 : 2 ^ 12500 ≡ 1 [MOD 15625] := by
  have p6 : 2 ^ (4 * 5 ^ 5) ≡ 1 [MOD 5 ^ (5 + 1)] := per5 5
  simpa [show 4 * 5 ^ 5 = 12500 by norm_num, show 5 ^ (5 + 1) = 15625 by norm_num] using p6

private lemma u12500_eq : 2 ^ 12500 % 1000000 = u12500 := by
  have h500 : 2 ^ 500 % 1000000 = 589376 := by decide +kernel
  have e : 2 ^ 12500 = ((2 ^ 500) ^ 5) ^ 5 := by
    rw [← pow_mul, ← pow_mul]
  rw [e]
  have h1 : (589376 ^ 5) % 1000000 = 509376 := by decide
  have h2 : (509376 ^ 5) % 1000000 = u12500 := by
    unfold u12500; decide
  have step1 : (2 ^ 500) ^ 5 % 1000000 = 509376 := by
    rw [Nat.pow_mod, h500, h1]
  rw [Nat.pow_mod, step1, h2]

private lemma pow_mod_red6 (k : ℕ) (hk : 12500 ≤ k) :
    2 ^ k % 1000000 = 2 ^ (k % 12500 + 12500) % 1000000 := by
  let t := (k - 12500) / 12500
  have hk_eq : k = (k % 12500 + 12500) + 12500 * t := by omega
  have h5 : 2 ^ k ≡ 2 ^ (k % 12500 + 12500) [MOD 15625] := by
    conv_lhs => rw [hk_eq, pow_add, pow_mul]
    have hpow := (pow_period_12500.pow t).mul_left (2 ^ (k % 12500 + 12500))
    simpa using hpow
  have h2 : 2 ^ k ≡ 2 ^ (k % 12500 + 12500) [MOD 64] :=
    (Nat.modEq_zero_iff_dvd.mpr (by
      rw [show (64 : ℕ) = 2 ^ 6 by norm_num]
      exact pow_dvd_pow 2 (by omega))).trans
      (Nat.modEq_zero_iff_dvd.mpr (by
        rw [show (64 : ℕ) = 2 ^ 6 by norm_num]
        exact pow_dvd_pow 2 (by omega))).symm
  have hcop : Nat.Coprime 64 15625 := by decide
  have h10 := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h2, h5⟩
  simpa [Nat.ModEq, show 64 * 15625 = 1000000 by norm_num] using h10

private lemma digit_mod6 (x i : ℕ) (hi : i < 6) :
    x / 10 ^ i % 10 = x % 1000000 / 10 ^ i % 10 := by
  have hd : 10 ^ i * 10 ∣ 1000000 := by
    rw [← pow_succ, show (1000000 : ℕ) = 10 ^ 6 by norm_num]
    exact Nat.pow_dvd_pow 10 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 1000000),
    Nat.mod_mod_of_dvd x hd]

private lemma checkQuarter_sound (M r : ℕ) : ∀ n q v : ℕ,
    v = 2 ^ (r + 4 * q + 12500) % 1000000 →
    checkQuarter M n q v = true →
    ∀ q' : ℕ, q ≤ q' → q' < q + n →
      M.testBit q' = true ∨ hasZero6 (2 ^ (r + 4 * q' + 12500) % 1000000) = true
  | 0, _, _, _, _, _, hq1, hq2 => by omega
  | n + 1, q, v, hv, hchk, q', hq1, hq2 => by
    change ((M.testBit q || hasZero6 v) &&
      checkQuarter M n (q + 1) ((v * 16) % 1000000)) = true at hchk
    rcases Bool.and_eq_true_iff.mp hchk with ⟨hhead, htail⟩
    rcases eq_or_lt_of_le hq1 with rfl | hgt
    · rw [← hv]
      exact Bool.or_eq_true_iff.mp hhead
    · have hv' : (v * 16) % 1000000 = 2 ^ (r + 4 * (q + 1) + 12500) % 1000000 := by
        rw [hv, show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.mod_mul_mod, ← pow_add,
          show r + 4 * q + 12500 + 4 = r + 4 * (q + 1) + 12500 by ring]
      exact checkQuarter_sound M r n (q + 1) ((v * 16) % 1000000) hv' htail q' (by omega) (by omega)

private lemma zero_digit (i : ℕ) : ∀ x : ℕ, 10 ^ (i + 1) ≤ x → x / 10 ^ i % 10 = 0 →
    0 ∈ Nat.digits 10 x := by
  induction i with
  | zero =>
    intro x hx h
    have hx0 : 0 < x := by simp at hx; omega
    rw [Nat.digits_def' (by norm_num) hx0]
    simp only [pow_zero, Nat.div_one] at h
    rw [h]; exact List.mem_cons_self
  | succ i ih =>
    intro x hx h
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    rw [Nat.digits_def' (by norm_num) hx0]
    apply List.mem_cons_of_mem
    apply ih (x / 10)
    · rw [Nat.le_div_iff_mul_le (by norm_num)]
      calc 10 ^ (i + 1) * 10 = 10 ^ (i + 1 + 1) := by ring
        _ ≤ x := hx
    · rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact h

private lemma zero_of_hasZero6 {k r q : ℕ} (hk : 12588 ≤ k)
    (hkmod : k % 12500 = r + 4 * q)
    (hz : hasZero6 (2 ^ (r + 4 * q + 12500) % 1000000) = true) :
    0 ∈ Nat.digits 10 (2 ^ k) := by
  unfold hasZero6 at hz
  rw [List.any_eq_true] at hz
  obtain ⟨i, hi_mem, hi_eq⟩ := hz
  rw [List.mem_range] at hi_mem
  have hdig0 : 2 ^ (r + 4 * q + 12500) % 1000000 / 10 ^ i % 10 = 0 := by simpa using hi_eq
  have hdig : 2 ^ k / 10 ^ i % 10 = 0 := by
    rw [digit_mod6 (2 ^ k) i hi_mem, pow_mod_red6 k (by omega), hkmod]
    exact hdig0
  have hle : 10 ^ (i + 1) ≤ 2 ^ k := by
    calc 10 ^ (i + 1) ≤ 10 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 2 ^ 20 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact zero_digit i (2 ^ k) hle hdig

private lemma quarters_ok :
    checkQuarter M0 3125 0 (u12500 % 1000000) = true ∧
    checkQuarter M1 3125 0 ((u12500 * 2) % 1000000) = true ∧
    checkQuarter M2 3125 0 ((u12500 * 4) % 1000000) = true ∧
    checkQuarter M3 3125 0 ((u12500 * 8) % 1000000) = true := by
  decide +kernel

private lemma solve_quarter {k M r v0 : ℕ} (hk : 12588 ≤ k) (hr : k % 4 = r)
    (hv0 : v0 = 2 ^ (r + 4 * 0 + 12500) % 1000000)
    (hchk : checkQuarter M 3125 0 v0 = true)
    (hh : ∀ k' : ℕ, 12588 ≤ k' → k' % 4 = r →
      M.testBit (k' / 4 % 3125) = true → 0 ∈ Nat.digits 10 (2 ^ k')) :
    0 ∈ Nat.digits 10 (2 ^ k) := by
  have hq : k / 4 % 3125 < 3125 := Nat.mod_lt _ (by norm_num)
  have hsplit : k % 12500 = r + 4 * (k / 4 % 3125) := by
    have h1 : k % 12500 % 4 = k % 4 := Nat.mod_mod_of_dvd k (by norm_num)
    have h2 : k % 12500 / 4 = k / 4 % 3125 := by
      rw [show (12500 : ℕ) = 4 * 3125 by norm_num]
      exact Nat.mod_mul_right_div_self k 4 3125
    rw [← hr, ← h1, ← h2, add_comm]
    exact (Nat.div_add_mod (k % 12500) 4).symm
  rcases checkQuarter_sound M r 3125 0 v0 hv0 hchk (k / 4 % 3125) (Nat.zero_le _) hq with
    hbit | hz
  · exact hh k hk hr hbit
  · exact zero_of_hasZero6 hk hsplit hz

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a402181_R1.H2 := by
  intro h1 h2 h3 h4 k hk86
  by_cases h87 : k = 87
  · subst h87; decide
  by_cases hpre : k < 12588
  · by_contra hz
    exact checkedPrefix k (by omega) hpre hz
  have hk : 12588 ≤ k := by omega
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with r0 | r1 | r2 | r3
  · exact solve_quarter hk r0 (by rw [← u12500_eq]; simp) quarters_ok.1 h1
  · exact solve_quarter hk r1 (by
      rw [← u12500_eq, Nat.mod_mul_mod, ← pow_succ,
        show 12500 + 1 = 1 + 4 * 0 + 12500 by ring]) quarters_ok.2.1 h2
  · exact solve_quarter hk r2 (by
      rw [← u12500_eq, show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.mod_mul_mod, ← pow_add,
        show 12500 + 2 = 2 + 4 * 0 + 12500 by ring]; simp) quarters_ok.2.2.1 h3
  · exact solve_quarter hk r3 (by
      rw [← u12500_eq, show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.mod_mul_mod, ← pow_add,
        show 12500 + 3 = 3 + 4 * 0 + 12500 by ring]) quarters_ok.2.2.2 h4

end OMA.R_oeis_a402181_R1_H2_R1
