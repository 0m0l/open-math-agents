import OMAReductions.R_oeis_a381616_R1_H1_R1

namespace OMA.R_oeis_a381616_R1_H1_R1_H2_R1

open OMA.S_oeis_a381616

def H1 : Prop :=
  let pairs : List (ℕ × ℕ) :=
    let data : ℕ := 0x1c368c9fd806d75f076d3298f49493ce01bb2ec6cc4c2bf08066bdf65ef224dbc61d2de0d7b70266d6d1fb321aac0c8dac14aea8c64a981828cd3fa3040e8485a9d250e5e06897721e5586290e5563c0818ce17a2accd89e5e61905484c5a60cc5c7f71a5f405879a1edd98b9755159d0587736365c6c4e6ea345b245069b1d5a405264a32d9046f61a26d8044c5f74856b8485aa2855d491565109584f75341294786350911934c5d4a5111230fd4620f111cdd43c0e90284b408214f54403cf15cef07d39c0f8e38453642ecd7b493560e0d3c7331e0d8c58342df0fcb64322aa23ca885129917c9dc2e2761dc974302478448742d2160b0848411e80a8794791d40906e85b1a60a06543317e0985b03715a09c528221450784884d1170e440c201001543ac1a0df0843241c0c42a42c8180a708c2541208e0581ec150710501901b05b03813c1004003c0fc310370280bc0c024064078060170200400900d01001c01001
    (List.range 130).map fun k =>
      let word := data / (2 ^ (22 * k))
      (word % 4096, word / 4096 % 1024)
  let profile := fun stop => ∀ i : ℕ, 1 ≤ i → i ≤ stop →
    match pairs.lookup i with
    | some m => A i = m
    | none => (A i).Prime
  profile 2000 → profile 3500 ∧
    ∀ n : ℕ, n = 23 ∨ n = 29 ∨ n = 36 ∨ n = 40 ∨ n = 43 → ∃ j, 1 ≤ j ∧ IsRunStart n j

def H2 : Prop :=
  let pairs : List (ℕ × ℕ) :=
    let data : ℕ := 0x1c368c9fd806d75f076d3298f49493ce01bb2ec6cc4c2bf08066bdf65ef224dbc61d2de0d7b70266d6d1fb321aac0c8dac14aea8c64a981828cd3fa3040e8485a9d250e5e06897721e5586290e5563c0818ce17a2accd89e5e61905484c5a60cc5c7f71a5f405879a1edd98b9755159d0587736365c6c4e6ea345b245069b1d5a405264a32d9046f61a26d8044c5f74856b8485aa2855d491565109584f75341294786350911934c5d4a5111230fd4620f111cdd43c0e90284b408214f54403cf15cef07d39c0f8e38453642ecd7b493560e0d3c7331e0d8c58342df0fcb64322aa23ca885129917c9dc2e2761dc974302478448742d2160b0848411e80a8794791d40906e85b1a60a06543317e0985b03715a09c528221450784884d1170e440c201001543ac1a0df0843241c0c42a42c8180a708c2541208e0581ec150710501901b05b03813c1004003c0fc310370280bc0c024064078060170200400900d01001c01001
    (List.range 130).map fun k =>
      let word := data / (2 ^ (22 * k))
      (word % 4096, word / 4096 % 1024)
  let profile := fun stop => ∀ i : ℕ, 1 ≤ i → i ≤ stop →
    match pairs.lookup i with
    | some m => A i = m
    | none => (A i).Prime
  profile 3500 →
    ∀ n : ℕ, n = 27 ∨ n = 28 ∨ n = 30 ∨ n = 35 ∨ n = 37 ∨ n = 39 ∨ n = 42 → ∃ j, 1 ≤ j ∧ IsRunStart n j

theorem main : H1 → H2 → OMA.R_oeis_a381616_R1_H1_R1.H2 := by
  intro step tail known n hn
  let oldPairs : List (ℕ × ℕ) :=
    let data : ℕ := 0x69fa02c79a1efb3173d5456e82c3f363678d89dba8d1d922869b1d7480a5928cbc8237e1a26f008997dd21b5c245aa286ba92359442ac27bd3412a8f0c7424469a62eca5112461fb1883c88e6ec3c0ea05097020857aa203cf15dde0fae703e71c22b642edaf692d583869e39b1e0d98b068b7c3f5b2192aa23d510a2a645f4ee172761dd2e86091e1143a16a160b1090827a02a3ca3c9d4090dd0b66982832a1997e098b606e56827294111450789109a45c39206101001547583437c211920e0c42a45903029c2312a0908e0583d82a1c4140c80d85b038278201000f07e18837028178180901903c03017020080120340400e00801
    (List.range 94).map fun k =>
      let word := data / (2 ^ (21 * k))
      (word % 2048, word / 2048 % 1024)
  let newPairs : List (ℕ × ℕ) :=
    let data : ℕ := 0x1c368c9fd806d75f076d3298f49493ce01bb2ec6cc4c2bf08066bdf65ef224dbc61d2de0d7b70266d6d1fb321aac0c8dac14aea8c64a981828cd3fa3040e8485a9d250e5e06897721e5586290e5563c0818ce17a2accd89e5e61905484c5a60cc5c7f71a5f405879a1edd98b9755159d0587736365c6c4e6ea345b245069b1d5a405264a32d9046f61a26d8044c5f74856b8485aa2855d491565109584f75341294786350911934c5d4a5111230fd4620f111cdd43c0e90284b408214f54403cf15cef07d39c0f8e38453642ecd7b493560e0d3c7331e0d8c58342df0fcb64322aa23ca885129917c9dc2e2761dc974302478448742d2160b0848411e80a8794791d40906e85b1a60a06543317e0985b03715a09c528221450784884d1170e440c201001543ac1a0df0843241c0c42a42c8180a708c2541208e0581ec150710501901b05b03813c1004003c0fc310370280bc0c024064078060170200400900d01001c01001
    (List.range 130).map fun k =>
      let word := data / (2 ^ (22 * k))
      (word % 4096, word / 4096 % 1024)
  have split : newPairs = oldPairs ++ newPairs.drop 94 := by decide +kernel
  have check : (newPairs.drop 94).all (fun p => decide (2000 < p.1)) = true := by
    decide +kernel
  have lookup (i : ℕ) (upper : i ≤ 2000) : newPairs.lookup i = oldPairs.lookup i := by
    have absent : (newPairs.drop 94).lookup i = none := by
      apply List.lookup_eq_none_iff.mpr
      intro p hp
      have later := of_decide_eq_true (List.all_eq_true.mp check p hp)
      simpa using (show i ≠ p.1 by omega)
    rw [split, List.lookup_append, absent]
    cases oldPairs.lookup i <;> rfl
  have previous : ∀ i : ℕ, 1 ≤ i → i ≤ 2000 → match newPairs.lookup i with
    | some m => A i = m
    | none => (A i).Prime := by
    intro i hi upper
    rw [lookup i upper]
    exact known i hi upper
  obtain ⟨boundary, runs⟩ := step previous
  by_cases mid : n = 23 ∨ n = 29 ∨ n = 36 ∨ n = 40 ∨ n = 43
  · exact runs n mid
  · exact tail boundary n (by omega)

end OMA.R_oeis_a381616_R1_H1_R1_H2_R1
