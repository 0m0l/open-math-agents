import OMAReductions.R_oeis_a381616_R1

namespace OMA.R_oeis_a381616_R1_H1_R1

open OMA.S_oeis_a381616

def H1 : Prop :=
  let data : ℕ := 0x69fa02c79a1efb3173d5456e82c3f363678d89dba8d1d922869b1d7480a5928cbc8237e1a26f008997dd21b5c245aa286ba92359442ac27bd3412a8f0c7424469a62eca5112461fb1883c88e6ec3c0ea05097020857aa203cf15dde0fae703e71c22b642edaf692d583869e39b1e0d98b068b7c3f5b2192aa23d510a2a645f4ee172761dd2e86091e1143a16a160b1090827a02a3ca3c9d4090dd0b66982832a1997e098b606e56827294111450789109a45c39206101001547583437c211920e0c42a45903029c2312a0908e0583d82a1c4140c80d85b038278201000f07e18837028178180901903c03017020080120340400e00801
  let pairs := (List.range 94).map fun k =>
    let word := data / (2 ^ (21 * k))
    (word % 2048, word / 2048 % 1024)
  (∀ i : ℕ, 1 ≤ i → i ≤ 2000 → match pairs.lookup i with
    | some m => A i = m
    | none => (A i).Prime) ∧
  ∀ n : ℕ, 1 ≤ n → n ≤ 43 → n ≠ 23 → n ≠ 27 → n ≠ 28 → n ≠ 29 → n ≠ 30 → n ≠ 35 → n ≠ 36 → n ≠ 37 → n ≠ 39 → n ≠ 40 → n ≠ 42 → n ≠ 43 →
    ∃ j, 1 ≤ j ∧ IsRunStart n j

def H2 : Prop :=
  let data : ℕ := 0x69fa02c79a1efb3173d5456e82c3f363678d89dba8d1d922869b1d7480a5928cbc8237e1a26f008997dd21b5c245aa286ba92359442ac27bd3412a8f0c7424469a62eca5112461fb1883c88e6ec3c0ea05097020857aa203cf15dde0fae703e71c22b642edaf692d583869e39b1e0d98b068b7c3f5b2192aa23d510a2a645f4ee172761dd2e86091e1143a16a160b1090827a02a3ca3c9d4090dd0b66982832a1997e098b606e56827294111450789109a45c39206101001547583437c211920e0c42a45903029c2312a0908e0583d82a1c4140c80d85b038278201000f07e18837028178180901903c03017020080120340400e00801
  let pairs := (List.range 94).map fun k =>
    let word := data / (2 ^ (21 * k))
    (word % 2048, word / 2048 % 1024)
  (∀ i : ℕ, 1 ≤ i → i ≤ 2000 → match pairs.lookup i with
    | some m => A i = m
    | none => (A i).Prime) →
  ∀ n : ℕ, n = 23 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 39 ∨ n = 40 ∨ n = 42 ∨ n = 43 → ∃ j, 1 ≤ j ∧ IsRunStart n j

theorem main : H1 → H2 → OMA.R_oeis_a381616_R1.H1 := by
  intro boundary late n hn hmax
  by_cases h : n = 23 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 39 ∨ n = 40 ∨ n = 42 ∨ n = 43
  · exact late boundary.1 n h
  · exact boundary.2 n hn hmax
      (fun he => h (Or.inl he)) (fun he => h (Or.inr (Or.inl he))) (fun he => h (Or.inr (Or.inr (Or.inl he)))) (fun he => h (Or.inr (Or.inr (Or.inr (Or.inl he))))) (fun he => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he)))))) (fun he => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))))) (fun he => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he)))))))) (fun he => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))))))) (fun he => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he)))))))))) (fun he => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he))))))))))) (fun he => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he)))))))))))) (fun he => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (he)))))))))))))

end OMA.R_oeis_a381616_R1_H1_R1
