import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-!
The exponent of 3 is 10 and the exponent of 7 is one. Split the large
searches by the next prime or its exponent. Each remaining subtree is checked
by the kernel using Maurizio Parton's reduction (with Codex, building on
the coordinate lemmas of #15985). The final prime occurs at least twice.
-/

open OddWeirdTenSevenPrimeSplitArithmetic

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  -- The reduction's state type is private. Its two constructors select a
  -- search starting at p, or a power of p with exponent at least e.
  let scan (n s p r : ℕ) := @automatic_sound 1500 (by left; exact n; exact s; exact p; exact r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (by right; exact n; exact s; exact p; exact e; exact r)
  have h1 := power 77295141 153054144 101 1 1 (by decide +kernel)
  have h2 := power 77295141 153054144 103 1 1 (by decide +kernel)
  have h3 := scan 77295141 153054144 105 2 (by decide +kernel)
  have h4 := split_prime (n := 77295141) (s := 153054144) (p := 103) (r := 1) (by decide) h3 (fun _ => h2)
  have h5 := split_prime (n := 77295141) (s := 153054144) (p := 101) (r := 1) (by decide) h4 (fun _ => h1)
  have h6 := split_jump (n := 77295141) (s := 153054144) (p := 19) (B := 99) (r := 1) (by decide) (by decide) h5
  have h7 := power 1314017397 2610423456 149 1 1 (by decide +kernel)
  have h8 := power 1314017397 2610423456 151 1 1 (by decide +kernel)
  have h9 := power 1314017397 2610423456 157 1 1 (by decide +kernel)
  have h10 := power 1314017397 2610423456 163 1 1 (by decide +kernel)
  have h11 := power 1314017397 2610423456 167 1 1 (by decide +kernel)
  have h12 := power 1314017397 2610423456 173 1 1 (by decide +kernel)
  have h13 := power 1314017397 2610423456 179 1 1 (by decide +kernel)
  have h14 := power 1314017397 2610423456 181 1 1 (by decide +kernel)
  have h15 := power 1314017397 2610423456 191 1 1 (by decide +kernel)
  have h16 := scan 1314017397 2610423456 193 2 (by decide +kernel)
  have h17 := split_prime (n := 1314017397) (s := 2610423456) (p := 191) (r := 1) (by decide) h16 (fun _ => h15)
  have h18 := split_prime (n := 1314017397) (s := 2610423456) (p := 189) (r := 1) (by decide) h17 (fun hp => False.elim ((by decide : ¬ Nat.Prime 189) hp))
  have h19 := split_prime (n := 1314017397) (s := 2610423456) (p := 187) (r := 1) (by decide) h18 (fun hp => False.elim ((by decide : ¬ Nat.Prime 187) hp))
  have h20 := split_prime (n := 1314017397) (s := 2610423456) (p := 185) (r := 1) (by decide) h19 (fun hp => False.elim ((by decide : ¬ Nat.Prime 185) hp))
  have h21 := split_prime (n := 1314017397) (s := 2610423456) (p := 183) (r := 1) (by decide) h20 (fun hp => False.elim ((by decide : ¬ Nat.Prime 183) hp))
  have h22 := split_prime (n := 1314017397) (s := 2610423456) (p := 181) (r := 1) (by decide) h21 (fun _ => h14)
  have h23 := split_prime (n := 1314017397) (s := 2610423456) (p := 179) (r := 1) (by decide) h22 (fun _ => h13)
  have h24 := split_prime (n := 1314017397) (s := 2610423456) (p := 177) (r := 1) (by decide) h23 (fun hp => False.elim ((by decide : ¬ Nat.Prime 177) hp))
  have h25 := split_prime (n := 1314017397) (s := 2610423456) (p := 175) (r := 1) (by decide) h24 (fun hp => False.elim ((by decide : ¬ Nat.Prime 175) hp))
  have h26 := split_prime (n := 1314017397) (s := 2610423456) (p := 173) (r := 1) (by decide) h25 (fun _ => h12)
  have h27 := split_prime (n := 1314017397) (s := 2610423456) (p := 171) (r := 1) (by decide) h26 (fun hp => False.elim ((by decide : ¬ Nat.Prime 171) hp))
  have h28 := split_prime (n := 1314017397) (s := 2610423456) (p := 169) (r := 1) (by decide) h27 (fun hp => False.elim ((by decide : ¬ Nat.Prime 169) hp))
  have h29 := split_prime (n := 1314017397) (s := 2610423456) (p := 167) (r := 1) (by decide) h28 (fun _ => h11)
  have h30 := split_prime (n := 1314017397) (s := 2610423456) (p := 165) (r := 1) (by decide) h29 (fun hp => False.elim ((by decide : ¬ Nat.Prime 165) hp))
  have h31 := split_prime (n := 1314017397) (s := 2610423456) (p := 163) (r := 1) (by decide) h30 (fun _ => h10)
  have h32 := split_prime (n := 1314017397) (s := 2610423456) (p := 161) (r := 1) (by decide) h31 (fun hp => False.elim ((by decide : ¬ Nat.Prime 161) hp))
  have h33 := split_prime (n := 1314017397) (s := 2610423456) (p := 159) (r := 1) (by decide) h32 (fun hp => False.elim ((by decide : ¬ Nat.Prime 159) hp))
  have h34 := split_prime (n := 1314017397) (s := 2610423456) (p := 157) (r := 1) (by decide) h33 (fun _ => h9)
  have h35 := split_prime (n := 1314017397) (s := 2610423456) (p := 155) (r := 1) (by decide) h34 (fun hp => False.elim ((by decide : ¬ Nat.Prime 155) hp))
  have h36 := split_prime (n := 1314017397) (s := 2610423456) (p := 153) (r := 1) (by decide) h35 (fun hp => False.elim ((by decide : ¬ Nat.Prime 153) hp))
  have h37 := split_prime (n := 1314017397) (s := 2610423456) (p := 151) (r := 1) (by decide) h36 (fun _ => h8)
  have h38 := split_prime (n := 1314017397) (s := 2610423456) (p := 149) (r := 1) (by decide) h37 (fun _ => h7)
  have h39 := split_jump (n := 1314017397) (s := 2610423456) (p := 19) (B := 147) (r := 1) (by decide) (by decide) h38
  have h40 := power 4546773 8503008 17 3 2 (by decide +kernel)
  have h41 := split_power (n := 4546773) (s := 8503008) (p := 17) (e := 2) (r := 2) h39 h40
  have h42 := split_power (n := 4546773) (s := 8503008) (p := 17) (e := 1) (r := 2) h6 h41
  have h43 := scan 86388687 170060160 21 2 (by decide +kernel)
  have h44 := power 4546773 8503008 19 2 2 (by decide +kernel)
  have h45 := split_power (n := 4546773) (s := 8503008) (p := 19) (e := 1) (r := 2) h43 h44
  have h46 := power 4546773 8503008 23 1 2 (by decide +kernel)
  have h47 := power 4546773 8503008 29 1 2 (by decide +kernel)
  have h48 := scan 4546773 8503008 31 3 (by decide +kernel)
  have h49 := split_prime (n := 4546773) (s := 8503008) (p := 29) (r := 2) (by decide) h48 (fun _ => h47)
  have h50 := split_prime (n := 4546773) (s := 8503008) (p := 27) (r := 2) (by decide) h49 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h51 := split_prime (n := 4546773) (s := 8503008) (p := 25) (r := 2) (by decide) h50 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h52 := split_prime (n := 4546773) (s := 8503008) (p := 23) (r := 2) (by decide) h51 (fun _ => h46)
  have h53 := split_prime (n := 4546773) (s := 8503008) (p := 21) (r := 2) (by decide) h52 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h54 := split_prime (n := 4546773) (s := 8503008) (p := 19) (r := 2) (by decide) h53 (fun _ => h45)
  have h55 := split_prime (n := 4546773) (s := 8503008) (p := 17) (r := 2) (by decide) h54 (fun _ => h42)
  have h56 := split_prime (n := 4546773) (s := 8503008) (p := 15) (r := 2) (by decide) h55 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h57 := split_jump (n := 4546773) (s := 8503008) (p := 13) (B := 13) (r := 2) (by decide) (by decide) h56
  have h58 := power 50014503 94241672 17 1 2 (by decide +kernel)
  have h59 := power 50014503 94241672 19 1 2 (by decide +kernel)
  have h60 := power 50014503 94241672 23 1 2 (by decide +kernel)
  have h61 := power 50014503 94241672 29 1 2 (by decide +kernel)
  have h62 := power 50014503 94241672 31 1 2 (by decide +kernel)
  have h63 := scan 50014503 94241672 33 3 (by decide +kernel)
  have h64 := split_prime (n := 50014503) (s := 94241672) (p := 31) (r := 2) (by decide) h63 (fun _ => h62)
  have h65 := split_prime (n := 50014503) (s := 94241672) (p := 29) (r := 2) (by decide) h64 (fun _ => h61)
  have h66 := split_prime (n := 50014503) (s := 94241672) (p := 27) (r := 2) (by decide) h65 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h67 := split_prime (n := 50014503) (s := 94241672) (p := 25) (r := 2) (by decide) h66 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h68 := split_prime (n := 50014503) (s := 94241672) (p := 23) (r := 2) (by decide) h67 (fun _ => h60)
  have h69 := split_prime (n := 50014503) (s := 94241672) (p := 21) (r := 2) (by decide) h68 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h70 := split_prime (n := 50014503) (s := 94241672) (p := 19) (r := 2) (by decide) h69 (fun _ => h59)
  have h71 := split_prime (n := 50014503) (s := 94241672) (p := 17) (r := 2) (by decide) h70 (fun _ => h58)
  have h72 := split_jump (n := 50014503) (s := 94241672) (p := 13) (B := 15) (r := 2) (by decide) (by decide) h71
  have h73 := power 550159533 1037366976 17 1 2 (by decide +kernel)
  have h74 := power 550159533 1037366976 19 1 2 (by decide +kernel)
  have h75 := scan 550159533 1037366976 21 3 (by decide +kernel)
  have h76 := split_prime (n := 550159533) (s := 1037366976) (p := 19) (r := 2) (by decide) h75 (fun _ => h74)
  have h77 := split_prime (n := 550159533) (s := 1037366976) (p := 17) (r := 2) (by decide) h76 (fun _ => h73)
  have h78 := split_jump (n := 550159533) (s := 1037366976) (p := 13) (B := 15) (r := 2) (by decide) (by decide) h77
  have h79 := power 413343 708584 11 4 3 (by decide +kernel)
  have h80 := split_power (n := 413343) (s := 708584) (p := 11) (e := 3) (r := 3) h78 h79
  have h81 := split_power (n := 413343) (s := 708584) (p := 11) (e := 2) (r := 3) h72 h80
  have h82 := split_power (n := 413343) (s := 708584) (p := 11) (e := 1) (r := 3) h57 h81
  have h83 := power 5373459 9920176 17 1 2 (by decide +kernel)
  have h84 := power 5373459 9920176 19 1 2 (by decide +kernel)
  have h85 := scan 5373459 9920176 21 3 (by decide +kernel)
  have h86 := split_prime (n := 5373459) (s := 9920176) (p := 19) (r := 2) (by decide) h85 (fun _ => h84)
  have h87 := split_prime (n := 5373459) (s := 9920176) (p := 17) (r := 2) (by decide) h86 (fun _ => h83)
  have h88 := split_prime (n := 5373459) (s := 9920176) (p := 15) (r := 2) (by decide) h87 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h89 := power 69854967 129670872 17 1 2 (by decide +kernel)
  have h90 := power 69854967 129670872 19 1 2 (by decide +kernel)
  have h91 := scan 69854967 129670872 21 3 (by decide +kernel)
  have h92 := split_prime (n := 69854967) (s := 129670872) (p := 19) (r := 2) (by decide) h91 (fun _ => h90)
  have h93 := split_prime (n := 69854967) (s := 129670872) (p := 17) (r := 2) (by decide) h92 (fun _ => h89)
  have h94 := split_prime (n := 69854967) (s := 129670872) (p := 15) (r := 2) (by decide) h93 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h95 := scan 908114571 1686429920 15 3 (by decide +kernel)
  have h96 := power 413343 708584 13 4 3 (by decide +kernel)
  have h97 := split_power (n := 413343) (s := 708584) (p := 13) (e := 3) (r := 3) h95 h96
  have h98 := split_power (n := 413343) (s := 708584) (p := 13) (e := 2) (r := 3) h94 h97
  have h99 := split_power (n := 413343) (s := 708584) (p := 13) (e := 1) (r := 3) h88 h98
  have h100 := scan 7026831 12754512 19 3 (by decide +kernel)
  have h101 := power 413343 708584 17 2 3 (by decide +kernel)
  have h102 := split_power (n := 413343) (s := 708584) (p := 17) (e := 1) (r := 3) h100 h101
  have h103 := scan 413343 708584 19 4 (by decide +kernel)
  have h104 := split_prime (n := 413343) (s := 708584) (p := 17) (r := 3) (by decide) h103 (fun _ => h102)
  have h105 := split_prime (n := 413343) (s := 708584) (p := 15) (r := 3) (by decide) h104 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h106 := split_prime (n := 413343) (s := 708584) (p := 13) (r := 3) (by decide) h105 (fun _ => h99)
  have h107 := split_prime (n := 413343) (s := 708584) (p := 11) (r := 3) (by decide) h106 (fun _ => h82)
  have h108 := split_prime (n := 413343) (s := 708584) (p := 9) (r := 3) (by decide) h107 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  exact h108
