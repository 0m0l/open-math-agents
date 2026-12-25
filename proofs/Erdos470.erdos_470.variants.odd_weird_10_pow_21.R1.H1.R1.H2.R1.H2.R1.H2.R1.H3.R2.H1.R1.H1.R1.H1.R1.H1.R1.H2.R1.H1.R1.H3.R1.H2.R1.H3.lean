import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-!
The exponent of 3 is 10 and the exponent of 7 is at least two. Split the large
searches by the next prime or its exponent. Each remaining subtree is checked
by the kernel using Maurizio Parton's reduction (with Codex, building on
the coordinate lemmas of #15985). The final prime occurs at least twice.
-/

open OddWeirdTenSevenPrimeSplitArithmetic

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  -- The reduction's state type is private. Its two constructors select a
  -- search starting at p, or a power of p with exponent at least e.
  let scan (n s p r : ℕ) := @automatic_sound 1500 (by left; exact n; exact s; exact p; exact r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (by right; exact n; exact s; exact p; exact e; exact r)
  have h1 := power 31827411 60583932 23 1 2 (by decide +kernel)
  have h2 := power 31827411 60583932 29 1 2 (by decide +kernel)
  have h3 := power 31827411 60583932 31 1 2 (by decide +kernel)
  have h4 := power 31827411 60583932 37 1 2 (by decide +kernel)
  have h5 := scan 31827411 60583932 39 3 (by decide +kernel)
  have h6 := split_prime (n := 31827411) (s := 60583932) (p := 37) (r := 2) (by decide) h5 (fun _ => h4)
  have h7 := split_prime (n := 31827411) (s := 60583932) (p := 35) (r := 2) (by decide) h6 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h8 := split_prime (n := 31827411) (s := 60583932) (p := 33) (r := 2) (by decide) h7 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h9 := split_prime (n := 31827411) (s := 60583932) (p := 31) (r := 2) (by decide) h8 (fun _ => h3)
  have h10 := split_prime (n := 31827411) (s := 60583932) (p := 29) (r := 2) (by decide) h9 (fun _ => h2)
  have h11 := split_prime (n := 31827411) (s := 60583932) (p := 27) (r := 2) (by decide) h10 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h12 := split_prime (n := 31827411) (s := 60583932) (p := 25) (r := 2) (by decide) h11 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h13 := split_prime (n := 31827411) (s := 60583932) (p := 23) (r := 2) (by decide) h12 (fun _ => h1)
  have h14 := split_prime (n := 31827411) (s := 60583932) (p := 21) (r := 2) (by decide) h13 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h15 := split_jump (n := 31827411) (s := 60583932) (p := 13) (B := 19) (r := 2) (by decide) (by decide) h14
  have h16 := power 350101521 671471913 29 1 2 (by decide +kernel)
  have h17 := power 350101521 671471913 31 1 2 (by decide +kernel)
  have h18 := scan 350101521 671471913 33 3 (by decide +kernel)
  have h19 := split_prime (n := 350101521) (s := 671471913) (p := 31) (r := 2) (by decide) h18 (fun _ => h17)
  have h20 := split_prime (n := 350101521) (s := 671471913) (p := 29) (r := 2) (by decide) h19 (fun _ => h16)
  have h21 := split_prime (n := 350101521) (s := 671471913) (p := 27) (r := 2) (by decide) h20 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h22 := split_prime (n := 350101521) (s := 671471913) (p := 25) (r := 2) (by decide) h21 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h23 := split_jump (n := 350101521) (s := 671471913) (p := 13) (B := 23) (r := 2) (by decide) (by decide) h22
  have h24 := scan 3851116731 7391239704 13 3 (by decide +kernel)
  have h25 := power 2893401 5048661 11 4 3 (by decide +kernel)
  have h26 := split_power (n := 2893401) (s := 5048661) (p := 11) (e := 3) (r := 3) h24 h25
  have h27 := split_power (n := 2893401) (s := 5048661) (p := 11) (e := 2) (r := 3) h23 h26
  have h28 := split_power (n := 2893401) (s := 5048661) (p := 11) (e := 1) (r := 3) h15 h27
  have h29 := scan 37614213 70681254 15 3 (by decide +kernel)
  have h30 := scan 488984769 923904963 15 3 (by decide +kernel)
  have h31 := power 2893401 5048661 13 3 3 (by decide +kernel)
  have h32 := split_power (n := 2893401) (s := 5048661) (p := 13) (e := 2) (r := 3) h30 h31
  have h33 := split_power (n := 2893401) (s := 5048661) (p := 13) (e := 1) (r := 3) h29 h32
  have h34 := power 2893401 5048661 17 1 3 (by decide +kernel)
  have h35 := scan 2893401 5048661 19 4 (by decide +kernel)
  have h36 := split_prime (n := 2893401) (s := 5048661) (p := 17) (r := 3) (by decide) h35 (fun _ => h34)
  have h37 := split_prime (n := 2893401) (s := 5048661) (p := 15) (r := 3) (by decide) h36 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h38 := split_prime (n := 2893401) (s := 5048661) (p := 13) (r := 3) (by decide) h37 (fun _ => h33)
  have h39 := split_prime (n := 2893401) (s := 5048661) (p := 11) (r := 3) (by decide) h38 (fun _ => h28)
  have h40 := split_prime (n := 2893401) (s := 5048661) (p := 9) (r := 3) (by decide) h39 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h41 := power 222791877 425150400 23 1 2 (by decide +kernel)
  have h42 := power 222791877 425150400 29 1 2 (by decide +kernel)
  have h43 := power 222791877 425150400 31 1 2 (by decide +kernel)
  have h44 := power 222791877 425150400 37 1 2 (by decide +kernel)
  have h45 := power 222791877 425150400 41 1 2 (by decide +kernel)
  have h46 := scan 222791877 425150400 43 3 (by decide +kernel)
  have h47 := split_prime (n := 222791877) (s := 425150400) (p := 41) (r := 2) (by decide) h46 (fun _ => h45)
  have h48 := split_prime (n := 222791877) (s := 425150400) (p := 39) (r := 2) (by decide) h47 (fun hp => False.elim ((by decide : ¬ Nat.Prime 39) hp))
  have h49 := split_prime (n := 222791877) (s := 425150400) (p := 37) (r := 2) (by decide) h48 (fun _ => h44)
  have h50 := split_prime (n := 222791877) (s := 425150400) (p := 35) (r := 2) (by decide) h49 (fun hp => False.elim ((by decide : ¬ Nat.Prime 35) hp))
  have h51 := split_prime (n := 222791877) (s := 425150400) (p := 33) (r := 2) (by decide) h50 (fun hp => False.elim ((by decide : ¬ Nat.Prime 33) hp))
  have h52 := split_prime (n := 222791877) (s := 425150400) (p := 31) (r := 2) (by decide) h51 (fun _ => h43)
  have h53 := split_prime (n := 222791877) (s := 425150400) (p := 29) (r := 2) (by decide) h52 (fun _ => h42)
  have h54 := split_prime (n := 222791877) (s := 425150400) (p := 27) (r := 2) (by decide) h53 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h55 := split_prime (n := 222791877) (s := 425150400) (p := 25) (r := 2) (by decide) h54 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h56 := split_prime (n := 222791877) (s := 425150400) (p := 23) (r := 2) (by decide) h55 (fun _ => h41)
  have h57 := split_prime (n := 222791877) (s := 425150400) (p := 21) (r := 2) (by decide) h56 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h58 := split_jump (n := 222791877) (s := 425150400) (p := 13) (B := 19) (r := 2) (by decide) (by decide) h57
  have h59 := scan 2450710647 4712083600 13 3 (by decide +kernel)
  have h60 := power 20253807 35429200 11 3 3 (by decide +kernel)
  have h61 := split_power (n := 20253807) (s := 35429200) (p := 11) (e := 2) (r := 3) h59 h60
  have h62 := split_power (n := 20253807) (s := 35429200) (p := 11) (e := 1) (r := 3) h58 h61
  have h63 := power 263299491 496008800 17 1 2 (by decide +kernel)
  have h64 := power 263299491 496008800 19 1 2 (by decide +kernel)
  have h65 := scan 263299491 496008800 21 3 (by decide +kernel)
  have h66 := split_prime (n := 263299491) (s := 496008800) (p := 19) (r := 2) (by decide) h65 (fun _ => h64)
  have h67 := split_prime (n := 263299491) (s := 496008800) (p := 17) (r := 2) (by decide) h66 (fun _ => h63)
  have h68 := split_jump (n := 263299491) (s := 496008800) (p := 15) (B := 15) (r := 2) (by decide) (by decide) h67
  have h69 := scan 3422893383 6483543600 15 3 (by decide +kernel)
  have h70 := power 20253807 35429200 13 3 3 (by decide +kernel)
  have h71 := split_power (n := 20253807) (s := 35429200) (p := 13) (e := 2) (r := 3) h69 h70
  have h72 := split_power (n := 20253807) (s := 35429200) (p := 13) (e := 1) (r := 3) h68 h71
  have h73 := scan 344314719 637725600 19 3 (by decide +kernel)
  have h74 := power 20253807 35429200 17 2 3 (by decide +kernel)
  have h75 := split_power (n := 20253807) (s := 35429200) (p := 17) (e := 1) (r := 3) h73 h74
  have h76 := scan 20253807 35429200 19 4 (by decide +kernel)
  have h77 := split_prime (n := 20253807) (s := 35429200) (p := 17) (r := 3) (by decide) h76 (fun _ => h75)
  have h78 := split_prime (n := 20253807) (s := 35429200) (p := 15) (r := 3) (by decide) h77 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h79 := split_prime (n := 20253807) (s := 35429200) (p := 13) (r := 3) (by decide) h78 (fun _ => h72)
  have h80 := split_prime (n := 20253807) (s := 35429200) (p := 11) (r := 3) (by decide) h79 (fun _ => h62)
  have h81 := split_prime (n := 20253807) (s := 35429200) (p := 9) (r := 3) (by decide) h80 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h82 := power 1559543139 2977115676 23 1 2 (by decide +kernel)
  have h83 := power 1559543139 2977115676 29 1 2 (by decide +kernel)
  have h84 := power 1559543139 2977115676 31 1 2 (by decide +kernel)
  have h85 := scan 1559543139 2977115676 33 3 (by decide +kernel)
  have h86 := split_prime (n := 1559543139) (s := 2977115676) (p := 31) (r := 2) (by decide) h85 (fun _ => h84)
  have h87 := split_prime (n := 1559543139) (s := 2977115676) (p := 29) (r := 2) (by decide) h86 (fun _ => h83)
  have h88 := split_prime (n := 1559543139) (s := 2977115676) (p := 27) (r := 2) (by decide) h87 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h89 := split_prime (n := 1559543139) (s := 2977115676) (p := 25) (r := 2) (by decide) h88 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h90 := split_prime (n := 1559543139) (s := 2977115676) (p := 23) (r := 2) (by decide) h89 (fun _ => h82)
  have h91 := split_prime (n := 1559543139) (s := 2977115676) (p := 21) (r := 2) (by decide) h90 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h92 := split_jump (n := 1559543139) (s := 2977115676) (p := 13) (B := 19) (r := 2) (by decide) (by decide) h91
  have h93 := power 141776649 248092973 11 2 3 (by decide +kernel)
  have h94 := split_power (n := 141776649) (s := 248092973) (p := 11) (e := 1) (r := 3) h92 h93
  have h95 := scan 1843096437 3473301622 15 3 (by decide +kernel)
  have h96 := power 141776649 248092973 13 2 3 (by decide +kernel)
  have h97 := split_power (n := 141776649) (s := 248092973) (p := 13) (e := 1) (r := 3) h95 h96
  have h98 := power 141776649 248092973 17 1 3 (by decide +kernel)
  have h99 := scan 141776649 248092973 19 4 (by decide +kernel)
  have h100 := split_prime (n := 141776649) (s := 248092973) (p := 17) (r := 3) (by decide) h99 (fun _ => h98)
  have h101 := split_prime (n := 141776649) (s := 248092973) (p := 15) (r := 3) (by decide) h100 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h102 := split_prime (n := 141776649) (s := 248092973) (p := 13) (r := 3) (by decide) h101 (fun _ => h97)
  have h103 := split_prime (n := 141776649) (s := 248092973) (p := 11) (r := 3) (by decide) h102 (fun _ => h94)
  have h104 := split_prime (n := 141776649) (s := 248092973) (p := 9) (r := 3) (by decide) h103 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h105 := scan 992436543 1736739384 9 4 (by decide +kernel)
  have h106 := power 59049 88573 7 6 4 (by decide +kernel)
  have h107 := split_power (n := 59049) (s := 88573) (p := 7) (e := 5) (r := 4) h105 h106
  have h108 := split_power (n := 59049) (s := 88573) (p := 7) (e := 4) (r := 4) h104 h107
  have h109 := split_power (n := 59049) (s := 88573) (p := 7) (e := 3) (r := 4) h81 h108
  have h110 := split_power (n := 59049) (s := 88573) (p := 7) (e := 2) (r := 4) h40 h109
  exact h110
