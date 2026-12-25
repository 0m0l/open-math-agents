import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-
The exponent of 3 is 9 and the exponent of 7 is at least two. Split the large
searches by the next prime or its exponent. Each remaining subtree is checked
by the kernel using Maurizio Parton's reduction (with Codex, building on
the coordinate lemmas of #15985). The final prime occurs at least twice.
-/

open OddWeirdNineSevenPrimeSplitArithmetic

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  -- The reduction's state type is private. Its two constructors select a
  -- search starting at p, or a power of p with exponent at least e.
  let scan (n s p r : ℕ) := @automatic_sound 1500 (by left; exact n; exact s; exact p; exact r)
  let power (n s p e r : ℕ) := @automatic_sound 1500 (by right; exact n; exact s; exact p; exact e; exact r)
  have h1 := power 10609137 20194416 23 1 2 (by decide +kernel)
  have h2 := power 10609137 20194416 29 1 2 (by decide +kernel)
  have h3 := scan 10609137 20194416 31 3 (by decide +kernel)
  have h4 := split_prime (n := 10609137) (s := 20194416) (p := 29) (r := 2) (by decide) h3 (fun _ => h2)
  have h5 := split_prime (n := 10609137) (s := 20194416) (p := 27) (r := 2) (by decide) h4 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h6 := split_prime (n := 10609137) (s := 20194416) (p := 25) (r := 2) (by decide) h5 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h7 := split_prime (n := 10609137) (s := 20194416) (p := 23) (r := 2) (by decide) h6 (fun _ => h1)
  have h8 := split_prime (n := 10609137) (s := 20194416) (p := 21) (r := 2) (by decide) h7 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h9 := split_jump (n := 10609137) (s := 20194416) (p := 13) (B := 19) (r := 2) (by decide) (by decide) h8
  have h10 := power 964467 1682868 11 2 3 (by decide +kernel)
  have h11 := split_power (n := 964467) (s := 1682868) (p := 11) (e := 1) (r := 3) h9 h10
  have h12 := power 12538071 23560152 17 1 2 (by decide +kernel)
  have h13 := power 12538071 23560152 19 1 2 (by decide +kernel)
  have h14 := power 12538071 23560152 23 1 2 (by decide +kernel)
  have h15 := scan 12538071 23560152 25 3 (by decide +kernel)
  have h16 := split_prime (n := 12538071) (s := 23560152) (p := 23) (r := 2) (by decide) h15 (fun _ => h14)
  have h17 := split_prime (n := 12538071) (s := 23560152) (p := 21) (r := 2) (by decide) h16 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h18 := split_prime (n := 12538071) (s := 23560152) (p := 19) (r := 2) (by decide) h17 (fun _ => h13)
  have h19 := split_prime (n := 12538071) (s := 23560152) (p := 17) (r := 2) (by decide) h18 (fun _ => h12)
  have h20 := split_jump (n := 12538071) (s := 23560152) (p := 15) (B := 15) (r := 2) (by decide) (by decide) h19
  have h21 := power 162994923 307964844 19 1 2 (by decide +kernel)
  have h22 := power 162994923 307964844 23 1 2 (by decide +kernel)
  have h23 := power 162994923 307964844 29 1 2 (by decide +kernel)
  have h24 := scan 162994923 307964844 31 3 (by decide +kernel)
  have h25 := split_prime (n := 162994923) (s := 307964844) (p := 29) (r := 2) (by decide) h24 (fun _ => h23)
  have h26 := split_prime (n := 162994923) (s := 307964844) (p := 27) (r := 2) (by decide) h25 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h27 := split_prime (n := 162994923) (s := 307964844) (p := 25) (r := 2) (by decide) h26 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h28 := split_prime (n := 162994923) (s := 307964844) (p := 23) (r := 2) (by decide) h27 (fun _ => h22)
  have h29 := split_prime (n := 162994923) (s := 307964844) (p := 21) (r := 2) (by decide) h28 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h30 := split_prime (n := 162994923) (s := 307964844) (p := 19) (r := 2) (by decide) h29 (fun _ => h21)
  have h31 := split_jump (n := 162994923) (s := 307964844) (p := 15) (B := 17) (r := 2) (by decide) (by decide) h30
  have h32 := scan 2118933999 4005225840 15 3 (by decide +kernel)
  have h33 := power 964467 1682868 13 4 3 (by decide +kernel)
  have h34 := split_power (n := 964467) (s := 1682868) (p := 13) (e := 3) (r := 3) h32 h33
  have h35 := split_power (n := 964467) (s := 1682868) (p := 13) (e := 2) (r := 3) h31 h34
  have h36 := split_power (n := 964467) (s := 1682868) (p := 13) (e := 1) (r := 3) h20 h35
  have h37 := scan 16395939 30291624 19 3 (by decide +kernel)
  have h38 := scan 278730963 516640476 19 3 (by decide +kernel)
  have h39 := power 964467 1682868 17 3 3 (by decide +kernel)
  have h40 := split_power (n := 964467) (s := 1682868) (p := 17) (e := 2) (r := 3) h38 h39
  have h41 := split_power (n := 964467) (s := 1682868) (p := 17) (e := 1) (r := 3) h37 h40
  have h42 := scan 964467 1682868 19 4 (by decide +kernel)
  have h43 := split_prime (n := 964467) (s := 1682868) (p := 17) (r := 3) (by decide) h42 (fun _ => h41)
  have h44 := split_prime (n := 964467) (s := 1682868) (p := 15) (r := 3) (by decide) h43 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h45 := split_prime (n := 964467) (s := 1682868) (p := 13) (r := 3) (by decide) h44 (fun _ => h36)
  have h46 := split_prime (n := 964467) (s := 1682868) (p := 11) (r := 3) (by decide) h45 (fun _ => h11)
  have h47 := split_prime (n := 964467) (s := 1682868) (p := 9) (r := 3) (by decide) h46 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h48 := power 74263959 141715200 23 1 2 (by decide +kernel)
  have h49 := power 74263959 141715200 29 1 2 (by decide +kernel)
  have h50 := power 74263959 141715200 31 1 2 (by decide +kernel)
  have h51 := scan 74263959 141715200 33 3 (by decide +kernel)
  have h52 := split_prime (n := 74263959) (s := 141715200) (p := 31) (r := 2) (by decide) h51 (fun _ => h50)
  have h53 := split_prime (n := 74263959) (s := 141715200) (p := 29) (r := 2) (by decide) h52 (fun _ => h49)
  have h54 := split_prime (n := 74263959) (s := 141715200) (p := 27) (r := 2) (by decide) h53 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h55 := split_prime (n := 74263959) (s := 141715200) (p := 25) (r := 2) (by decide) h54 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h56 := split_prime (n := 74263959) (s := 141715200) (p := 23) (r := 2) (by decide) h55 (fun _ => h48)
  have h57 := split_prime (n := 74263959) (s := 141715200) (p := 21) (r := 2) (by decide) h56 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h58 := split_jump (n := 74263959) (s := 141715200) (p := 13) (B := 19) (r := 2) (by decide) (by decide) h57
  have h59 := power 6751269 11809600 11 2 3 (by decide +kernel)
  have h60 := split_power (n := 6751269) (s := 11809600) (p := 11) (e := 1) (r := 3) h58 h59
  have h61 := power 87766497 165334400 17 1 2 (by decide +kernel)
  have h62 := power 1667563443 3306688000 127 1 1 (by decide +kernel)
  have h63 := scan 1667563443 3306688000 129 2 (by decide +kernel)
  have h64 := split_prime (n := 1667563443) (s := 3306688000) (p := 127) (r := 1) (by decide) h63 (fun _ => h62)
  have h65 := split_prime (n := 1667563443) (s := 3306688000) (p := 125) (r := 1) (by decide) h64 (fun hp => False.elim ((by decide : ¬ Nat.Prime 125) hp))
  have h66 := split_prime (n := 1667563443) (s := 3306688000) (p := 123) (r := 1) (by decide) h65 (fun hp => False.elim ((by decide : ¬ Nat.Prime 123) hp))
  have h67 := split_prime (n := 1667563443) (s := 3306688000) (p := 121) (r := 1) (by decide) h66 (fun hp => False.elim ((by decide : ¬ Nat.Prime 121) hp))
  have h68 := split_prime (n := 1667563443) (s := 3306688000) (p := 119) (r := 1) (by decide) h67 (fun hp => False.elim ((by decide : ¬ Nat.Prime 119) hp))
  have h69 := split_prime (n := 1667563443) (s := 3306688000) (p := 117) (r := 1) (by decide) h68 (fun hp => False.elim ((by decide : ¬ Nat.Prime 117) hp))
  have h70 := split_jump (n := 1667563443) (s := 3306688000) (p := 21) (B := 115) (r := 1) (by decide) (by decide) h69
  have h71 := power 87766497 165334400 19 2 2 (by decide +kernel)
  have h72 := split_power (n := 87766497) (s := 165334400) (p := 19) (e := 1) (r := 2) h70 h71
  have h73 := power 87766497 165334400 23 1 2 (by decide +kernel)
  have h74 := power 87766497 165334400 29 1 2 (by decide +kernel)
  have h75 := scan 87766497 165334400 31 3 (by decide +kernel)
  have h76 := split_prime (n := 87766497) (s := 165334400) (p := 29) (r := 2) (by decide) h75 (fun _ => h74)
  have h77 := split_prime (n := 87766497) (s := 165334400) (p := 27) (r := 2) (by decide) h76 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h78 := split_prime (n := 87766497) (s := 165334400) (p := 25) (r := 2) (by decide) h77 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h79 := split_prime (n := 87766497) (s := 165334400) (p := 23) (r := 2) (by decide) h78 (fun _ => h73)
  have h80 := split_prime (n := 87766497) (s := 165334400) (p := 21) (r := 2) (by decide) h79 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h81 := split_prime (n := 87766497) (s := 165334400) (p := 19) (r := 2) (by decide) h80 (fun _ => h72)
  have h82 := split_prime (n := 87766497) (s := 165334400) (p := 17) (r := 2) (by decide) h81 (fun _ => h61)
  have h83 := split_jump (n := 87766497) (s := 165334400) (p := 15) (B := 15) (r := 2) (by decide) (by decide) h82
  have h84 := power 1140964461 2161156800 19 1 2 (by decide +kernel)
  have h85 := power 1140964461 2161156800 23 1 2 (by decide +kernel)
  have h86 := power 1140964461 2161156800 29 1 2 (by decide +kernel)
  have h87 := scan 1140964461 2161156800 31 3 (by decide +kernel)
  have h88 := split_prime (n := 1140964461) (s := 2161156800) (p := 29) (r := 2) (by decide) h87 (fun _ => h86)
  have h89 := split_prime (n := 1140964461) (s := 2161156800) (p := 27) (r := 2) (by decide) h88 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h90 := split_prime (n := 1140964461) (s := 2161156800) (p := 25) (r := 2) (by decide) h89 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h91 := split_prime (n := 1140964461) (s := 2161156800) (p := 23) (r := 2) (by decide) h90 (fun _ => h85)
  have h92 := split_prime (n := 1140964461) (s := 2161156800) (p := 21) (r := 2) (by decide) h91 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h93 := split_prime (n := 1140964461) (s := 2161156800) (p := 19) (r := 2) (by decide) h92 (fun _ => h84)
  have h94 := split_jump (n := 1140964461) (s := 2161156800) (p := 15) (B := 17) (r := 2) (by decide) (by decide) h93
  have h95 := power 6751269 11809600 13 3 3 (by decide +kernel)
  have h96 := split_power (n := 6751269) (s := 11809600) (p := 13) (e := 2) (r := 3) h94 h95
  have h97 := split_power (n := 6751269) (s := 11809600) (p := 13) (e := 1) (r := 3) h83 h96
  have h98 := power 114771573 212572800 19 1 2 (by decide +kernel)
  have h99 := scan 114771573 212572800 21 3 (by decide +kernel)
  have h100 := split_prime (n := 114771573) (s := 212572800) (p := 19) (r := 2) (by decide) h99 (fun _ => h98)
  have h101 := power 1951116741 3625547200 19 1 2 (by decide +kernel)
  have h102 := scan 1951116741 3625547200 21 3 (by decide +kernel)
  have h103 := split_prime (n := 1951116741) (s := 3625547200) (p := 19) (r := 2) (by decide) h102 (fun _ => h101)
  have h104 := power 6751269 11809600 17 3 3 (by decide +kernel)
  have h105 := split_power (n := 6751269) (s := 11809600) (p := 17) (e := 2) (r := 3) h103 h104
  have h106 := split_power (n := 6751269) (s := 11809600) (p := 17) (e := 1) (r := 3) h100 h105
  have h107 := scan 128274111 236192000 21 3 (by decide +kernel)
  have h108 := power 6751269 11809600 19 2 3 (by decide +kernel)
  have h109 := split_power (n := 6751269) (s := 11809600) (p := 19) (e := 1) (r := 3) h107 h108
  have h110 := scan 6751269 11809600 21 4 (by decide +kernel)
  have h111 := split_prime (n := 6751269) (s := 11809600) (p := 19) (r := 3) (by decide) h110 (fun _ => h109)
  have h112 := split_prime (n := 6751269) (s := 11809600) (p := 17) (r := 3) (by decide) h111 (fun _ => h106)
  have h113 := split_prime (n := 6751269) (s := 11809600) (p := 15) (r := 3) (by decide) h112 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h114 := split_prime (n := 6751269) (s := 11809600) (p := 13) (r := 3) (by decide) h113 (fun _ => h97)
  have h115 := split_prime (n := 6751269) (s := 11809600) (p := 11) (r := 3) (by decide) h114 (fun _ => h60)
  have h116 := split_prime (n := 6751269) (s := 11809600) (p := 9) (r := 3) (by decide) h115 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h117 := power 519847713 992360688 23 1 2 (by decide +kernel)
  have h118 := power 519847713 992360688 29 1 2 (by decide +kernel)
  have h119 := power 519847713 992360688 31 1 2 (by decide +kernel)
  have h120 := scan 519847713 992360688 33 3 (by decide +kernel)
  have h121 := split_prime (n := 519847713) (s := 992360688) (p := 31) (r := 2) (by decide) h120 (fun _ => h119)
  have h122 := split_prime (n := 519847713) (s := 992360688) (p := 29) (r := 2) (by decide) h121 (fun _ => h118)
  have h123 := split_prime (n := 519847713) (s := 992360688) (p := 27) (r := 2) (by decide) h122 (fun hp => False.elim ((by decide : ¬ Nat.Prime 27) hp))
  have h124 := split_prime (n := 519847713) (s := 992360688) (p := 25) (r := 2) (by decide) h123 (fun hp => False.elim ((by decide : ¬ Nat.Prime 25) hp))
  have h125 := split_prime (n := 519847713) (s := 992360688) (p := 23) (r := 2) (by decide) h124 (fun _ => h117)
  have h126 := split_prime (n := 519847713) (s := 992360688) (p := 21) (r := 2) (by decide) h125 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h127 := split_jump (n := 519847713) (s := 992360688) (p := 13) (B := 19) (r := 2) (by decide) (by decide) h126
  have h128 := power 47258883 82696724 11 2 3 (by decide +kernel)
  have h129 := split_power (n := 47258883) (s := 82696724) (p := 11) (e := 1) (r := 3) h127 h128
  have h130 := power 614365479 1157754136 17 1 2 (by decide +kernel)
  have h131 := power 614365479 1157754136 19 1 2 (by decide +kernel)
  have h132 := power 614365479 1157754136 23 1 2 (by decide +kernel)
  have h133 := scan 614365479 1157754136 25 3 (by decide +kernel)
  have h134 := split_prime (n := 614365479) (s := 1157754136) (p := 23) (r := 2) (by decide) h133 (fun _ => h132)
  have h135 := split_prime (n := 614365479) (s := 1157754136) (p := 21) (r := 2) (by decide) h134 (fun hp => False.elim ((by decide : ¬ Nat.Prime 21) hp))
  have h136 := split_prime (n := 614365479) (s := 1157754136) (p := 19) (r := 2) (by decide) h135 (fun _ => h131)
  have h137 := split_prime (n := 614365479) (s := 1157754136) (p := 17) (r := 2) (by decide) h136 (fun _ => h130)
  have h138 := split_jump (n := 614365479) (s := 1157754136) (p := 15) (B := 15) (r := 2) (by decide) (by decide) h137
  have h139 := scan 7986751227 15133500492 15 3 (by decide +kernel)
  have h140 := power 47258883 82696724 13 3 3 (by decide +kernel)
  have h141 := split_power (n := 47258883) (s := 82696724) (p := 13) (e := 2) (r := 3) h139 h140
  have h142 := split_power (n := 47258883) (s := 82696724) (p := 13) (e := 1) (r := 3) h138 h141
  have h143 := scan 803401011 1488541032 19 3 (by decide +kernel)
  have h144 := power 47258883 82696724 17 2 3 (by decide +kernel)
  have h145 := split_power (n := 47258883) (s := 82696724) (p := 17) (e := 1) (r := 3) h143 h144
  have h146 := power 47258883 82696724 19 1 3 (by decide +kernel)
  have h147 := scan 47258883 82696724 21 4 (by decide +kernel)
  have h148 := split_prime (n := 47258883) (s := 82696724) (p := 19) (r := 3) (by decide) h147 (fun _ => h146)
  have h149 := split_prime (n := 47258883) (s := 82696724) (p := 17) (r := 3) (by decide) h148 (fun _ => h145)
  have h150 := split_prime (n := 47258883) (s := 82696724) (p := 15) (r := 3) (by decide) h149 (fun hp => False.elim ((by decide : ¬ Nat.Prime 15) hp))
  have h151 := split_prime (n := 47258883) (s := 82696724) (p := 13) (r := 3) (by decide) h150 (fun _ => h142)
  have h152 := split_prime (n := 47258883) (s := 82696724) (p := 11) (r := 3) (by decide) h151 (fun _ => h129)
  have h153 := split_prime (n := 47258883) (s := 82696724) (p := 9) (r := 3) (by decide) h152 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h154 := power 330812181 578906592 11 1 3 (by decide +kernel)
  have h155 := power 330812181 578906592 13 1 3 (by decide +kernel)
  have h156 := scan 330812181 578906592 15 4 (by decide +kernel)
  have h157 := split_prime (n := 330812181) (s := 578906592) (p := 13) (r := 3) (by decide) h156 (fun _ => h155)
  have h158 := split_prime (n := 330812181) (s := 578906592) (p := 11) (r := 3) (by decide) h157 (fun _ => h154)
  have h159 := split_prime (n := 330812181) (s := 578906592) (p := 9) (r := 3) (by decide) h158 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h160 := power 2315685267 4052375668 11 1 3 (by decide +kernel)
  have h161 := scan 2315685267 4052375668 13 4 (by decide +kernel)
  have h162 := split_prime (n := 2315685267) (s := 4052375668) (p := 11) (r := 3) (by decide) h161 (fun _ => h160)
  have h163 := split_prime (n := 2315685267) (s := 4052375668) (p := 9) (r := 3) (by decide) h162 (fun hp => False.elim ((by decide : ¬ Nat.Prime 9) hp))
  have h164 := power 19683 29524 7 7 4 (by decide +kernel)
  have h165 := split_power (n := 19683) (s := 29524) (p := 7) (e := 6) (r := 4) h163 h164
  have h166 := split_power (n := 19683) (s := 29524) (p := 7) (e := 5) (r := 4) h159 h165
  have h167 := split_power (n := 19683) (s := 29524) (p := 7) (e := 4) (r := 4) h153 h166
  have h168 := split_power (n := 19683) (s := 29524) (p := 7) (e := 3) (r := 4) h116 h167
  have h169 := split_power (n := 19683) (s := 29524) (p := 7) (e := 2) (r := 4) h47 h168
  exact h169
