import OMAReductions.R_oeis_a125731_R1
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# A125731: reverse affine words on the three surviving classes

Eight exact words narrow the first surviving class from mod 3^25 to mod 3^27
and the other two from mod 3^22 to mod 3^25. Each word proves strict descent
on two of three lifts. The proofs use the exact upstream step relation;
the remaining three classes do not follow just from these words.
Credit: @kimihiro64
-/

namespace OMA.R_oeis_a125731_R1_H1_R1

open OMA.S_oeis_a125731 Relation

private def Good (n : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n

private theorem halve_pow (e n : ℕ) : ReflTransGen Step (2 ^ e * n) n := by
  induction e with
  | zero => simpa only [pow_zero, one_mul] using (ReflTransGen.refl : ReflTransGen Step n n)
  | succ e ih =>
    rw [pow_succ', mul_assoc]
    exact ih.head (Or.inr ⟨even_two_mul _, by omega⟩)

private theorem affine_step (s b u v e t : ℕ)
    (hs : 3 * u = 2 ^ e * s) (hb : 3 * v + 1 = 2 ^ e * b) :
    ReflTransGen Step (u*t+v) (s*t+b) := by
  have he : 3 * (u*t+v) + 1 = 2 ^ e * (s*t+b) := by
    linear_combination t * hs + hb
  exact (halve_pow e _).head (Or.inl he.symm)

private theorem row0 (t : ℕ) (ht : t % 3 ≠ 0) :
    Good (847288609443*t+1) := by
  have p1 := affine_step 847288609443 1 4627325525704704 5461 14 t (by decide) (by decide)
  have p2 := affine_step 4627325525704704 5461 1542441841901568 1820 0 t (by decide) (by decide)
  have q2 := p2.trans p1
  have p3 := affine_step 1542441841901568 1820 4113178245070848 4853 3 t (by decide) (by decide)
  have q3 := p3.trans q2
  have p4 := affine_step 4113178245070848 4853 2742118830047232 3235 1 t (by decide) (by decide)
  have q4 := p4.trans q3
  have p5 := affine_step 2742118830047232 3235 3656158440062976 4313 2 t (by decide) (by decide)
  have q5 := p5.trans q4
  have p6 := affine_step 3656158440062976 4313 2437438960041984 2875 1 t (by decide) (by decide)
  have q6 := p6.trans q5
  have p7 := affine_step 2437438960041984 2875 812479653347328 958 0 t (by decide) (by decide)
  have q7 := p7.trans q6
  have p8 := affine_step 812479653347328 958 270826551115776 319 0 t (by decide) (by decide)
  have q8 := p8.trans q7
  have p9 := affine_step 270826551115776 319 361102068154368 425 2 t (by decide) (by decide)
  have q9 := p9.trans q8
  have p10 := affine_step 361102068154368 425 962938848411648 1133 3 t (by decide) (by decide)
  have q10 := p10.trans q9
  have p11 := affine_step 962938848411648 1133 641959232274432 755 1 t (by decide) (by decide)
  have q11 := p11.trans q10
  have p12 := affine_step 641959232274432 755 427972821516288 503 1 t (by decide) (by decide)
  have q12 := p12.trans q11
  have p13 := affine_step 427972821516288 503 285315214344192 335 1 t (by decide) (by decide)
  have q13 := p13.trans q12
  have p14 := affine_step 285315214344192 335 190210142896128 223 1 t (by decide) (by decide)
  have q14 := p14.trans q13
  have p15 := affine_step 190210142896128 223 63403380965376 74 0 t (by decide) (by decide)
  have q15 := p15.trans q14
  have p16 := affine_step 63403380965376 74 42268920643584 49 1 t (by decide) (by decide)
  have q16 := p16.trans q15
  have p17 := affine_step 42268920643584 49 14089640214528 16 0 t (by decide) (by decide)
  have q17 := p17.trans q16
  have p18 := affine_step 14089640214528 16 4696546738176 5 0 t (by decide) (by decide)
  have q18 := p18.trans q17
  have p19 := affine_step 4696546738176 5 12524124635136 13 3 t (by decide) (by decide)
  have q19 := p19.trans q18
  have p20 := affine_step 12524124635136 13 16698832846848 17 2 t (by decide) (by decide)
  have q20 := p20.trans q19
  have p21 := affine_step 16698832846848 17 11132555231232 11 1 t (by decide) (by decide)
  have q21 := p21.trans q20
  have p22 := affine_step 11132555231232 11 7421703487488 7 1 t (by decide) (by decide)
  have q22 := p22.trans q21
  have p23 := affine_step 7421703487488 7 2473901162496 2 0 t (by decide) (by decide)
  have q23 := p23.trans q22
  have p24 := affine_step 2473901162496 2 1649267441664 1 1 t (by decide) (by decide)
  have q24 := p24.trans q23
  have p25 := affine_step 1649267441664 1 549755813888 0 0 t (by decide) (by decide)
  have q25 := p25.trans q24
  have nd : ¬ 3 ∣ 549755813888*t+0 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod]
    norm_num <;> omega
  exact ⟨549755813888*t+0, by omega, by omega, nd, q25⟩

private theorem row1 (t : ℕ) (ht : t % 3 ≠ 0) :
    Good (2541865828329*t+1) := by
  have p1 := affine_step 2541865828329 1 13881976577114112 5461 14 t (by decide) (by decide)
  have p2 := affine_step 13881976577114112 5461 4627325525704704 1820 0 t (by decide) (by decide)
  have q2 := p2.trans p1
  have p3 := affine_step 4627325525704704 1820 12339534735212544 4853 3 t (by decide) (by decide)
  have q3 := p3.trans q2
  have p4 := affine_step 12339534735212544 4853 8226356490141696 3235 1 t (by decide) (by decide)
  have q4 := p4.trans q3
  have p5 := affine_step 8226356490141696 3235 10968475320188928 4313 2 t (by decide) (by decide)
  have q5 := p5.trans q4
  have p6 := affine_step 10968475320188928 4313 7312316880125952 2875 1 t (by decide) (by decide)
  have q6 := p6.trans q5
  have p7 := affine_step 7312316880125952 2875 2437438960041984 958 0 t (by decide) (by decide)
  have q7 := p7.trans q6
  have p8 := affine_step 2437438960041984 958 812479653347328 319 0 t (by decide) (by decide)
  have q8 := p8.trans q7
  have p9 := affine_step 812479653347328 319 1083306204463104 425 2 t (by decide) (by decide)
  have q9 := p9.trans q8
  have p10 := affine_step 1083306204463104 425 2888816545234944 1133 3 t (by decide) (by decide)
  have q10 := p10.trans q9
  have p11 := affine_step 2888816545234944 1133 1925877696823296 755 1 t (by decide) (by decide)
  have q11 := p11.trans q10
  have p12 := affine_step 1925877696823296 755 1283918464548864 503 1 t (by decide) (by decide)
  have q12 := p12.trans q11
  have p13 := affine_step 1283918464548864 503 855945643032576 335 1 t (by decide) (by decide)
  have q13 := p13.trans q12
  have p14 := affine_step 855945643032576 335 570630428688384 223 1 t (by decide) (by decide)
  have q14 := p14.trans q13
  have p15 := affine_step 570630428688384 223 190210142896128 74 0 t (by decide) (by decide)
  have q15 := p15.trans q14
  have p16 := affine_step 190210142896128 74 126806761930752 49 1 t (by decide) (by decide)
  have q16 := p16.trans q15
  have p17 := affine_step 126806761930752 49 42268920643584 16 0 t (by decide) (by decide)
  have q17 := p17.trans q16
  have p18 := affine_step 42268920643584 16 14089640214528 5 0 t (by decide) (by decide)
  have q18 := p18.trans q17
  have p19 := affine_step 14089640214528 5 37572373905408 13 3 t (by decide) (by decide)
  have q19 := p19.trans q18
  have p20 := affine_step 37572373905408 13 50096498540544 17 2 t (by decide) (by decide)
  have q20 := p20.trans q19
  have p21 := affine_step 50096498540544 17 33397665693696 11 1 t (by decide) (by decide)
  have q21 := p21.trans q20
  have p22 := affine_step 33397665693696 11 22265110462464 7 1 t (by decide) (by decide)
  have q22 := p22.trans q21
  have p23 := affine_step 22265110462464 7 7421703487488 2 0 t (by decide) (by decide)
  have q23 := p23.trans q22
  have p24 := affine_step 7421703487488 2 4947802324992 1 1 t (by decide) (by decide)
  have q24 := p24.trans q23
  have p25 := affine_step 4947802324992 1 6597069766656 1 2 t (by decide) (by decide)
  have q25 := p25.trans q24
  have p26 := affine_step 6597069766656 1 2199023255552 0 0 t (by decide) (by decide)
  have q26 := p26.trans q25
  have nd : ¬ 3 ∣ 2199023255552*t+0 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod]
    norm_num <;> omega
  exact ⟨2199023255552*t+0, by omega, by omega, nd, q26⟩

private theorem row2 (t : ℕ) (ht : t % 3 ≠ 2) :
    Good (31381059609*t+17406681503) := by
  have p1 := affine_step 31381059609 17406681503 1371059415023616 760509519320405 17 t (by decide) (by decide)
  have p2 := affine_step 1371059415023616 760509519320405 914039610015744 507006346213603 1 t (by decide) (by decide)
  have q2 := p2.trans p1
  have p3 := affine_step 914039610015744 507006346213603 1218719480020992 676008461618137 2 t (by decide) (by decide)
  have q3 := p3.trans q2
  have p4 := affine_step 1218719480020992 676008461618137 1624959306694656 901344615490849 2 t (by decide) (by decide)
  have q4 := p4.trans q3
  have p5 := affine_step 1624959306694656 901344615490849 541653102231552 300448205163616 0 t (by decide) (by decide)
  have q5 := p5.trans q4
  have p6 := affine_step 541653102231552 300448205163616 180551034077184 100149401721205 0 t (by decide) (by decide)
  have q6 := p6.trans q5
  have p7 := affine_step 180551034077184 100149401721205 240734712102912 133532535628273 2 t (by decide) (by decide)
  have q7 := p7.trans q6
  have p8 := affine_step 240734712102912 133532535628273 80244904034304 44510845209424 0 t (by decide) (by decide)
  have q8 := p8.trans q7
  have p9 := affine_step 80244904034304 44510845209424 26748301344768 14836948403141 0 t (by decide) (by decide)
  have q9 := p9.trans q8
  have p10 := affine_step 26748301344768 14836948403141 17832200896512 9891298935427 1 t (by decide) (by decide)
  have q10 := p10.trans q9
  have p11 := affine_step 17832200896512 9891298935427 5944066965504 3297099645142 0 t (by decide) (by decide)
  have q11 := p11.trans q10
  have p12 := affine_step 5944066965504 3297099645142 1981355655168 1099033215047 0 t (by decide) (by decide)
  have q12 := p12.trans q11
  have p13 := affine_step 1981355655168 1099033215047 1320903770112 732688810031 1 t (by decide) (by decide)
  have q13 := p13.trans q12
  have p14 := affine_step 1320903770112 732688810031 880602513408 488459206687 1 t (by decide) (by decide)
  have q14 := p14.trans q13
  have p15 := affine_step 880602513408 488459206687 293534171136 162819735562 0 t (by decide) (by decide)
  have q15 := p15.trans q14
  have p16 := affine_step 293534171136 162819735562 391378894848 217092980749 2 t (by decide) (by decide)
  have q16 := p16.trans q15
  have p17 := affine_step 391378894848 217092980749 521838526464 289457307665 2 t (by decide) (by decide)
  have q17 := p17.trans q16
  have p18 := affine_step 521838526464 289457307665 347892350976 192971538443 1 t (by decide) (by decide)
  have q18 := p18.trans q17
  have p19 := affine_step 347892350976 192971538443 231928233984 128647692295 1 t (by decide) (by decide)
  have q19 := p19.trans q18
  have p20 := affine_step 231928233984 128647692295 77309411328 42882564098 0 t (by decide) (by decide)
  have q20 := p20.trans q19
  have p21 := affine_step 77309411328 42882564098 51539607552 28588376065 1 t (by decide) (by decide)
  have q21 := p21.trans q20
  have p22 := affine_step 51539607552 28588376065 17179869184 9529458688 0 t (by decide) (by decide)
  have q22 := p22.trans q21
  have nd : ¬ 3 ∣ 17179869184*t+9529458688 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod]
    norm_num <;> omega
  exact ⟨17179869184*t+9529458688, by omega, by omega, nd, q22⟩

private theorem row3 (t : ℕ) (ht : t % 3 ≠ 1) :
    Good (94143178827*t+80168800721) := by
  have p1 := affine_step 94143178827 80168800721 4113178245070848 3502628349367637 17 t (by decide) (by decide)
  have p2 := affine_step 4113178245070848 3502628349367637 2742118830047232 2335085566245091 1 t (by decide) (by decide)
  have q2 := p2.trans p1
  have p3 := affine_step 2742118830047232 2335085566245091 3656158440062976 3113447421660121 2 t (by decide) (by decide)
  have q3 := p3.trans q2
  have p4 := affine_step 3656158440062976 3113447421660121 4874877920083968 4151263228880161 2 t (by decide) (by decide)
  have q4 := p4.trans q3
  have p5 := affine_step 4874877920083968 4151263228880161 1624959306694656 1383754409626720 0 t (by decide) (by decide)
  have q5 := p5.trans q4
  have p6 := affine_step 1624959306694656 1383754409626720 541653102231552 461251469875573 0 t (by decide) (by decide)
  have q6 := p6.trans q5
  have p7 := affine_step 541653102231552 461251469875573 722204136308736 615001959834097 2 t (by decide) (by decide)
  have q7 := p7.trans q6
  have p8 := affine_step 722204136308736 615001959834097 240734712102912 205000653278032 0 t (by decide) (by decide)
  have q8 := p8.trans q7
  have p9 := affine_step 240734712102912 205000653278032 80244904034304 68333551092677 0 t (by decide) (by decide)
  have q9 := p9.trans q8
  have p10 := affine_step 80244904034304 68333551092677 53496602689536 45555700728451 1 t (by decide) (by decide)
  have q10 := p10.trans q9
  have p11 := affine_step 53496602689536 45555700728451 17832200896512 15185233576150 0 t (by decide) (by decide)
  have q11 := p11.trans q10
  have p12 := affine_step 17832200896512 15185233576150 5944066965504 5061744525383 0 t (by decide) (by decide)
  have q12 := p12.trans q11
  have p13 := affine_step 5944066965504 5061744525383 3962711310336 3374496350255 1 t (by decide) (by decide)
  have q13 := p13.trans q12
  have p14 := affine_step 3962711310336 3374496350255 2641807540224 2249664233503 1 t (by decide) (by decide)
  have q14 := p14.trans q13
  have p15 := affine_step 2641807540224 2249664233503 880602513408 749888077834 0 t (by decide) (by decide)
  have q15 := p15.trans q14
  have p16 := affine_step 880602513408 749888077834 1174136684544 999850770445 2 t (by decide) (by decide)
  have q16 := p16.trans q15
  have p17 := affine_step 1174136684544 999850770445 1565515579392 1333134360593 2 t (by decide) (by decide)
  have q17 := p17.trans q16
  have p18 := affine_step 1565515579392 1333134360593 1043677052928 888756240395 1 t (by decide) (by decide)
  have q18 := p18.trans q17
  have p19 := affine_step 1043677052928 888756240395 695784701952 592504160263 1 t (by decide) (by decide)
  have q19 := p19.trans q18
  have p20 := affine_step 695784701952 592504160263 231928233984 197501386754 0 t (by decide) (by decide)
  have q20 := p20.trans q19
  have p21 := affine_step 231928233984 197501386754 154618822656 131667591169 1 t (by decide) (by decide)
  have q21 := p21.trans q20
  have p22 := affine_step 154618822656 131667591169 206158430208 175556788225 2 t (by decide) (by decide)
  have q22 := p22.trans q21
  have p23 := affine_step 206158430208 175556788225 68719476736 58518929408 0 t (by decide) (by decide)
  have q23 := p23.trans q22
  have nd : ¬ 3 ∣ 68719476736*t+58518929408 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod]
    norm_num <;> omega
  exact ⟨68719476736*t+58518929408, by omega, by omega, nd, q23⟩

private theorem row4 (t : ℕ) (ht : t % 3 ≠ 1) :
    Good (282429536481*t+174311979548) := by
  have p1 := affine_step 282429536481 174311979548 12339534735212544 7615806594438485 17 t (by decide) (by decide)
  have p2 := affine_step 12339534735212544 7615806594438485 8226356490141696 5077204396292323 1 t (by decide) (by decide)
  have q2 := p2.trans p1
  have p3 := affine_step 8226356490141696 5077204396292323 10968475320188928 6769605861723097 2 t (by decide) (by decide)
  have q3 := p3.trans q2
  have p4 := affine_step 10968475320188928 6769605861723097 14624633760251904 9026141148964129 2 t (by decide) (by decide)
  have q4 := p4.trans q3
  have p5 := affine_step 14624633760251904 9026141148964129 4874877920083968 3008713716321376 0 t (by decide) (by decide)
  have q5 := p5.trans q4
  have p6 := affine_step 4874877920083968 3008713716321376 1624959306694656 1002904572107125 0 t (by decide) (by decide)
  have q6 := p6.trans q5
  have p7 := affine_step 1624959306694656 1002904572107125 2166612408926208 1337206096142833 2 t (by decide) (by decide)
  have q7 := p7.trans q6
  have p8 := affine_step 2166612408926208 1337206096142833 722204136308736 445735365380944 0 t (by decide) (by decide)
  have q8 := p8.trans q7
  have p9 := affine_step 722204136308736 445735365380944 240734712102912 148578455126981 0 t (by decide) (by decide)
  have q9 := p9.trans q8
  have p10 := affine_step 240734712102912 148578455126981 160489808068608 99052303417987 1 t (by decide) (by decide)
  have q10 := p10.trans q9
  have p11 := affine_step 160489808068608 99052303417987 53496602689536 33017434472662 0 t (by decide) (by decide)
  have q11 := p11.trans q10
  have p12 := affine_step 53496602689536 33017434472662 17832200896512 11005811490887 0 t (by decide) (by decide)
  have q12 := p12.trans q11
  have p13 := affine_step 17832200896512 11005811490887 11888133931008 7337207660591 1 t (by decide) (by decide)
  have q13 := p13.trans q12
  have p14 := affine_step 11888133931008 7337207660591 7925422620672 4891471773727 1 t (by decide) (by decide)
  have q14 := p14.trans q13
  have p15 := affine_step 7925422620672 4891471773727 2641807540224 1630490591242 0 t (by decide) (by decide)
  have q15 := p15.trans q14
  have p16 := affine_step 2641807540224 1630490591242 3522410053632 2173987454989 2 t (by decide) (by decide)
  have q16 := p16.trans q15
  have p17 := affine_step 3522410053632 2173987454989 4696546738176 2898649939985 2 t (by decide) (by decide)
  have q17 := p17.trans q16
  have p18 := affine_step 4696546738176 2898649939985 3131031158784 1932433293323 1 t (by decide) (by decide)
  have q18 := p18.trans q17
  have p19 := affine_step 3131031158784 1932433293323 2087354105856 1288288862215 1 t (by decide) (by decide)
  have q19 := p19.trans q18
  have p20 := affine_step 2087354105856 1288288862215 695784701952 429429620738 0 t (by decide) (by decide)
  have q20 := p20.trans q19
  have p21 := affine_step 695784701952 429429620738 463856467968 286286413825 1 t (by decide) (by decide)
  have q21 := p21.trans q20
  have p22 := affine_step 463856467968 286286413825 618475290624 381715218433 2 t (by decide) (by decide)
  have q22 := p22.trans q21
  have p23 := affine_step 618475290624 381715218433 824633720832 508953624577 2 t (by decide) (by decide)
  have q23 := p23.trans q22
  have p24 := affine_step 824633720832 508953624577 274877906944 169651208192 0 t (by decide) (by decide)
  have q24 := p24.trans q23
  have nd : ¬ 3 ∣ 274877906944*t+169651208192 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod]
    norm_num <;> omega
  exact ⟨274877906944*t+169651208192, by omega, by omega, nd, q24⟩

private theorem row5 (t : ℕ) (ht : t % 3 ≠ 2) :
    Good (31381059609*t+28439085272) := by
  have p1 := affine_step 31381059609 28439085272 1371059415023616 1242522594923861 17 t (by decide) (by decide)
  have p2 := affine_step 1371059415023616 1242522594923861 914039610015744 828348396615907 1 t (by decide) (by decide)
  have q2 := p2.trans p1
  have p3 := affine_step 914039610015744 828348396615907 304679870005248 276116132205302 0 t (by decide) (by decide)
  have q3 := p3.trans q2
  have p4 := affine_step 304679870005248 276116132205302 812479653347328 736309685880805 3 t (by decide) (by decide)
  have q4 := p4.trans q3
  have p5 := affine_step 812479653347328 736309685880805 270826551115776 245436561960268 0 t (by decide) (by decide)
  have q5 := p5.trans q4
  have p6 := affine_step 270826551115776 245436561960268 361102068154368 327248749280357 2 t (by decide) (by decide)
  have q6 := p6.trans q5
  have p7 := affine_step 361102068154368 327248749280357 240734712102912 218165832853571 1 t (by decide) (by decide)
  have q7 := p7.trans q6
  have p8 := affine_step 240734712102912 218165832853571 160489808068608 145443888569047 1 t (by decide) (by decide)
  have q8 := p8.trans q7
  have p9 := affine_step 160489808068608 145443888569047 53496602689536 48481296189682 0 t (by decide) (by decide)
  have q9 := p9.trans q8
  have p10 := affine_step 53496602689536 48481296189682 17832200896512 16160432063227 0 t (by decide) (by decide)
  have q10 := p10.trans q9
  have p11 := affine_step 17832200896512 16160432063227 5944066965504 5386810687742 0 t (by decide) (by decide)
  have q11 := p11.trans q10
  have p12 := affine_step 5944066965504 5386810687742 3962711310336 3591207125161 1 t (by decide) (by decide)
  have q12 := p12.trans q11
  have p13 := affine_step 3962711310336 3591207125161 1320903770112 1197069041720 0 t (by decide) (by decide)
  have q13 := p13.trans q12
  have p14 := affine_step 1320903770112 1197069041720 880602513408 798046027813 1 t (by decide) (by decide)
  have q14 := p14.trans q13
  have p15 := affine_step 880602513408 798046027813 1174136684544 1064061370417 2 t (by decide) (by decide)
  have q15 := p15.trans q14
  have p16 := affine_step 1174136684544 1064061370417 391378894848 354687123472 0 t (by decide) (by decide)
  have q16 := p16.trans q15
  have p17 := affine_step 391378894848 354687123472 130459631616 118229041157 0 t (by decide) (by decide)
  have q17 := p17.trans q16
  have p18 := affine_step 130459631616 118229041157 347892350976 315277443085 3 t (by decide) (by decide)
  have q18 := p18.trans q17
  have p19 := affine_step 347892350976 315277443085 115964116992 105092481028 0 t (by decide) (by decide)
  have q19 := p19.trans q18
  have p20 := affine_step 115964116992 105092481028 38654705664 35030827009 0 t (by decide) (by decide)
  have q20 := p20.trans q19
  have p21 := affine_step 38654705664 35030827009 51539607552 46707769345 2 t (by decide) (by decide)
  have q21 := p21.trans q20
  have p22 := affine_step 51539607552 46707769345 17179869184 15569256448 0 t (by decide) (by decide)
  have q22 := p22.trans q21
  have nd : ¬ 3 ∣ 17179869184*t+15569256448 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod]
    norm_num <;> omega
  exact ⟨17179869184*t+15569256448, by omega, by omega, nd, q22⟩

private theorem row6 (t : ℕ) (ht : t % 3 ≠ 1) :
    Good (94143178827*t+91201204490) := by
  have p1 := affine_step 94143178827 91201204490 4113178245070848 3984641424971093 17 t (by decide) (by decide)
  have p2 := affine_step 4113178245070848 3984641424971093 2742118830047232 2656427616647395 1 t (by decide) (by decide)
  have q2 := p2.trans p1
  have p3 := affine_step 2742118830047232 2656427616647395 914039610015744 885475872215798 0 t (by decide) (by decide)
  have q3 := p3.trans q2
  have p4 := affine_step 914039610015744 885475872215798 2437438960041984 2361268992575461 3 t (by decide) (by decide)
  have q4 := p4.trans q3
  have p5 := affine_step 2437438960041984 2361268992575461 812479653347328 787089664191820 0 t (by decide) (by decide)
  have q5 := p5.trans q4
  have p6 := affine_step 812479653347328 787089664191820 1083306204463104 1049452885589093 2 t (by decide) (by decide)
  have q6 := p6.trans q5
  have p7 := affine_step 1083306204463104 1049452885589093 722204136308736 699635257059395 1 t (by decide) (by decide)
  have q7 := p7.trans q6
  have p8 := affine_step 722204136308736 699635257059395 481469424205824 466423504706263 1 t (by decide) (by decide)
  have q8 := p8.trans q7
  have p9 := affine_step 481469424205824 466423504706263 160489808068608 155474501568754 0 t (by decide) (by decide)
  have q9 := p9.trans q8
  have p10 := affine_step 160489808068608 155474501568754 53496602689536 51824833856251 0 t (by decide) (by decide)
  have q10 := p10.trans q9
  have p11 := affine_step 53496602689536 51824833856251 17832200896512 17274944618750 0 t (by decide) (by decide)
  have q11 := p11.trans q10
  have p12 := affine_step 17832200896512 17274944618750 11888133931008 11516629745833 1 t (by decide) (by decide)
  have q12 := p12.trans q11
  have p13 := affine_step 11888133931008 11516629745833 3962711310336 3838876581944 0 t (by decide) (by decide)
  have q13 := p13.trans q12
  have p14 := affine_step 3962711310336 3838876581944 2641807540224 2559251054629 1 t (by decide) (by decide)
  have q14 := p14.trans q13
  have p15 := affine_step 2641807540224 2559251054629 3522410053632 3412334739505 2 t (by decide) (by decide)
  have q15 := p15.trans q14
  have p16 := affine_step 3522410053632 3412334739505 1174136684544 1137444913168 0 t (by decide) (by decide)
  have q16 := p16.trans q15
  have p17 := affine_step 1174136684544 1137444913168 391378894848 379148304389 0 t (by decide) (by decide)
  have q17 := p17.trans q16
  have p18 := affine_step 391378894848 379148304389 1043677052928 1011062145037 3 t (by decide) (by decide)
  have q18 := p18.trans q17
  have p19 := affine_step 1043677052928 1011062145037 347892350976 337020715012 0 t (by decide) (by decide)
  have q19 := p19.trans q18
  have p20 := affine_step 347892350976 337020715012 115964116992 112340238337 0 t (by decide) (by decide)
  have q20 := p20.trans q19
  have p21 := affine_step 115964116992 112340238337 154618822656 149786984449 2 t (by decide) (by decide)
  have q21 := p21.trans q20
  have p22 := affine_step 154618822656 149786984449 206158430208 199715979265 2 t (by decide) (by decide)
  have q22 := p22.trans q21
  have p23 := affine_step 206158430208 199715979265 68719476736 66571993088 0 t (by decide) (by decide)
  have q23 := p23.trans q22
  have nd : ¬ 3 ∣ 68719476736*t+66571993088 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod]
    norm_num <;> omega
  exact ⟨68719476736*t+66571993088, by omega, by omega, nd, q23⟩

private theorem row7 (t : ℕ) (ht : t % 3 ≠ 0) :
    Good (282429536481*t+185344383317) := by
  have p1 := affine_step 282429536481 185344383317 12339534735212544 8097819670041941 17 t (by decide) (by decide)
  have p2 := affine_step 12339534735212544 8097819670041941 8226356490141696 5398546446694627 1 t (by decide) (by decide)
  have q2 := p2.trans p1
  have p3 := affine_step 8226356490141696 5398546446694627 2742118830047232 1799515482231542 0 t (by decide) (by decide)
  have q3 := p3.trans q2
  have p4 := affine_step 2742118830047232 1799515482231542 7312316880125952 4798707952617445 3 t (by decide) (by decide)
  have q4 := p4.trans q3
  have p5 := affine_step 7312316880125952 4798707952617445 2437438960041984 1599569317539148 0 t (by decide) (by decide)
  have q5 := p5.trans q4
  have p6 := affine_step 2437438960041984 1599569317539148 3249918613389312 2132759090052197 2 t (by decide) (by decide)
  have q6 := p6.trans q5
  have p7 := affine_step 3249918613389312 2132759090052197 2166612408926208 1421839393368131 1 t (by decide) (by decide)
  have q7 := p7.trans q6
  have p8 := affine_step 2166612408926208 1421839393368131 1444408272617472 947892928912087 1 t (by decide) (by decide)
  have q8 := p8.trans q7
  have p9 := affine_step 1444408272617472 947892928912087 481469424205824 315964309637362 0 t (by decide) (by decide)
  have q9 := p9.trans q8
  have p10 := affine_step 481469424205824 315964309637362 160489808068608 105321436545787 0 t (by decide) (by decide)
  have q10 := p10.trans q9
  have p11 := affine_step 160489808068608 105321436545787 53496602689536 35107145515262 0 t (by decide) (by decide)
  have q11 := p11.trans q10
  have p12 := affine_step 53496602689536 35107145515262 35664401793024 23404763676841 1 t (by decide) (by decide)
  have q12 := p12.trans q11
  have p13 := affine_step 35664401793024 23404763676841 11888133931008 7801587892280 0 t (by decide) (by decide)
  have q13 := p13.trans q12
  have p14 := affine_step 11888133931008 7801587892280 7925422620672 5201058594853 1 t (by decide) (by decide)
  have q14 := p14.trans q13
  have p15 := affine_step 7925422620672 5201058594853 10567230160896 6934744793137 2 t (by decide) (by decide)
  have q15 := p15.trans q14
  have p16 := affine_step 10567230160896 6934744793137 3522410053632 2311581597712 0 t (by decide) (by decide)
  have q16 := p16.trans q15
  have p17 := affine_step 3522410053632 2311581597712 1174136684544 770527199237 0 t (by decide) (by decide)
  have q17 := p17.trans q16
  have p18 := affine_step 1174136684544 770527199237 3131031158784 2054739197965 3 t (by decide) (by decide)
  have q18 := p18.trans q17
  have p19 := affine_step 3131031158784 2054739197965 1043677052928 684913065988 0 t (by decide) (by decide)
  have q19 := p19.trans q18
  have p20 := affine_step 1043677052928 684913065988 347892350976 228304355329 0 t (by decide) (by decide)
  have q20 := p20.trans q19
  have p21 := affine_step 347892350976 228304355329 463856467968 304405807105 2 t (by decide) (by decide)
  have q21 := p21.trans q20
  have p22 := affine_step 463856467968 304405807105 618475290624 405874409473 2 t (by decide) (by decide)
  have q22 := p22.trans q21
  have p23 := affine_step 618475290624 405874409473 824633720832 541165879297 2 t (by decide) (by decide)
  have q23 := p23.trans q22
  have p24 := affine_step 824633720832 541165879297 274877906944 180388626432 0 t (by decide) (by decide)
  have q24 := p24.trans q23
  have nd : ¬ 3 ∣ 274877906944*t+180388626432 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod]
    norm_num <;> omega
  exact ⟨274877906944*t+180388626432, by omega, by omega, nd, q24⟩

def H1 : Prop := ∀ n : ℕ, 1000000 < n → n % 7625597484987 = 1 →
  (∀ e k : ℕ, 0 < k → 2^e ≤ 3^k → ¬ 3^(k+1) ∣ 2^(e+1)*n+1) →
  ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n

def H2 : Prop := ∀ n : ℕ, 1000000 < n →
  n % 847288609443 ∈ [456741516029,185344383317] →
  (∀ e k : ℕ, 0 < k → 2^e ≤ 3^k → ¬ 3^(k+1) ∣ 2^(e+1)*n+1) →
  ∃ m : ℕ, 0 < m ∧ m < n ∧ ¬ 3 ∣ m ∧ ReflTransGen Step m n

theorem main : H1 → H2 → OMA.R_oeis_a125731_R1.H1 := by
  intro h1 h2 n hn h htrip
  rcases h with hc | hside
  ·
    by_cases h00 : n % 2541865828329 = 1
    swap
    · have heq : n = 847288609443*(n/847288609443)+1 := by omega
      have hf : (n/847288609443) % 3 ≠ 0 := by omega
      have path := row0 (n/847288609443) hf
      rwa [← heq] at path
    by_cases h01 : n % 7625597484987 = 1
    swap
    · have heq : n = 2541865828329*(n/2541865828329)+1 := by omega
      have hf : (n/2541865828329) % 3 ≠ 0 := by omega
      have path := row1 (n/2541865828329) hf
      rwa [← heq] at path
    exact h1 n hn h01 htrip
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hside
    rcases hside with hb | hb
    ·
      by_cases h10 : n % 94143178827 = 80168800721
      swap
      · have heq : n = 31381059609*(n/31381059609)+17406681503 := by omega
        have hf : (n/31381059609) % 3 ≠ 2 := by omega
        have path := row2 (n/31381059609) hf
        rwa [← heq] at path
      by_cases h11 : n % 282429536481 = 174311979548
      swap
      · have heq : n = 94143178827*(n/94143178827)+80168800721 := by omega
        have hf : (n/94143178827) % 3 ≠ 1 := by omega
        have path := row3 (n/94143178827) hf
        rwa [← heq] at path
      by_cases h12 : n % 847288609443 = 456741516029
      swap
      · have heq : n = 282429536481*(n/282429536481)+174311979548 := by omega
        have hf : (n/282429536481) % 3 ≠ 1 := by omega
        have path := row4 (n/282429536481) hf
        rwa [← heq] at path
      exact h2 n hn (by simp [h12]) htrip
    ·
      by_cases h20 : n % 94143178827 = 91201204490
      swap
      · have heq : n = 31381059609*(n/31381059609)+28439085272 := by omega
        have hf : (n/31381059609) % 3 ≠ 2 := by omega
        have path := row5 (n/31381059609) hf
        rwa [← heq] at path
      by_cases h21 : n % 282429536481 = 185344383317
      swap
      · have heq : n = 94143178827*(n/94143178827)+91201204490 := by omega
        have hf : (n/94143178827) % 3 ≠ 1 := by omega
        have path := row6 (n/94143178827) hf
        rwa [← heq] at path
      by_cases h22 : n % 847288609443 = 185344383317
      swap
      · have heq : n = 282429536481*(n/282429536481)+185344383317 := by omega
        have hf : (n/282429536481) % 3 ≠ 0 := by omega
        have path := row7 (n/282429536481) hf
        rwa [← heq] at path
      exact h2 n hn (by simp [h22]) htrip

end OMA.R_oeis_a125731_R1_H1_R1
