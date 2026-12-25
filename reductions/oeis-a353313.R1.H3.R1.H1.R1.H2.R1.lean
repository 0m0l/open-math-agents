import OMAReductions.R_oeis_a353313_R1_H3_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a353313.R1.H3.R1.H1.R1 at n = 1019 (cases in [870, 1019]). -/

namespace OMA.R_oeis_a353313_R1_H3_R1_H1_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_870 (hr : 870 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 870 ∧ step^[p] (step^[t] 870) = step^[t] 870 :=
  absurd hr (by decide)
private theorem exists_871 (hr : 871 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 871 ∧ step^[p] (step^[t] 871) = step^[t] 871 :=
  absurd hr (by decide)
private theorem exists_872 (hr : 872 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 872 ∧ step^[p] (step^[t] 872) = step^[t] 872 :=
  absurd hr (by decide)
private theorem exists_873 (hr : 873 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 873 ∧ step^[p] (step^[t] 873) = step^[t] 873 :=
  absurd hr (by decide)
private theorem exists_874 (hr : 874 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 874 ∧ step^[p] (step^[t] 874) = step^[t] 874 :=
  absurd hr (by decide)
private theorem exists_875 (hr : 875 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 875 ∧ step^[p] (step^[t] 875) = step^[t] 875 :=
  absurd hr (by decide)
private theorem exists_876 (hr : 876 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 876 ∧ step^[p] (step^[t] 876) = step^[t] 876 :=
  absurd hr (by decide)
private theorem exists_877 (hr : 877 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 877 ∧ step^[p] (step^[t] 877) = step^[t] 877 :=
  absurd hr (by decide)
private theorem exists_878 (hr : 878 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 878 ∧ step^[p] (step^[t] 878) = step^[t] 878 :=
  absurd hr (by decide)
private theorem exists_879 (hr : 879 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 879 ∧ step^[p] (step^[t] 879) = step^[t] 879 :=
  absurd hr (by decide)
private theorem exists_880 (hr : 880 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 880 ∧ step^[p] (step^[t] 880) = step^[t] 880 :=
  absurd hr (by decide)
private theorem exists_881 (hr : 881 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 881 ∧ step^[p] (step^[t] 881) = step^[t] 881 :=
  absurd hr (by decide)
private theorem exists_882 (hr : 882 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 882 ∧ step^[p] (step^[t] 882) = step^[t] 882 :=
  absurd hr (by decide)
private theorem exists_883 (hr : 883 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 883 ∧ step^[p] (step^[t] 883) = step^[t] 883 :=
  absurd hr (by decide)
private theorem exists_884 (hr : 884 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 884 ∧ step^[p] (step^[t] 884) = step^[t] 884 :=
  absurd hr (by decide)
private theorem exists_885 (hr : 885 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 885 ∧ step^[p] (step^[t] 885) = step^[t] 885 :=
  absurd hr (by decide)
private theorem exists_886 (hr : 886 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 886 ∧ step^[p] (step^[t] 886) = step^[t] 886 :=
  absurd hr (by decide)
private theorem exists_887 (hr : 887 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 887 ∧ step^[p] (step^[t] 887) = step^[t] 887 :=
  absurd hr (by decide)
private theorem exists_888 (hr : 888 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 888 ∧ step^[p] (step^[t] 888) = step^[t] 888 :=
  absurd hr (by decide)
private theorem exists_889 (hr : 889 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 889 ∧ step^[p] (step^[t] 889) = step^[t] 889 :=
  absurd hr (by decide)
private theorem exists_890 (hr : 890 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 890 ∧ step^[p] (step^[t] 890) = step^[t] 890 :=
  absurd hr (by decide)
private theorem exists_891 (hr : 891 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 891 ∧ step^[p] (step^[t] 891) = step^[t] 891 :=
  absurd hr (by decide)
private theorem exists_892 (hr : 892 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 892 ∧ step^[p] (step^[t] 892) = step^[t] 892 :=
  absurd hr (by decide)
private theorem exists_893 (hr : 893 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 893 ∧ step^[p] (step^[t] 893) = step^[t] 893 :=
  absurd hr (by decide)
private theorem exists_894 (hr : 894 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 894 ∧ step^[p] (step^[t] 894) = step^[t] 894 :=
  absurd hr (by decide)
private theorem exists_895 (hr : 895 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 895 ∧ step^[p] (step^[t] 895) = step^[t] 895 :=
  absurd hr (by decide)
private theorem exists_896 (hr : 896 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 896 ∧ step^[p] (step^[t] 896) = step^[t] 896 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 896 = 76559) (by decide : step^[15] 76559 = 260560)) (step_trans (by decide : step^[15] 260560 = 4433434) (by decide : step^[15] 4433434 = 15086645))) (step_trans (step_trans (by decide : step^[15] 15086645 = 51338644) (by decide : step^[15] 51338644 = 873505544)) (step_trans (by decide : step^[15] 873505544 = 594493210) (by decide : step^[15] 594493210 = 10115052350)))) (step_trans (step_trans (step_trans (by decide : step^[15] 10115052350 = 4302584167790) (by decide : step^[15] 4302584167790 = 2928266488428)) (step_trans (by decide : step^[15] 2928266488428 = 79717158740) (by decide : step^[15] 79717158740 = 54254158778))) (step_trans (step_trans (by decide : step^[15] 54254158778 = 184622344235) (by decide : step^[15] 184622344235 = 3141271632185)) (step_trans (by decide : step^[15] 3141271632185 = 10689483450960) (by decide : step^[15] 10689483450960 = 36375414108809))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 36375414108809 = 618912390690059) (by decide : step^[15] 618912390690059 = 421221373539659)) (step_trans (by decide : step^[15] 421221373539659 = 286676189062669) (by decide : step^[15] 286676189062669 = 121941873291078919))) (step_trans (step_trans (by decide : step^[15] 121941873291078919 = 16598317995345466) (by decide : step^[15] 16598317995345466 = 282413408166377434)) (step_trans (by decide : step^[15] 282413408166377434 = 120128637634419632044) (by decide : step^[15] 120128637634419632044 = 81757532256542551944)))) (step_trans (step_trans (step_trans (by decide : step^[15] 81757532256542551944 = 6955350335593491189519) (by decide : step^[15] 6955350335593491189519 = 946738913577601240266)) (step_trans (by decide : step^[15] 946738913577601240266 = 644334596558905992810) (by decide : step^[15] 644334596558905992810 = 2192616498427568851169))) (step_trans (step_trans (by decide : step^[15] 2192616498427568851169 = 37306448659219700605485) (by decide : step^[15] 37306448659219700605485 = 1015605683938692720575)) (step_trans (by decide : step^[15] 1015605683938692720575 = 27648166532025877935) (by decide : step^[15] 27648166532025877935 = 752675102819511559)))))) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 752675102819511559 = 2561290139023060310) (by decide : step^[15] 2561290139023060310 = 1743171031347340494)) (step_trans (by decide : step^[15] 1743171031347340494 = 237274582698199553) (by decide : step^[15] 237274582698199553 = 20185636758448788600))) (step_trans (step_trans (by decide : step^[15] 20185636758448788600 = 1717250649903390300485) (by decide : step^[15] 1717250649903390300485 = 5843659687097698766624)) (step_trans (by decide : step^[15] 5843659687097698766624 = 99427414805555336928894) (by decide : step^[15] 99427414805555336928894 = 13533725568233194865595)))) (step_trans (step_trans (step_trans (by decide : step^[15] 13533725568233194865595 = 73686609720044763624) (by decide : step^[15] 73686609720044763624 = 250749342109232482159)) (step_trans (by decide : step^[15] 250749342109232482159 = 853278944534058747004) (by decide : step^[15] 853278944534058747004 = 2903636560162881204575))) (step_trans (step_trans (by decide : step^[15] 2903636560162881204575 = 395233250627948689940) (by decide : step^[15] 395233250627948689940 = 2151912874291295595)) (step_trans (by decide : step^[15] 2151912874291295595 = 2343289189957221) (by decide : step^[15] 2343289189957221 = 318960649695150))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 318960649695150 = 1085396293487559) (by decide : step^[15] 1085396293487559 = 1181923967159)) (step_trans (by decide : step^[15] 1181923967159 = 20109939805769) (by decide : step^[15] 20109939805769 = 342162178129409))) (step_trans (step_trans (by decide : step^[15] 342162178129409 = 5821745727383715) (by decide : step^[15] 5821745727383715 = 99054557986510209)) (step_trans (by decide : step^[15] 99054557986510209 = 21572757681678) (by decide : step^[15] 21572757681678 = 14682056391950)))) (step_trans (step_trans (step_trans (by decide : step^[15] 14682056391950 = 49961804391335) (by decide : step^[15] 49961804391335 = 4250395570279034)) (step_trans (by decide : step^[15] 4250395570279034 = 2892747805878644) (by decide : step^[15] 2892747805878644 = 78750221997500))) (step_trans (step_trans (by decide : step^[15] 78750221997500 = 267980389270915) (by decide : step^[15] 267980389270915 = 911914750361848)) (step_trans (by decide : step^[15] 911914750361848 = 620633856223520) (by decide : step^[15] 620633856223520 = 16895718962244))))))) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 16895718962244 = 459957697110) (by decide : step^[15] 459957697110 = 62607896005)) (step_trans (by decide : step^[15] 62607896005 = 213049410244) (by decide : step^[15] 213049410244 = 724989243775))) (step_trans (step_trans (by decide : step^[15] 724989243775 = 19736619909) (by decide : step^[15] 19736619909 = 335810297075)) (step_trans (by decide : step^[15] 335810297075 = 28568355697820) (by decide : step^[15] 28568355697820 = 3888628570965)))) (step_trans (step_trans (step_trans (by decide : step^[15] 3888628570965 = 21172282120) (by decide : step^[15] 21172282120 = 2881899895)) (step_trans (by decide : step^[15] 2881899895 = 9806863310) (by decide : step^[15] 9806863310 = 6674386400))) (step_trans (step_trans (by decide : step^[15] 6674386400 = 567809404803) (by decide : step^[15] 567809404803 = 386441540069)) (step_trans (by decide : step^[15] 386441540069 = 6575140470223) (by decide : step^[15] 6575140470223 = 2796831326357975))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2796831326357975 = 76139056226275) (by decide : step^[15] 76139056226275 = 6477370288201794)) (step_trans (by decide : step^[15] 6477370288201794 = 110209734477895934) (by decide : step^[15] 110209734477895934 = 9375861679400933695))) (step_trans (step_trans (by decide : step^[15] 9375861679400933695 = 159526347917823537325) (by decide : step^[15] 159526347917823537325 = 2714273796925778879405)) (step_trans (by decide : step^[15] 2714273796925778879405 = 46182228458417267199019) (by decide : step^[15] 46182228458417267199019 = 785771217259320039133415)))) (step_trans (step_trans (step_trans (by decide : step^[15] 785771217259320039133415 = 534782687179451874429345) (by decide : step^[15] 534782687179451874429345 = 14558564438355715069379)) (step_trans (by decide : step^[15] 14558564438355715069379 = 49541571648390197934404) (by decide : step^[15] 49541571648390197934404 = 53947457949661032910))) (step_trans (step_trans (by decide : step^[15] 53947457949661032910 = 917893335080606705100) (by decide : step^[15] 917893335080606705100 = 999524448840213390)) (step_trans (by decide : step^[15] 999524448840213390 = 85032443113134062325) (by decide : step^[15] 85032443113134062325 = 2314866079421101073)))))) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2314866079421101073 = 7877294785187014700) (by decide : step^[15] 7877294785187014700 = 1072230893775978067)) (step_trans (by decide : step^[15] 1072230893775978067 = 91217791205551717950) (by decide : step^[15] 91217791205551717950 = 2483251838601270460))) (step_trans (step_trans (by decide : step^[15] 2483251838601270460 = 8450297376775991353) (by decide : step^[15] 8450297376775991353 = 718891300571517752210)) (step_trans (by decide : step^[15] 718891300571517752210 = 12231633491567908358894) (by decide : step^[15] 12231633491567908358894 = 13319430762618265498)))) (step_trans (step_trans (step_trans (by decide : step^[15] 13319430762618265498 = 9064980771092460150) (by decide : step^[15] 9064980771092460150 = 30847367971198017473)) (step_trans (by decide : step^[15] 30847367971198017473 = 104971001569572734504) (by decide : step^[15] 104971001569572734504 = 71441499844054932950))) (step_trans (step_trans (by decide : step^[15] 71441499844054932950 = 1215547109118832107950) (by decide : step^[15] 1215547109118832107950 = 4136404688346155844659)) (step_trans (by decide : step^[15] 4136404688346155844659 = 2815167527020032130059) (by decide : step^[15] 2815167527020032130059 = 3065529145159837055))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3065529145159837055 = 1303967266383143929225) (by decide : step^[15] 1303967266383143929225 = 35498328439296149695)) (step_trans (by decide : step^[15] 35498328439296149695 = 3019945732321296858200) (by decide : step^[15] 3019945732321296858200 = 3288518914194667470))) (step_trans (step_trans (by decide : step^[15] 3288518914194667470 = 2238110716128573434) (by decide : step^[15] 2238110716128573434 = 7616102732491436449)) (step_trans (by decide : step^[15] 7616102732491436449 = 129584788665413128915) (by decide : step^[15] 129584788665413128915 = 88193229756850127159)))) (step_trans (step_trans (step_trans (by decide : step^[15] 88193229756850127159 = 2400913210585975715) (by decide : step^[15] 2400913210585975715 = 204252648582647001794)) (step_trans (by decide : step^[15] 204252648582647001794 = 5560436822999583530) (by decide : step^[15] 5560436822999583530 = 151373594796050484))) (step_trans (step_trans (by decide : step^[15] 151373594796050484 = 515111625463939825) (by decide : step^[15] 515111625463939825 = 70115263377500290)) (step_trans (by decide : step^[15] 70115263377500290 = 238596350551613915) (by decide : step^[15] 238596350551613915 = 32476933411800700)))))))) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 32476933411800700 = 22103255171255654) (by decide : step^[15] 22103255171255654 = 75215520346530065)) (step_trans (by decide : step^[15] 75215520346530065 = 255952096519993750) (by decide : step^[15] 255952096519993750 = 174196696137069124))) (step_trans (step_trans (by decide : step^[15] 174196696137069124 = 74097090231052341534) (by decide : step^[15] 74097090231052341534 = 252146172801740412319)) (step_trans (by decide : step^[15] 252146172801740412319 = 858032242026168339548) (by decide : step^[15] 858032242026168339548 = 583962326436208708534)))) (step_trans (step_trans (step_trans (by decide : step^[15] 583962326436208708534 = 79486989414644623035) (by decide : step^[15] 79486989414644623035 = 10819501875681386710)) (step_trans (by decide : step^[15] 10819501875681386710 = 36817855884319635695) (by decide : step^[15] 36817855884319635695 = 5011522813135647790))) (step_trans (step_trans (by decide : step^[15] 5011522813135647790 = 3410758218171447520) (by decide : step^[15] 3410758218171447520 = 2321304732432271130)) (step_trans (by decide : step^[15] 2321304732432271130 = 7899204980441680269) (by decide : step^[15] 7899204980441680269 = 43008529436911560))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 43008529436911560 = 146354412319467801) (by decide : step^[15] 146354412319467801 = 2490158845909487799)) (step_trans (by decide : step^[15] 2490158845909487799 = 542323285910710) (by decide : step^[15] 542323285910710 = 1845480578754817))) (step_trans (step_trans (by decide : step^[15] 1845480578754817 = 31400076808816435) (by decide : step^[15] 31400076808816435 = 13356477913531064335)) (step_trans (by decide : step^[15] 13356477913531064335 = 45450972197508423528) (by decide : step^[15] 45450972197508423528 = 773329199161812810450)))) (step_trans (step_trans (step_trans (by decide : step^[15] 773329199161812810450 = 526314858725098589560) (by decide : step^[15] 526314858725098589560 = 358201049197495733560)) (step_trans (by decide : step^[15] 358201049197495733560 = 6094640381091908730590) (by decide : step^[15] 6094640381091908730590 = 2592443647084089366405960))) (step_trans (step_trans (by decide : step^[15] 2592443647084089366405960 = 70574943418493297695244) (by decide : step^[15] 70574943418493297695244 = 48032120622234405052960)) (step_trans (by decide : step^[15] 48032120622234405052960 = 817246355334778917037622) (by decide : step^[15] 817246355334778917037622 = 111240827455585298053659)))))) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 111240827455585298053659 = 75708637990402347461415) (by decide : step^[15] 75708637990402347461415 = 16488328603705309110)) (step_trans (by decide : step^[15] 16488328603705309110 = 56108396974264192869) (by decide : step^[15] 56108396974264192869 = 305491457545469498))) (step_trans (step_trans (by decide : step^[15] 305491457545469498 = 5197808821069917728) (by decide : step^[15] 5197808821069917728 = 28300330760112065)) (step_trans (by decide : step^[15] 28300330760112065 = 96303647929148700) (by decide : step^[15] 96303647929148700 = 524341156749065)))) (step_trans (step_trans (step_trans (by decide : step^[15] 524341156749065 = 570972449275) (by decide : step^[15] 570972449275 = 388594254959)) (step_trans (by decide : step^[15] 388594254959 = 423153159) (by decide : step^[15] 423153159 = 1439954710))) (step_trans (step_trans (by decide : step^[15] 1439954710 = 196001803) (by decide : step^[15] 196001803 = 26679110)) (step_trans (by decide : step^[15] 26679110 = 3631473) (by decide : step^[15] 3631473 = 3955))))) (step_trans (by decide : step^[15] 3955 = 540) (by decide : step^[2] 540 = 60))))) (by decide : step^[3] 60 = 60)
private theorem exists_897 (hr : 897 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 897 ∧ step^[p] (step^[t] 897) = step^[t] 897 :=
  absurd hr (by decide)
private theorem exists_898 (hr : 898 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 898 ∧ step^[p] (step^[t] 898) = step^[t] 898 :=
  absurd hr (by decide)
private theorem exists_899 (hr : 899 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 899 ∧ step^[p] (step^[t] 899) = step^[t] 899 :=
  absurd hr (by decide)
private theorem exists_900 (hr : 900 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 900 ∧ step^[p] (step^[t] 900) = step^[t] 900 :=
  absurd hr (by decide)
private theorem exists_901 (hr : 901 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 901 ∧ step^[p] (step^[t] 901) = step^[t] 901 :=
  absurd hr (by decide)
private theorem exists_902 (hr : 902 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 902 ∧ step^[p] (step^[t] 902) = step^[t] 902 :=
  absurd hr (by decide)
private theorem exists_903 (hr : 903 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 903 ∧ step^[p] (step^[t] 903) = step^[t] 903 :=
  absurd hr (by decide)
private theorem exists_904 (hr : 904 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 904 ∧ step^[p] (step^[t] 904) = step^[t] 904 :=
  absurd hr (by decide)
private theorem exists_905 (hr : 905 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 905 ∧ step^[p] (step^[t] 905) = step^[t] 905 :=
  absurd hr (by decide)
private theorem exists_906 (hr : 906 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 906 ∧ step^[p] (step^[t] 906) = step^[t] 906 :=
  absurd hr (by decide)
private theorem exists_907 (hr : 907 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 907 ∧ step^[p] (step^[t] 907) = step^[t] 907 :=
  absurd hr (by decide)
private theorem exists_908 (hr : 908 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 908 ∧ step^[p] (step^[t] 908) = step^[t] 908 :=
  absurd hr (by decide)
private theorem exists_909 (hr : 909 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 909 ∧ step^[p] (step^[t] 909) = step^[t] 909 :=
  absurd hr (by decide)
private theorem exists_910 (hr : 910 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 910 ∧ step^[p] (step^[t] 910) = step^[t] 910 :=
  absurd hr (by decide)
private theorem exists_911 (hr : 911 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 911 ∧ step^[p] (step^[t] 911) = step^[t] 911 :=
  absurd hr (by decide)
private theorem exists_912 (hr : 912 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 912 ∧ step^[p] (step^[t] 912) = step^[t] 912 :=
  absurd hr (by decide)
private theorem exists_913 (hr : 913 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 913 ∧ step^[p] (step^[t] 913) = step^[t] 913 :=
  absurd hr (by decide)
private theorem exists_914 (hr : 914 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 914 ∧ step^[p] (step^[t] 914) = step^[t] 914 :=
  absurd hr (by decide)
private theorem exists_915 (hr : 915 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 915 ∧ step^[p] (step^[t] 915) = step^[t] 915 :=
  absurd hr (by decide)
private theorem exists_916 (hr : 916 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 916 ∧ step^[p] (step^[t] 916) = step^[t] 916 :=
  absurd hr (by decide)
private theorem exists_917 (hr : 917 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 917 ∧ step^[p] (step^[t] 917) = step^[t] 917 :=
  absurd hr (by decide)
private theorem exists_918 (hr : 918 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 918 ∧ step^[p] (step^[t] 918) = step^[t] 918 :=
  absurd hr (by decide)
private theorem exists_919 (hr : 919 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 919 ∧ step^[p] (step^[t] 919) = step^[t] 919 :=
  absurd hr (by decide)
private theorem exists_920 (hr : 920 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 920 ∧ step^[p] (step^[t] 920) = step^[t] 920 :=
  absurd hr (by decide)
private theorem exists_921 (hr : 921 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 921 ∧ step^[p] (step^[t] 921) = step^[t] 921 :=
  absurd hr (by decide)
private theorem exists_922 (hr : 922 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 922 ∧ step^[p] (step^[t] 922) = step^[t] 922 :=
  absurd hr (by decide)
private theorem exists_923 (hr : 923 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 923 ∧ step^[p] (step^[t] 923) = step^[t] 923 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 923 = 659) (by decide : step^[15] 659 = 2270)) (by decide : step^[9] 2270 = 225519)) (step_trans (step_trans (step_trans (by decide : step^[15] 225519 = 153499) (by decide : step^[15] 153499 = 20934)) (step_trans (by decide : step^[15] 20934 = 34) (by decide : step^[15] 34 = 3165))) (step_trans (step_trans (by decide : step^[15] 3165 = 1349825) (by decide : step^[15] 1349825 = 36747)) (by decide : step^[13] 36747 = 225519)))
private theorem exists_924 (hr : 924 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 924 ∧ step^[p] (step^[t] 924) = step^[t] 924 :=
  absurd hr (by decide)
private theorem exists_925 (hr : 925 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 925 ∧ step^[p] (step^[t] 925) = step^[t] 925 :=
  absurd hr (by decide)
private theorem exists_926 (hr : 926 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 926 ∧ step^[p] (step^[t] 926) = step^[t] 926 :=
  absurd hr (by decide)
private theorem exists_927 (hr : 927 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 927 ∧ step^[p] (step^[t] 927) = step^[t] 927 :=
  absurd hr (by decide)
private theorem exists_928 (hr : 928 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 928 ∧ step^[p] (step^[t] 928) = step^[t] 928 :=
  absurd hr (by decide)
private theorem exists_929 (hr : 929 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 929 ∧ step^[p] (step^[t] 929) = step^[t] 929 :=
  absurd hr (by decide)
private theorem exists_930 (hr : 930 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 930 ∧ step^[p] (step^[t] 930) = step^[t] 930 :=
  absurd hr (by decide)
private theorem exists_931 (hr : 931 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 931 ∧ step^[p] (step^[t] 931) = step^[t] 931 :=
  absurd hr (by decide)
private theorem exists_932 (hr : 932 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 932 ∧ step^[p] (step^[t] 932) = step^[t] 932 :=
  absurd hr (by decide)
private theorem exists_933 (hr : 933 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 933 ∧ step^[p] (step^[t] 933) = step^[t] 933 :=
  absurd hr (by decide)
private theorem exists_934 (hr : 934 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 934 ∧ step^[p] (step^[t] 934) = step^[t] 934 :=
  absurd hr (by decide)
private theorem exists_935 (hr : 935 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 935 ∧ step^[p] (step^[t] 935) = step^[t] 935 :=
  absurd hr (by decide)
private theorem exists_936 (hr : 936 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 936 ∧ step^[p] (step^[t] 936) = step^[t] 936 :=
  absurd hr (by decide)
private theorem exists_937 (hr : 937 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 937 ∧ step^[p] (step^[t] 937) = step^[t] 937 :=
  absurd hr (by decide)
private theorem exists_938 (hr : 938 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 938 ∧ step^[p] (step^[t] 938) = step^[t] 938 :=
  absurd hr (by decide)
private theorem exists_939 (hr : 939 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 939 ∧ step^[p] (step^[t] 939) = step^[t] 939 :=
  absurd hr (by decide)
private theorem exists_940 (hr : 940 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 940 ∧ step^[p] (step^[t] 940) = step^[t] 940 :=
  absurd hr (by decide)
private theorem exists_941 (hr : 941 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 941 ∧ step^[p] (step^[t] 941) = step^[t] 941 :=
  absurd hr (by decide)
private theorem exists_942 (hr : 942 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 942 ∧ step^[p] (step^[t] 942) = step^[t] 942 :=
  absurd hr (by decide)
private theorem exists_943 (hr : 943 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 943 ∧ step^[p] (step^[t] 943) = step^[t] 943 :=
  absurd hr (by decide)
private theorem exists_944 (hr : 944 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 944 ∧ step^[p] (step^[t] 944) = step^[t] 944 :=
  absurd hr (by decide)
private theorem exists_945 (hr : 945 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 945 ∧ step^[p] (step^[t] 945) = step^[t] 945 :=
  absurd hr (by decide)
private theorem exists_946 (hr : 946 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 946 ∧ step^[p] (step^[t] 946) = step^[t] 946 :=
  absurd hr (by decide)
private theorem exists_947 (hr : 947 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 947 ∧ step^[p] (step^[t] 947) = step^[t] 947 :=
  absurd hr (by decide)
private theorem exists_948 (hr : 948 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 948 ∧ step^[p] (step^[t] 948) = step^[t] 948 :=
  absurd hr (by decide)
private theorem exists_949 (hr : 949 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 949 ∧ step^[p] (step^[t] 949) = step^[t] 949 :=
  absurd hr (by decide)
private theorem exists_950 (hr : 950 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 950 ∧ step^[p] (step^[t] 950) = step^[t] 950 :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 950 = 81185) (by decide : step^[2] 81185 = 225519)) (step_trans (step_trans (step_trans (by decide : step^[15] 225519 = 153499) (by decide : step^[15] 153499 = 20934)) (step_trans (by decide : step^[15] 20934 = 34) (by decide : step^[15] 34 = 3165))) (step_trans (step_trans (by decide : step^[15] 3165 = 1349825) (by decide : step^[15] 1349825 = 36747)) (by decide : step^[13] 36747 = 225519)))
private theorem exists_951 (hr : 951 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 951 ∧ step^[p] (step^[t] 951) = step^[t] 951 :=
  absurd hr (by decide)
private theorem exists_952 (hr : 952 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 952 ∧ step^[p] (step^[t] 952) = step^[t] 952 :=
  absurd hr (by decide)
private theorem exists_953 (hr : 953 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 953 ∧ step^[p] (step^[t] 953) = step^[t] 953 :=
  absurd hr (by decide)
private theorem exists_954 (hr : 954 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 954 ∧ step^[p] (step^[t] 954) = step^[t] 954 :=
  absurd hr (by decide)
private theorem exists_955 (hr : 955 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 955 ∧ step^[p] (step^[t] 955) = step^[t] 955 :=
  absurd hr (by decide)
private theorem exists_956 (hr : 956 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 956 ∧ step^[p] (step^[t] 956) = step^[t] 956 :=
  absurd hr (by decide)
private theorem exists_957 (hr : 957 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 957 ∧ step^[p] (step^[t] 957) = step^[t] 957 :=
  absurd hr (by decide)
private theorem exists_958 (hr : 958 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 958 ∧ step^[p] (step^[t] 958) = step^[t] 958 :=
  absurd hr (by decide)
private theorem exists_959 (hr : 959 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 959 ∧ step^[p] (step^[t] 959) = step^[t] 959 :=
  absurd hr (by decide)
private theorem exists_960 (hr : 960 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 960 ∧ step^[p] (step^[t] 960) = step^[t] 960 :=
  absurd hr (by decide)
private theorem exists_961 (hr : 961 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 961 ∧ step^[p] (step^[t] 961) = step^[t] 961 :=
  absurd hr (by decide)
private theorem exists_962 (hr : 962 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 962 ∧ step^[p] (step^[t] 962) = step^[t] 962 :=
  absurd hr (by decide)
private theorem exists_963 (hr : 963 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 963 ∧ step^[p] (step^[t] 963) = step^[t] 963 :=
  absurd hr (by decide)
private theorem exists_964 (hr : 964 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 964 ∧ step^[p] (step^[t] 964) = step^[t] 964 :=
  absurd hr (by decide)
private theorem exists_965 (hr : 965 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 965 ∧ step^[p] (step^[t] 965) = step^[t] 965 :=
  absurd hr (by decide)
private theorem exists_966 (hr : 966 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 966 ∧ step^[p] (step^[t] 966) = step^[t] 966 :=
  absurd hr (by decide)
private theorem exists_967 (hr : 967 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 967 ∧ step^[p] (step^[t] 967) = step^[t] 967 :=
  absurd hr (by decide)
private theorem exists_968 (hr : 968 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 968 ∧ step^[p] (step^[t] 968) = step^[t] 968 :=
  absurd hr (by decide)
private theorem exists_969 (hr : 969 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 969 ∧ step^[p] (step^[t] 969) = step^[t] 969 :=
  absurd hr (by decide)
private theorem exists_970 (hr : 970 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 970 ∧ step^[p] (step^[t] 970) = step^[t] 970 :=
  absurd hr (by decide)
private theorem exists_971 (hr : 971 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 971 ∧ step^[p] (step^[t] 971) = step^[t] 971 :=
  absurd hr (by decide)
private theorem exists_972 (hr : 972 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 972 ∧ step^[p] (step^[t] 972) = step^[t] 972 :=
  absurd hr (by decide)
private theorem exists_973 (hr : 973 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 973 ∧ step^[p] (step^[t] 973) = step^[t] 973 :=
  absurd hr (by decide)
private theorem exists_974 (hr : 974 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 974 ∧ step^[p] (step^[t] 974) = step^[t] 974 :=
  absurd hr (by decide)
private theorem exists_975 (hr : 975 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 975 ∧ step^[p] (step^[t] 975) = step^[t] 975 :=
  absurd hr (by decide)
private theorem exists_976 (hr : 976 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 976 ∧ step^[p] (step^[t] 976) = step^[t] 976 :=
  absurd hr (by decide)
private theorem exists_977 (hr : 977 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 977 ∧ step^[p] (step^[t] 977) = step^[t] 977 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 977 = 16725) (by decide : step^[15] 16725 = 11415)) (step_trans (by decide : step^[15] 11415 = 1560) (by decide : step^[15] 1560 = 5341))) (step_trans (by decide : step^[15] 5341 = 18228) (by decide : step^[14] 18228 = 60))) (by decide : step^[3] 60 = 60)
private theorem exists_978 (hr : 978 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 978 ∧ step^[p] (step^[t] 978) = step^[t] 978 :=
  absurd hr (by decide)
private theorem exists_979 (hr : 979 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 979 ∧ step^[p] (step^[t] 979) = step^[t] 979 :=
  absurd hr (by decide)
private theorem exists_980 (hr : 980 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 980 ∧ step^[p] (step^[t] 980) = step^[t] 980 :=
  absurd hr (by decide)
private theorem exists_981 (hr : 981 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 981 ∧ step^[p] (step^[t] 981) = step^[t] 981 :=
  absurd hr (by decide)
private theorem exists_982 (hr : 982 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 982 ∧ step^[p] (step^[t] 982) = step^[t] 982 :=
  absurd hr (by decide)
private theorem exists_983 (hr : 983 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 983 ∧ step^[p] (step^[t] 983) = step^[t] 983 :=
  absurd hr (by decide)
private theorem exists_984 (hr : 984 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 984 ∧ step^[p] (step^[t] 984) = step^[t] 984 :=
  absurd hr (by decide)
private theorem exists_985 (hr : 985 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 985 ∧ step^[p] (step^[t] 985) = step^[t] 985 :=
  absurd hr (by decide)
private theorem exists_986 (hr : 986 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 986 ∧ step^[p] (step^[t] 986) = step^[t] 986 :=
  absurd hr (by decide)
private theorem exists_987 (hr : 987 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 987 ∧ step^[p] (step^[t] 987) = step^[t] 987 :=
  absurd hr (by decide)
private theorem exists_988 (hr : 988 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 988 ∧ step^[p] (step^[t] 988) = step^[t] 988 :=
  absurd hr (by decide)
private theorem exists_989 (hr : 989 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 989 ∧ step^[p] (step^[t] 989) = step^[t] 989 :=
  absurd hr (by decide)
private theorem exists_990 (hr : 990 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 990 ∧ step^[p] (step^[t] 990) = step^[t] 990 :=
  absurd hr (by decide)
private theorem exists_991 (hr : 991 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 991 ∧ step^[p] (step^[t] 991) = step^[t] 991 :=
  absurd hr (by decide)
private theorem exists_992 (hr : 992 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 992 ∧ step^[p] (step^[t] 992) = step^[t] 992 :=
  absurd hr (by decide)
private theorem exists_993 (hr : 993 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 993 ∧ step^[p] (step^[t] 993) = step^[t] 993 :=
  absurd hr (by decide)
private theorem exists_994 (hr : 994 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 994 ∧ step^[p] (step^[t] 994) = step^[t] 994 :=
  absurd hr (by decide)
private theorem exists_995 (hr : 995 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 995 ∧ step^[p] (step^[t] 995) = step^[t] 995 :=
  absurd hr (by decide)
private theorem exists_996 (hr : 996 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 996 ∧ step^[p] (step^[t] 996) = step^[t] 996 :=
  absurd hr (by decide)
private theorem exists_997 (hr : 997 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 997 ∧ step^[p] (step^[t] 997) = step^[t] 997 :=
  absurd hr (by decide)
private theorem exists_998 (hr : 998 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 998 ∧ step^[p] (step^[t] 998) = step^[t] 998 :=
  absurd hr (by decide)
private theorem exists_999 (hr : 999 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 999 ∧ step^[p] (step^[t] 999) = step^[t] 999 :=
  absurd hr (by decide)
private theorem exists_1000 (hr : 1000 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1000 ∧ step^[p] (step^[t] 1000) = step^[t] 1000 :=
  absurd hr (by decide)
private theorem exists_1001 (hr : 1001 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1001 ∧ step^[p] (step^[t] 1001) = step^[t] 1001 :=
  absurd hr (by decide)
private theorem exists_1002 (hr : 1002 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1002 ∧ step^[p] (step^[t] 1002) = step^[t] 1002 :=
  absurd hr (by decide)
private theorem exists_1003 (hr : 1003 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1003 ∧ step^[p] (step^[t] 1003) = step^[t] 1003 :=
  absurd hr (by decide)
private theorem exists_1004 (hr : 1004 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1004 ∧ step^[p] (step^[t] 1004) = step^[t] 1004 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1004 = 694) (by decide : step^[15] 694 = 103)) (by decide : step^[8] 103 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_1005 (hr : 1005 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1005 ∧ step^[p] (step^[t] 1005) = step^[t] 1005 :=
  absurd hr (by decide)
private theorem exists_1006 (hr : 1006 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1006 ∧ step^[p] (step^[t] 1006) = step^[t] 1006 :=
  absurd hr (by decide)
private theorem exists_1007 (hr : 1007 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1007 ∧ step^[p] (step^[t] 1007) = step^[t] 1007 :=
  absurd hr (by decide)
private theorem exists_1008 (hr : 1008 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1008 ∧ step^[p] (step^[t] 1008) = step^[t] 1008 :=
  absurd hr (by decide)
private theorem exists_1009 (hr : 1009 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1009 ∧ step^[p] (step^[t] 1009) = step^[t] 1009 :=
  absurd hr (by decide)
private theorem exists_1010 (hr : 1010 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1010 ∧ step^[p] (step^[t] 1010) = step^[t] 1010 :=
  absurd hr (by decide)
private theorem exists_1011 (hr : 1011 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1011 ∧ step^[p] (step^[t] 1011) = step^[t] 1011 :=
  absurd hr (by decide)
private theorem exists_1012 (hr : 1012 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1012 ∧ step^[p] (step^[t] 1012) = step^[t] 1012 :=
  absurd hr (by decide)
private theorem exists_1013 (hr : 1013 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1013 ∧ step^[p] (step^[t] 1013) = step^[t] 1013 :=
  absurd hr (by decide)
private theorem exists_1014 (hr : 1014 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1014 ∧ step^[p] (step^[t] 1014) = step^[t] 1014 :=
  absurd hr (by decide)
private theorem exists_1015 (hr : 1015 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1015 ∧ step^[p] (step^[t] 1015) = step^[t] 1015 :=
  absurd hr (by decide)
private theorem exists_1016 (hr : 1016 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1016 ∧ step^[p] (step^[t] 1016) = step^[t] 1016 :=
  absurd hr (by decide)
private theorem exists_1017 (hr : 1017 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1017 ∧ step^[p] (step^[t] 1017) = step^[t] 1017 :=
  absurd hr (by decide)
private theorem exists_1018 (hr : 1018 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1018 ∧ step^[p] (step^[t] 1018) = step^[t] 1018 :=
  absurd hr (by decide)
private theorem exists_1019 (hr : 1019 % 27 = 5) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1019 ∧ step^[p] (step^[t] 1019) = step^[t] 1019 :=
  absurd hr (by decide)

private theorem block_870_894 (n : ℕ) (hlo : 870 ≤ n) (hhi : n ≤ 894) (h0 : n % 27 = 5) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_870 h0
  · exact exists_871 h0
  · exact exists_872 h0
  · exact exists_873 h0
  · exact exists_874 h0
  · exact exists_875 h0
  · exact exists_876 h0
  · exact exists_877 h0
  · exact exists_878 h0
  · exact exists_879 h0
  · exact exists_880 h0
  · exact exists_881 h0
  · exact exists_882 h0
  · exact exists_883 h0
  · exact exists_884 h0
  · exact exists_885 h0
  · exact exists_886 h0
  · exact exists_887 h0
  · exact exists_888 h0
  · exact exists_889 h0
  · exact exists_890 h0
  · exact exists_891 h0
  · exact exists_892 h0
  · exact exists_893 h0
  · exact exists_894 h0
private theorem block_895_919 (n : ℕ) (hlo : 895 ≤ n) (hhi : n ≤ 919) (h0 : n % 27 = 5) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_895 h0
  · exact exists_896 h0
  · exact exists_897 h0
  · exact exists_898 h0
  · exact exists_899 h0
  · exact exists_900 h0
  · exact exists_901 h0
  · exact exists_902 h0
  · exact exists_903 h0
  · exact exists_904 h0
  · exact exists_905 h0
  · exact exists_906 h0
  · exact exists_907 h0
  · exact exists_908 h0
  · exact exists_909 h0
  · exact exists_910 h0
  · exact exists_911 h0
  · exact exists_912 h0
  · exact exists_913 h0
  · exact exists_914 h0
  · exact exists_915 h0
  · exact exists_916 h0
  · exact exists_917 h0
  · exact exists_918 h0
  · exact exists_919 h0
private theorem block_920_944 (n : ℕ) (hlo : 920 ≤ n) (hhi : n ≤ 944) (h0 : n % 27 = 5) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_920 h0
  · exact exists_921 h0
  · exact exists_922 h0
  · exact exists_923 h0
  · exact exists_924 h0
  · exact exists_925 h0
  · exact exists_926 h0
  · exact exists_927 h0
  · exact exists_928 h0
  · exact exists_929 h0
  · exact exists_930 h0
  · exact exists_931 h0
  · exact exists_932 h0
  · exact exists_933 h0
  · exact exists_934 h0
  · exact exists_935 h0
  · exact exists_936 h0
  · exact exists_937 h0
  · exact exists_938 h0
  · exact exists_939 h0
  · exact exists_940 h0
  · exact exists_941 h0
  · exact exists_942 h0
  · exact exists_943 h0
  · exact exists_944 h0
private theorem block_945_969 (n : ℕ) (hlo : 945 ≤ n) (hhi : n ≤ 969) (h0 : n % 27 = 5) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_945 h0
  · exact exists_946 h0
  · exact exists_947 h0
  · exact exists_948 h0
  · exact exists_949 h0
  · exact exists_950 h0
  · exact exists_951 h0
  · exact exists_952 h0
  · exact exists_953 h0
  · exact exists_954 h0
  · exact exists_955 h0
  · exact exists_956 h0
  · exact exists_957 h0
  · exact exists_958 h0
  · exact exists_959 h0
  · exact exists_960 h0
  · exact exists_961 h0
  · exact exists_962 h0
  · exact exists_963 h0
  · exact exists_964 h0
  · exact exists_965 h0
  · exact exists_966 h0
  · exact exists_967 h0
  · exact exists_968 h0
  · exact exists_969 h0
private theorem block_970_994 (n : ℕ) (hlo : 970 ≤ n) (hhi : n ≤ 994) (h0 : n % 27 = 5) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_970 h0
  · exact exists_971 h0
  · exact exists_972 h0
  · exact exists_973 h0
  · exact exists_974 h0
  · exact exists_975 h0
  · exact exists_976 h0
  · exact exists_977 h0
  · exact exists_978 h0
  · exact exists_979 h0
  · exact exists_980 h0
  · exact exists_981 h0
  · exact exists_982 h0
  · exact exists_983 h0
  · exact exists_984 h0
  · exact exists_985 h0
  · exact exists_986 h0
  · exact exists_987 h0
  · exact exists_988 h0
  · exact exists_989 h0
  · exact exists_990 h0
  · exact exists_991 h0
  · exact exists_992 h0
  · exact exists_993 h0
  · exact exists_994 h0
private theorem block_995_1019 (n : ℕ) (hlo : 995 ≤ n) (hhi : n ≤ 1019) (h0 : n % 27 = 5) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_995 h0
  · exact exists_996 h0
  · exact exists_997 h0
  · exact exists_998 h0
  · exact exists_999 h0
  · exact exists_1000 h0
  · exact exists_1001 h0
  · exact exists_1002 h0
  · exact exists_1003 h0
  · exact exists_1004 h0
  · exact exists_1005 h0
  · exact exists_1006 h0
  · exact exists_1007 h0
  · exact exists_1008 h0
  · exact exists_1009 h0
  · exact exists_1010 h0
  · exact exists_1011 h0
  · exact exists_1012 h0
  · exact exists_1013 h0
  · exact exists_1014 h0
  · exact exists_1015 h0
  · exact exists_1016 h0
  · exact exists_1017 h0
  · exact exists_1018 h0
  · exact exists_1019 h0

private theorem of_range (n : ℕ) (hlo : 870 ≤ n) (hN : n ≤ 1019) (h0 : n % 27 = 5) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  rcases Nat.lt_or_ge n 895 with h895 | h895
  · exact block_870_894 n hlo (Nat.lt_succ_iff.mp h895) h0
  rcases Nat.lt_or_ge n 920 with h920 | h920
  · exact block_895_919 n h895 (Nat.lt_succ_iff.mp h920) h0
  rcases Nat.lt_or_ge n 945 with h945 | h945
  · exact block_920_944 n h920 (Nat.lt_succ_iff.mp h945) h0
  rcases Nat.lt_or_ge n 970 with h970 | h970
  · exact block_945_969 n h945 (Nat.lt_succ_iff.mp h970) h0
  rcases Nat.lt_or_ge n 995 with h995 | h995
  · exact block_970_994 n h970 (Nat.lt_succ_iff.mp h995) h0
  exact block_995_1019 n h995 hN h0

def H1 : Prop := ∀ n : ℕ, 869 < n → n ≤ 1019 → n % 27 = 5 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop := ∀ n : ℕ, 1019 < n → n % 27 = 5 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 870 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1019
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a353313_R1_H3_R1_H1_R1_H2_R1
