import OMAReductions.R_oeis_a353313_R1_H3_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a353313.R1.H3.R1.H2.R1 at n = 1406 (cases in [1257, 1406]). -/

namespace OMA.R_oeis_a353313_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_1257 (hr : 1257 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1257 ∧ step^[p] (step^[t] 1257) = step^[t] 1257 :=
  absurd hr (by decide)
private theorem exists_1258 (hr : 1258 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1258 ∧ step^[p] (step^[t] 1258) = step^[t] 1258 :=
  absurd hr (by decide)
private theorem exists_1259 (hr : 1259 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1259 ∧ step^[p] (step^[t] 1259) = step^[t] 1259 :=
  absurd hr (by decide)
private theorem exists_1260 (hr : 1260 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1260 ∧ step^[p] (step^[t] 1260) = step^[t] 1260 :=
  absurd hr (by decide)
private theorem exists_1261 (hr : 1261 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1261 ∧ step^[p] (step^[t] 1261) = step^[t] 1261 :=
  absurd hr (by decide)
private theorem exists_1262 (hr : 1262 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1262 ∧ step^[p] (step^[t] 1262) = step^[t] 1262 :=
  absurd hr (by decide)
private theorem exists_1263 (hr : 1263 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1263 ∧ step^[p] (step^[t] 1263) = step^[t] 1263 :=
  absurd hr (by decide)
private theorem exists_1264 (hr : 1264 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1264 ∧ step^[p] (step^[t] 1264) = step^[t] 1264 :=
  absurd hr (by decide)
private theorem exists_1265 (hr : 1265 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1265 ∧ step^[p] (step^[t] 1265) = step^[t] 1265 :=
  absurd hr (by decide)
private theorem exists_1266 (hr : 1266 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1266 ∧ step^[p] (step^[t] 1266) = step^[t] 1266 :=
  absurd hr (by decide)
private theorem exists_1267 (hr : 1267 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1267 ∧ step^[p] (step^[t] 1267) = step^[t] 1267 :=
  absurd hr (by decide)
private theorem exists_1268 (hr : 1268 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1268 ∧ step^[p] (step^[t] 1268) = step^[t] 1268 :=
  absurd hr (by decide)
private theorem exists_1269 (hr : 1269 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1269 ∧ step^[p] (step^[t] 1269) = step^[t] 1269 :=
  absurd hr (by decide)
private theorem exists_1270 (hr : 1270 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1270 ∧ step^[p] (step^[t] 1270) = step^[t] 1270 :=
  absurd hr (by decide)
private theorem exists_1271 (hr : 1271 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1271 ∧ step^[p] (step^[t] 1271) = step^[t] 1271 :=
  absurd hr (by decide)
private theorem exists_1272 (hr : 1272 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1272 ∧ step^[p] (step^[t] 1272) = step^[t] 1272 :=
  absurd hr (by decide)
private theorem exists_1273 (hr : 1273 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1273 ∧ step^[p] (step^[t] 1273) = step^[t] 1273 :=
  absurd hr (by decide)
private theorem exists_1274 (hr : 1274 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1274 ∧ step^[p] (step^[t] 1274) = step^[t] 1274 :=
  absurd hr (by decide)
private theorem exists_1275 (hr : 1275 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1275 ∧ step^[p] (step^[t] 1275) = step^[t] 1275 :=
  absurd hr (by decide)
private theorem exists_1276 (hr : 1276 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1276 ∧ step^[p] (step^[t] 1276) = step^[t] 1276 :=
  absurd hr (by decide)
private theorem exists_1277 (hr : 1277 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1277 ∧ step^[p] (step^[t] 1277) = step^[t] 1277 :=
  absurd hr (by decide)
private theorem exists_1278 (hr : 1278 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1278 ∧ step^[p] (step^[t] 1278) = step^[t] 1278 :=
  absurd hr (by decide)
private theorem exists_1279 (hr : 1279 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1279 ∧ step^[p] (step^[t] 1279) = step^[t] 1279 :=
  absurd hr (by decide)
private theorem exists_1280 (hr : 1280 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1280 ∧ step^[p] (step^[t] 1280) = step^[t] 1280 :=
  absurd hr (by decide)
private theorem exists_1281 (hr : 1281 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1281 ∧ step^[p] (step^[t] 1281) = step^[t] 1281 :=
  absurd hr (by decide)
private theorem exists_1282 (hr : 1282 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1282 ∧ step^[p] (step^[t] 1282) = step^[t] 1282 :=
  absurd hr (by decide)
private theorem exists_1283 (hr : 1283 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1283 ∧ step^[p] (step^[t] 1283) = step^[t] 1283 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1283 = 109400) (by decide : step^[15] 109400 = 1861600)) (step_trans (by decide : step^[15] 1861600 = 1266986) (by decide : step^[15] 1266986 = 21557294))) (step_trans (step_trans (by decide : step^[15] 21557294 = 366788460) (by decide : step^[15] 366788460 = 6240751794)) (step_trans (by decide : step^[15] 6240751794 = 4247350934) (by decide : step^[15] 4247350934 = 361334460475)))) (step_trans (step_trans (step_trans (by decide : step^[15] 361334460475 = 6147954057775) (by decide : step^[15] 6147954057775 = 167367769115)) (step_trans (by decide : step^[15] 167367769115 = 22781538284) (by decide : step^[15] 22781538284 = 15504732164))) (step_trans (step_trans (by decide : step^[15] 15504732164 = 1319032523435) (by decide : step^[15] 1319032523435 = 22442784294919)) (step_trans (by decide : step^[15] 22442784294919 = 3054836377184) (by decide : step^[15] 3054836377184 = 1299418942501560))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1299418942501560 = 884362698173960) (by decide : step^[15] 884362698173960 = 24075295698428)) (step_trans (by decide : step^[15] 24075295698428 = 10240776072483434) (by decide : step^[15] 10240776072483434 = 871212514939692803))) (step_trans (step_trans (by decide : step^[15] 871212514939692803 = 118586519742694540) (by decide : step^[15] 118586519742694540 = 2017699818289733644)) (step_trans (by decide : step^[15] 2017699818289733644 = 858257870616281093184) (by decide : step^[15] 858257870616281093184 = 116823177092681972975)))) (step_trans (step_trans (step_trans (by decide : step^[15] 116823177092681972975 = 397539456766889071190) (by decide : step^[15] 397539456766889071190 = 270558674433470861994)) (step_trans (by decide : step^[15] 270558674433470861994 = 920688438155729870853) (by decide : step^[15] 920688438155729870853 = 15665127017800989163035))) (step_trans (step_trans (by decide : step^[15] 15665127017800989163035 = 10661422227714820703445) (by decide : step^[15] 10661422227714820703445 = 290239392986594856135)) (step_trans (by decide : step^[15] 290239392986594856135 = 316051286374324165) (by decide : step^[15] 316051286374324165 = 1075495974536339110)))))) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1075495974536339110 = 18299112218671841534) (by decide : step^[15] 18299112218671841534 = 2490813659332619603)) (step_trans (by decide : step^[15] 2490813659332619603 = 1695205923483936019) (by decide : step^[15] 1695205923483936019 = 144216083379406640144))) (step_trans (step_trans (by decide : step^[15] 144216083379406640144 = 12268880386255360514475) (by decide : step^[15] 12268880386255360514475 = 41749969186511908197784)) (step_trans (by decide : step^[15] 41749969186511908197784 = 28414327505016957284210) (by decide : step^[15] 28414327505016957284210 = 154706510839428382095)))) (step_trans (step_trans (step_trans (by decide : step^[15] 154706510839428382095 = 4211626069961406245) (by decide : step^[15] 4211626069961406245 = 358295241925629404098)) (step_trans (by decide : step^[15] 358295241925629404098 = 1219248606158634469319) (by decide : step^[15] 1219248606158634469319 = 4149000571791954167500))) (step_trans (step_trans (by decide : step^[15] 4149000571791954167500 = 564748014729007615945) (by decide : step^[15] 564748014729007615945 = 122994563002474600)) (step_trans (by decide : step^[15] 122994563002474600 = 669664263247951) (by decide : step^[15] 669664263247951 = 455762245220585))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 455762245220585 = 12407365037581) (by decide : step^[15] 12407365037581 = 337769766565)) (step_trans (by decide : step^[15] 337769766565 = 28735053449044) (by decide : step^[15] 28735053449044 = 2444574317911325))) (step_trans (step_trans (by decide : step^[15] 2444574317911325 = 41593405116767575) (by decide : step^[15] 41593405116767575 = 226462181039118)) (step_trans (by decide : step^[15] 226462181039118 = 1233010841433) (by decide : step^[15] 1233010841433 = 104895807555684)))) (step_trans (step_trans (step_trans (by decide : step^[15] 104895807555684 = 356951620308485) (by decide : step^[15] 356951620308485 = 1214676374679654)) (step_trans (by decide : step^[15] 1214676374679654 = 165337666088173) (by decide : step^[15] 165337666088173 = 562630186882044))) (step_trans (step_trans (by decide : step^[15] 562630186882044 = 76583330267185) (by decide : step^[15] 76583330267185 = 260606638763678)) (step_trans (by decide : step^[15] 260606638763678 = 177364499378010) (by decide : step^[15] 177364499378010 = 4828451921100))))))) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 4828451921100 = 657232649085) (by decide : step^[15] 657232649085 = 17892059909)) (step_trans (by decide : step^[15] 17892059909 = 304425883415) (by decide : step^[15] 304425883415 = 41437428200))) (step_trans (step_trans (by decide : step^[15] 41437428200 = 141008086975) (by decide : step^[15] 141008086975 = 2399193366185)) (step_trans (by decide : step^[15] 2399193366185 = 40821267286555) (by decide : step^[15] 40821267286555 = 1111290743879)))) (step_trans (step_trans (step_trans (by decide : step^[15] 1111290743879 = 30253032309) (by decide : step^[15] 30253032309 = 823588223)) (step_trans (by decide : step^[15] 823588223 = 2802601544) (by decide : step^[15] 2802601544 = 47685088060))) (step_trans (step_trans (by decide : step^[15] 47685088060 = 162268348435) (by decide : step^[15] 162268348435 = 13804638920034)) (step_trans (by decide : step^[15] 13804638920034 = 234880132252600) (by decide : step^[15] 234880132252600 = 3996386783204710))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 3996386783204710 = 543974738699409) (by decide : step^[15] 543974738699409 = 1851100333848254)) (step_trans (by decide : step^[15] 1851100333848254 = 3936961822627169659) (by decide : step^[15] 3936961822627169659 = 13397150319217154920))) (step_trans (step_trans (by decide : step^[15] 13397150319217154920 = 1139734424424322254575) (by decide : step^[15] 1139734424424322254575 = 3878420491720648833184)) (step_trans (by decide : step^[15] 3878420491720648833184 = 329948477212057521712269) (by decide : step^[15] 329948477212057521712269 = 1122786947387002799401894)))) (step_trans (step_trans (step_trans (by decide : step^[15] 1122786947387002799401894 = 152829986048082954512275) (by decide : step^[15] 152829986048082954512275 = 20802704101445637673444)) (step_trans (by decide : step^[15] 20802704101445637673444 = 2831594172861808295291) (by decide : step^[15] 2831594172861808295291 = 77085416594737415575))) (step_trans (step_trans (by decide : step^[15] 77085416594737415575 = 52463039270725120325) (by decide : step^[15] 52463039270725120325 = 1428218519719097809)) (step_trans (by decide : step^[15] 1428218519719097809 = 4860107631066190120) (by decide : step^[15] 4860107631066190120 = 661541517895833641)))))) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 661541517895833641 = 2251170206100541468) (by decide : step^[15] 2251170206100541468 = 1532108615935039540)) (step_trans (by decide : step^[15] 1532108615935039540 = 5213636900180139345) (by decide : step^[15] 5213636900180139345 = 709662733939549172))) (step_trans (step_trans (by decide : step^[15] 709662733939549172 = 60373066535036518035) (by decide : step^[15] 60373066535036518035 = 1027222365928666198299)) (step_trans (by decide : step^[15] 1027222365928666198299 = 139822056373661503874) (by decide : step^[15] 139822056373661503874 = 19032108428524041925)))) (step_trans (step_trans (step_trans (by decide : step^[15] 19032108428524041925 = 12952933200577932325) (by decide : step^[15] 12952933200577932325 = 220388717215349347535)) (step_trans (by decide : step^[15] 220388717215349347535 = 29998571550518042560) (by decide : step^[15] 29998571550518042560 = 510413093307434077450))) (step_trans (step_trans (by decide : step^[15] 510413093307434077450 = 347378574851060844754) (by decide : step^[15] 347378574851060844754 = 1182100105265819571525)) (step_trans (by decide : step^[15] 1182100105265819571525 = 32180698754229905465) (by decide : step^[15] 32180698754229905465 = 21901642840933906735))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 21901642840933906735 = 74529450524871052198) (by decide : step^[15] 74529450524871052198 = 1268087292784641835934)) (step_trans (by decide : step^[15] 1268087292784641835934 = 172607780768249706119) (by decide : step^[15] 172607780768249706119 = 4698958210726262409))) (step_trans (step_trans (by decide : step^[15] 4698958210726262409 = 79950800044602103225) (by decide : step^[15] 79950800044602103225 = 54413171099761634475)) (step_trans (by decide : step^[15] 54413171099761634475 = 37032689947820395785) (by decide : step^[15] 37032689947820395785 = 25203826519447338585)))) (step_trans (step_trans (step_trans (by decide : step^[15] 25203826519447338585 = 17153300830089561325) (by decide : step^[15] 17153300830089561325 = 58371241593120428040)) (step_trans (by decide : step^[15] 58371241593120428040 = 1589059448731019534) (by decide : step^[15] 1589059448731019534 = 216297431978810169))) (step_trans (step_trans (by decide : step^[15] 216297431978810169 = 736041988831646994) (by decide : step^[15] 736041988831646994 = 500937809910124434)) (step_trans (by decide : step^[15] 500937809910124434 = 340929856183719020) (by decide : step^[15] 340929856183719020 = 46406226297154659)))))))) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 46406226297154659 = 157916489277946794) (by decide : step^[15] 157916489277946794 = 107475309137131450)) (step_trans (by decide : step^[15] 107475309137131450 = 365729447473699353) (by decide : step^[15] 365729447473699353 = 6222732915275960475))) (step_trans (step_trans (by decide : step^[15] 6222732915275960475 = 529385932720710030450) (by decide : step^[15] 529385932720710030450 = 1801455852778780952235)) (step_trans (by decide : step^[15] 1801455852778780952235 = 245208116719869781540) (by decide : step^[15] 245208116719869781540 = 166884524015834678944)))) (step_trans (step_trans (step_trans (by decide : step^[15] 166884524015834678944 = 22715760578030585009) (by decide : step^[15] 22715760578030585009 = 15459964957249352303)) (step_trans (by decide : step^[15] 15459964957249352303 = 263044809415863881019) (by decide : step^[15] 263044809415863881019 = 7160955094215317491))) (step_trans (step_trans (by decide : step^[15] 7160955094215317491 = 121840642795905046975) (by decide : step^[15] 121840642795905046975 = 16584538840536916534)) (step_trans (by decide : step^[15] 16584538840536916534 = 451486338616922744) (by decide : step^[15] 451486338616922744 = 307274015752969034))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 307274015752969034 = 1045627660032777559) (by decide : step^[15] 1045627660032777559 = 28465464630881205)) (step_trans (by decide : step^[15] 28465464630881205 = 19373116923536559) (by decide : step^[15] 19373116923536559 = 13185017852329249))) (step_trans (step_trans (by decide : step^[15] 13185017852329249 = 224337540072133919) (by decide : step^[15] 224337540072133919 = 477126125740564426794)) (step_trans (by decide : step^[15] 477126125740564426794 = 64944804808968369269) (by decide : step^[15] 64944804808968369269 = 1105008572190518990725)))) (step_trans (step_trans (step_trans (by decide : step^[15] 1105008572190518990725 = 3760251334055631212600) (by decide : step^[15] 3760251334055631212600 = 2559163874582016843600)) (step_trans (by decide : step^[15] 2559163874582016843600 = 43543098287407898452450) (by decide : step^[15] 43543098287407898452450 = 3704337630149876209427835))) (step_trans (step_trans (by decide : step^[15] 3704337630149876209427835 = 504221989443967890483894) (by decide : step^[15] 504221989443967890483894 = 1715825067952475031898825)) (step_trans (by decide : step^[15] 1715825067952475031898825 = 233552342059550444969600) (by decide : step^[15] 233552342059550444969600 = 31790359926721907308433)))))) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 31790359926721907308433 = 4327196958756421322670) (by decide : step^[15] 4327196958756421322670 = 117800701615407158200)) (step_trans (by decide : step^[15] 117800701615407158200 = 16034635623646602909) (by decide : step^[15] 16034635623646602909 = 2182580715202542728))) (step_trans (step_trans (by decide : step^[15] 2182580715202542728 = 7427138804683810209) (by decide : step^[15] 7427138804683810209 = 40438286980041250)) (step_trans (by decide : step^[15] 40438286980041250 = 5504323727088975) (by decide : step^[15] 5504323727088975 = 29969201917534)))) (step_trans (step_trans (step_trans (by decide : step^[15] 29969201917534 = 815861410150) (by decide : step^[15] 815861410150 = 4442092535)) (step_trans (by decide : step^[15] 4442092535 = 604642728) (by decide : step^[15] 604642728 = 411509694))) (step_trans (step_trans (by decide : step^[15] 411509694 = 280066598) (by decide : step^[15] 280066598 = 190608660)) (step_trans (by decide : step^[15] 190608660 = 41515) (by decide : step^[15] 41515 = 5660))))) (by decide : step^[10] 5660 = 60)))) (by decide : step^[3] 60 = 60)
private theorem exists_1284 (hr : 1284 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1284 ∧ step^[p] (step^[t] 1284) = step^[t] 1284 :=
  absurd hr (by decide)
private theorem exists_1285 (hr : 1285 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1285 ∧ step^[p] (step^[t] 1285) = step^[t] 1285 :=
  absurd hr (by decide)
private theorem exists_1286 (hr : 1286 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1286 ∧ step^[p] (step^[t] 1286) = step^[t] 1286 :=
  absurd hr (by decide)
private theorem exists_1287 (hr : 1287 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1287 ∧ step^[p] (step^[t] 1287) = step^[t] 1287 :=
  absurd hr (by decide)
private theorem exists_1288 (hr : 1288 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1288 ∧ step^[p] (step^[t] 1288) = step^[t] 1288 :=
  absurd hr (by decide)
private theorem exists_1289 (hr : 1289 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1289 ∧ step^[p] (step^[t] 1289) = step^[t] 1289 :=
  absurd hr (by decide)
private theorem exists_1290 (hr : 1290 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1290 ∧ step^[p] (step^[t] 1290) = step^[t] 1290 :=
  absurd hr (by decide)
private theorem exists_1291 (hr : 1291 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1291 ∧ step^[p] (step^[t] 1291) = step^[t] 1291 :=
  absurd hr (by decide)
private theorem exists_1292 (hr : 1292 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1292 ∧ step^[p] (step^[t] 1292) = step^[t] 1292 :=
  absurd hr (by decide)
private theorem exists_1293 (hr : 1293 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1293 ∧ step^[p] (step^[t] 1293) = step^[t] 1293 :=
  absurd hr (by decide)
private theorem exists_1294 (hr : 1294 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1294 ∧ step^[p] (step^[t] 1294) = step^[t] 1294 :=
  absurd hr (by decide)
private theorem exists_1295 (hr : 1295 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1295 ∧ step^[p] (step^[t] 1295) = step^[t] 1295 :=
  absurd hr (by decide)
private theorem exists_1296 (hr : 1296 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1296 ∧ step^[p] (step^[t] 1296) = step^[t] 1296 :=
  absurd hr (by decide)
private theorem exists_1297 (hr : 1297 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1297 ∧ step^[p] (step^[t] 1297) = step^[t] 1297 :=
  absurd hr (by decide)
private theorem exists_1298 (hr : 1298 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1298 ∧ step^[p] (step^[t] 1298) = step^[t] 1298 :=
  absurd hr (by decide)
private theorem exists_1299 (hr : 1299 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1299 ∧ step^[p] (step^[t] 1299) = step^[t] 1299 :=
  absurd hr (by decide)
private theorem exists_1300 (hr : 1300 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1300 ∧ step^[p] (step^[t] 1300) = step^[t] 1300 :=
  absurd hr (by decide)
private theorem exists_1301 (hr : 1301 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1301 ∧ step^[p] (step^[t] 1301) = step^[t] 1301 :=
  absurd hr (by decide)
private theorem exists_1302 (hr : 1302 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1302 ∧ step^[p] (step^[t] 1302) = step^[t] 1302 :=
  absurd hr (by decide)
private theorem exists_1303 (hr : 1303 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1303 ∧ step^[p] (step^[t] 1303) = step^[t] 1303 :=
  absurd hr (by decide)
private theorem exists_1304 (hr : 1304 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1304 ∧ step^[p] (step^[t] 1304) = step^[t] 1304 :=
  absurd hr (by decide)
private theorem exists_1305 (hr : 1305 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1305 ∧ step^[p] (step^[t] 1305) = step^[t] 1305 :=
  absurd hr (by decide)
private theorem exists_1306 (hr : 1306 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1306 ∧ step^[p] (step^[t] 1306) = step^[t] 1306 :=
  absurd hr (by decide)
private theorem exists_1307 (hr : 1307 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1307 ∧ step^[p] (step^[t] 1307) = step^[t] 1307 :=
  absurd hr (by decide)
private theorem exists_1308 (hr : 1308 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1308 ∧ step^[p] (step^[t] 1308) = step^[t] 1308 :=
  absurd hr (by decide)
private theorem exists_1309 (hr : 1309 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1309 ∧ step^[p] (step^[t] 1309) = step^[t] 1309 :=
  absurd hr (by decide)
private theorem exists_1310 (hr : 1310 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1310 ∧ step^[p] (step^[t] 1310) = step^[t] 1310 :=
  mk_cycle (by omega) (by decide) (by decide : step^[7] 1310 = 75) (by decide : step^[3] 75 = 75)
private theorem exists_1311 (hr : 1311 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1311 ∧ step^[p] (step^[t] 1311) = step^[t] 1311 :=
  absurd hr (by decide)
private theorem exists_1312 (hr : 1312 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1312 ∧ step^[p] (step^[t] 1312) = step^[t] 1312 :=
  absurd hr (by decide)
private theorem exists_1313 (hr : 1313 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1313 ∧ step^[p] (step^[t] 1313) = step^[t] 1313 :=
  absurd hr (by decide)
private theorem exists_1314 (hr : 1314 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1314 ∧ step^[p] (step^[t] 1314) = step^[t] 1314 :=
  absurd hr (by decide)
private theorem exists_1315 (hr : 1315 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1315 ∧ step^[p] (step^[t] 1315) = step^[t] 1315 :=
  absurd hr (by decide)
private theorem exists_1316 (hr : 1316 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1316 ∧ step^[p] (step^[t] 1316) = step^[t] 1316 :=
  absurd hr (by decide)
private theorem exists_1317 (hr : 1317 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1317 ∧ step^[p] (step^[t] 1317) = step^[t] 1317 :=
  absurd hr (by decide)
private theorem exists_1318 (hr : 1318 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1318 ∧ step^[p] (step^[t] 1318) = step^[t] 1318 :=
  absurd hr (by decide)
private theorem exists_1319 (hr : 1319 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1319 ∧ step^[p] (step^[t] 1319) = step^[t] 1319 :=
  absurd hr (by decide)
private theorem exists_1320 (hr : 1320 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1320 ∧ step^[p] (step^[t] 1320) = step^[t] 1320 :=
  absurd hr (by decide)
private theorem exists_1321 (hr : 1321 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1321 ∧ step^[p] (step^[t] 1321) = step^[t] 1321 :=
  absurd hr (by decide)
private theorem exists_1322 (hr : 1322 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1322 ∧ step^[p] (step^[t] 1322) = step^[t] 1322 :=
  absurd hr (by decide)
private theorem exists_1323 (hr : 1323 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1323 ∧ step^[p] (step^[t] 1323) = step^[t] 1323 :=
  absurd hr (by decide)
private theorem exists_1324 (hr : 1324 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1324 ∧ step^[p] (step^[t] 1324) = step^[t] 1324 :=
  absurd hr (by decide)
private theorem exists_1325 (hr : 1325 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1325 ∧ step^[p] (step^[t] 1325) = step^[t] 1325 :=
  absurd hr (by decide)
private theorem exists_1326 (hr : 1326 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1326 ∧ step^[p] (step^[t] 1326) = step^[t] 1326 :=
  absurd hr (by decide)
private theorem exists_1327 (hr : 1327 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1327 ∧ step^[p] (step^[t] 1327) = step^[t] 1327 :=
  absurd hr (by decide)
private theorem exists_1328 (hr : 1328 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1328 ∧ step^[p] (step^[t] 1328) = step^[t] 1328 :=
  absurd hr (by decide)
private theorem exists_1329 (hr : 1329 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1329 ∧ step^[p] (step^[t] 1329) = step^[t] 1329 :=
  absurd hr (by decide)
private theorem exists_1330 (hr : 1330 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1330 ∧ step^[p] (step^[t] 1330) = step^[t] 1330 :=
  absurd hr (by decide)
private theorem exists_1331 (hr : 1331 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1331 ∧ step^[p] (step^[t] 1331) = step^[t] 1331 :=
  absurd hr (by decide)
private theorem exists_1332 (hr : 1332 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1332 ∧ step^[p] (step^[t] 1332) = step^[t] 1332 :=
  absurd hr (by decide)
private theorem exists_1333 (hr : 1333 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1333 ∧ step^[p] (step^[t] 1333) = step^[t] 1333 :=
  absurd hr (by decide)
private theorem exists_1334 (hr : 1334 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1334 ∧ step^[p] (step^[t] 1334) = step^[t] 1334 :=
  absurd hr (by decide)
private theorem exists_1335 (hr : 1335 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1335 ∧ step^[p] (step^[t] 1335) = step^[t] 1335 :=
  absurd hr (by decide)
private theorem exists_1336 (hr : 1336 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1336 ∧ step^[p] (step^[t] 1336) = step^[t] 1336 :=
  absurd hr (by decide)
private theorem exists_1337 (hr : 1337 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1337 ∧ step^[p] (step^[t] 1337) = step^[t] 1337 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1337 = 22825) (by decide : step^[15] 22825 = 3110)) (step_trans (by decide : step^[15] 3110 = 90) (by decide : step^[14] 90 = 6144))) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_1338 (hr : 1338 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1338 ∧ step^[p] (step^[t] 1338) = step^[t] 1338 :=
  absurd hr (by decide)
private theorem exists_1339 (hr : 1339 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1339 ∧ step^[p] (step^[t] 1339) = step^[t] 1339 :=
  absurd hr (by decide)
private theorem exists_1340 (hr : 1340 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1340 ∧ step^[p] (step^[t] 1340) = step^[t] 1340 :=
  absurd hr (by decide)
private theorem exists_1341 (hr : 1341 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1341 ∧ step^[p] (step^[t] 1341) = step^[t] 1341 :=
  absurd hr (by decide)
private theorem exists_1342 (hr : 1342 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1342 ∧ step^[p] (step^[t] 1342) = step^[t] 1342 :=
  absurd hr (by decide)
private theorem exists_1343 (hr : 1343 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1343 ∧ step^[p] (step^[t] 1343) = step^[t] 1343 :=
  absurd hr (by decide)
private theorem exists_1344 (hr : 1344 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1344 ∧ step^[p] (step^[t] 1344) = step^[t] 1344 :=
  absurd hr (by decide)
private theorem exists_1345 (hr : 1345 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1345 ∧ step^[p] (step^[t] 1345) = step^[t] 1345 :=
  absurd hr (by decide)
private theorem exists_1346 (hr : 1346 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1346 ∧ step^[p] (step^[t] 1346) = step^[t] 1346 :=
  absurd hr (by decide)
private theorem exists_1347 (hr : 1347 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1347 ∧ step^[p] (step^[t] 1347) = step^[t] 1347 :=
  absurd hr (by decide)
private theorem exists_1348 (hr : 1348 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1348 ∧ step^[p] (step^[t] 1348) = step^[t] 1348 :=
  absurd hr (by decide)
private theorem exists_1349 (hr : 1349 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1349 ∧ step^[p] (step^[t] 1349) = step^[t] 1349 :=
  absurd hr (by decide)
private theorem exists_1350 (hr : 1350 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1350 ∧ step^[p] (step^[t] 1350) = step^[t] 1350 :=
  absurd hr (by decide)
private theorem exists_1351 (hr : 1351 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1351 ∧ step^[p] (step^[t] 1351) = step^[t] 1351 :=
  absurd hr (by decide)
private theorem exists_1352 (hr : 1352 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1352 ∧ step^[p] (step^[t] 1352) = step^[t] 1352 :=
  absurd hr (by decide)
private theorem exists_1353 (hr : 1353 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1353 ∧ step^[p] (step^[t] 1353) = step^[t] 1353 :=
  absurd hr (by decide)
private theorem exists_1354 (hr : 1354 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1354 ∧ step^[p] (step^[t] 1354) = step^[t] 1354 :=
  absurd hr (by decide)
private theorem exists_1355 (hr : 1355 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1355 ∧ step^[p] (step^[t] 1355) = step^[t] 1355 :=
  absurd hr (by decide)
private theorem exists_1356 (hr : 1356 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1356 ∧ step^[p] (step^[t] 1356) = step^[t] 1356 :=
  absurd hr (by decide)
private theorem exists_1357 (hr : 1357 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1357 ∧ step^[p] (step^[t] 1357) = step^[t] 1357 :=
  absurd hr (by decide)
private theorem exists_1358 (hr : 1358 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1358 ∧ step^[p] (step^[t] 1358) = step^[t] 1358 :=
  absurd hr (by decide)
private theorem exists_1359 (hr : 1359 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1359 ∧ step^[p] (step^[t] 1359) = step^[t] 1359 :=
  absurd hr (by decide)
private theorem exists_1360 (hr : 1360 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1360 ∧ step^[p] (step^[t] 1360) = step^[t] 1360 :=
  absurd hr (by decide)
private theorem exists_1361 (hr : 1361 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1361 ∧ step^[p] (step^[t] 1361) = step^[t] 1361 :=
  absurd hr (by decide)
private theorem exists_1362 (hr : 1362 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1362 ∧ step^[p] (step^[t] 1362) = step^[t] 1362 :=
  absurd hr (by decide)
private theorem exists_1363 (hr : 1363 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1363 ∧ step^[p] (step^[t] 1363) = step^[t] 1363 :=
  absurd hr (by decide)
private theorem exists_1364 (hr : 1364 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1364 ∧ step^[p] (step^[t] 1364) = step^[t] 1364 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1364 = 4659) (by decide : step^[15] 4659 = 3225)) (step_trans (by decide : step^[15] 3225 = 99) (by decide : step^[5] 99 = 60))) (by decide : step^[3] 60 = 60)
private theorem exists_1365 (hr : 1365 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1365 ∧ step^[p] (step^[t] 1365) = step^[t] 1365 :=
  absurd hr (by decide)
private theorem exists_1366 (hr : 1366 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1366 ∧ step^[p] (step^[t] 1366) = step^[t] 1366 :=
  absurd hr (by decide)
private theorem exists_1367 (hr : 1367 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1367 ∧ step^[p] (step^[t] 1367) = step^[t] 1367 :=
  absurd hr (by decide)
private theorem exists_1368 (hr : 1368 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1368 ∧ step^[p] (step^[t] 1368) = step^[t] 1368 :=
  absurd hr (by decide)
private theorem exists_1369 (hr : 1369 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1369 ∧ step^[p] (step^[t] 1369) = step^[t] 1369 :=
  absurd hr (by decide)
private theorem exists_1370 (hr : 1370 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1370 ∧ step^[p] (step^[t] 1370) = step^[t] 1370 :=
  absurd hr (by decide)
private theorem exists_1371 (hr : 1371 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1371 ∧ step^[p] (step^[t] 1371) = step^[t] 1371 :=
  absurd hr (by decide)
private theorem exists_1372 (hr : 1372 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1372 ∧ step^[p] (step^[t] 1372) = step^[t] 1372 :=
  absurd hr (by decide)
private theorem exists_1373 (hr : 1373 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1373 ∧ step^[p] (step^[t] 1373) = step^[t] 1373 :=
  absurd hr (by decide)
private theorem exists_1374 (hr : 1374 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1374 ∧ step^[p] (step^[t] 1374) = step^[t] 1374 :=
  absurd hr (by decide)
private theorem exists_1375 (hr : 1375 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1375 ∧ step^[p] (step^[t] 1375) = step^[t] 1375 :=
  absurd hr (by decide)
private theorem exists_1376 (hr : 1376 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1376 ∧ step^[p] (step^[t] 1376) = step^[t] 1376 :=
  absurd hr (by decide)
private theorem exists_1377 (hr : 1377 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1377 ∧ step^[p] (step^[t] 1377) = step^[t] 1377 :=
  absurd hr (by decide)
private theorem exists_1378 (hr : 1378 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1378 ∧ step^[p] (step^[t] 1378) = step^[t] 1378 :=
  absurd hr (by decide)
private theorem exists_1379 (hr : 1379 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1379 ∧ step^[p] (step^[t] 1379) = step^[t] 1379 :=
  absurd hr (by decide)
private theorem exists_1380 (hr : 1380 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1380 ∧ step^[p] (step^[t] 1380) = step^[t] 1380 :=
  absurd hr (by decide)
private theorem exists_1381 (hr : 1381 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1381 ∧ step^[p] (step^[t] 1381) = step^[t] 1381 :=
  absurd hr (by decide)
private theorem exists_1382 (hr : 1382 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1382 ∧ step^[p] (step^[t] 1382) = step^[t] 1382 :=
  absurd hr (by decide)
private theorem exists_1383 (hr : 1383 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1383 ∧ step^[p] (step^[t] 1383) = step^[t] 1383 :=
  absurd hr (by decide)
private theorem exists_1384 (hr : 1384 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1384 ∧ step^[p] (step^[t] 1384) = step^[t] 1384 :=
  absurd hr (by decide)
private theorem exists_1385 (hr : 1385 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1385 ∧ step^[p] (step^[t] 1385) = step^[t] 1385 :=
  absurd hr (by decide)
private theorem exists_1386 (hr : 1386 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1386 ∧ step^[p] (step^[t] 1386) = step^[t] 1386 :=
  absurd hr (by decide)
private theorem exists_1387 (hr : 1387 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1387 ∧ step^[p] (step^[t] 1387) = step^[t] 1387 :=
  absurd hr (by decide)
private theorem exists_1388 (hr : 1388 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1388 ∧ step^[p] (step^[t] 1388) = step^[t] 1388 :=
  absurd hr (by decide)
private theorem exists_1389 (hr : 1389 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1389 ∧ step^[p] (step^[t] 1389) = step^[t] 1389 :=
  absurd hr (by decide)
private theorem exists_1390 (hr : 1390 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1390 ∧ step^[p] (step^[t] 1390) = step^[t] 1390 :=
  absurd hr (by decide)
private theorem exists_1391 (hr : 1391 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1391 ∧ step^[p] (step^[t] 1391) = step^[t] 1391 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1391 = 959) (by decide : step^[15] 959 = 3284)) (step_trans (by decide : step^[15] 3284 = 451) (by decide : step^[15] 451 = 311))) (step_trans (step_trans (by decide : step^[15] 311 = 5341) (by decide : step^[15] 5341 = 18228)) (by decide : step^[14] 18228 = 60))) (by decide : step^[3] 60 = 60)
private theorem exists_1392 (hr : 1392 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1392 ∧ step^[p] (step^[t] 1392) = step^[t] 1392 :=
  absurd hr (by decide)
private theorem exists_1393 (hr : 1393 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1393 ∧ step^[p] (step^[t] 1393) = step^[t] 1393 :=
  absurd hr (by decide)
private theorem exists_1394 (hr : 1394 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1394 ∧ step^[p] (step^[t] 1394) = step^[t] 1394 :=
  absurd hr (by decide)
private theorem exists_1395 (hr : 1395 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1395 ∧ step^[p] (step^[t] 1395) = step^[t] 1395 :=
  absurd hr (by decide)
private theorem exists_1396 (hr : 1396 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1396 ∧ step^[p] (step^[t] 1396) = step^[t] 1396 :=
  absurd hr (by decide)
private theorem exists_1397 (hr : 1397 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1397 ∧ step^[p] (step^[t] 1397) = step^[t] 1397 :=
  absurd hr (by decide)
private theorem exists_1398 (hr : 1398 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1398 ∧ step^[p] (step^[t] 1398) = step^[t] 1398 :=
  absurd hr (by decide)
private theorem exists_1399 (hr : 1399 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1399 ∧ step^[p] (step^[t] 1399) = step^[t] 1399 :=
  absurd hr (by decide)
private theorem exists_1400 (hr : 1400 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1400 ∧ step^[p] (step^[t] 1400) = step^[t] 1400 :=
  absurd hr (by decide)
private theorem exists_1401 (hr : 1401 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1401 ∧ step^[p] (step^[t] 1401) = step^[t] 1401 :=
  absurd hr (by decide)
private theorem exists_1402 (hr : 1402 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1402 ∧ step^[p] (step^[t] 1402) = step^[t] 1402 :=
  absurd hr (by decide)
private theorem exists_1403 (hr : 1403 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1403 ∧ step^[p] (step^[t] 1403) = step^[t] 1403 :=
  absurd hr (by decide)
private theorem exists_1404 (hr : 1404 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1404 ∧ step^[p] (step^[t] 1404) = step^[t] 1404 :=
  absurd hr (by decide)
private theorem exists_1405 (hr : 1405 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1405 ∧ step^[p] (step^[t] 1405) = step^[t] 1405 :=
  absurd hr (by decide)
private theorem exists_1406 (hr : 1406 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1406 ∧ step^[p] (step^[t] 1406) = step^[t] 1406 :=
  absurd hr (by decide)

private theorem block_1257_1281 (n : ℕ) (hlo : 1257 ≤ n) (hhi : n ≤ 1281) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1257 h0
  · exact exists_1258 h0
  · exact exists_1259 h0
  · exact exists_1260 h0
  · exact exists_1261 h0
  · exact exists_1262 h0
  · exact exists_1263 h0
  · exact exists_1264 h0
  · exact exists_1265 h0
  · exact exists_1266 h0
  · exact exists_1267 h0
  · exact exists_1268 h0
  · exact exists_1269 h0
  · exact exists_1270 h0
  · exact exists_1271 h0
  · exact exists_1272 h0
  · exact exists_1273 h0
  · exact exists_1274 h0
  · exact exists_1275 h0
  · exact exists_1276 h0
  · exact exists_1277 h0
  · exact exists_1278 h0
  · exact exists_1279 h0
  · exact exists_1280 h0
  · exact exists_1281 h0
private theorem block_1282_1306 (n : ℕ) (hlo : 1282 ≤ n) (hhi : n ≤ 1306) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1282 h0
  · exact exists_1283 h0
  · exact exists_1284 h0
  · exact exists_1285 h0
  · exact exists_1286 h0
  · exact exists_1287 h0
  · exact exists_1288 h0
  · exact exists_1289 h0
  · exact exists_1290 h0
  · exact exists_1291 h0
  · exact exists_1292 h0
  · exact exists_1293 h0
  · exact exists_1294 h0
  · exact exists_1295 h0
  · exact exists_1296 h0
  · exact exists_1297 h0
  · exact exists_1298 h0
  · exact exists_1299 h0
  · exact exists_1300 h0
  · exact exists_1301 h0
  · exact exists_1302 h0
  · exact exists_1303 h0
  · exact exists_1304 h0
  · exact exists_1305 h0
  · exact exists_1306 h0
private theorem block_1307_1331 (n : ℕ) (hlo : 1307 ≤ n) (hhi : n ≤ 1331) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1307 h0
  · exact exists_1308 h0
  · exact exists_1309 h0
  · exact exists_1310 h0
  · exact exists_1311 h0
  · exact exists_1312 h0
  · exact exists_1313 h0
  · exact exists_1314 h0
  · exact exists_1315 h0
  · exact exists_1316 h0
  · exact exists_1317 h0
  · exact exists_1318 h0
  · exact exists_1319 h0
  · exact exists_1320 h0
  · exact exists_1321 h0
  · exact exists_1322 h0
  · exact exists_1323 h0
  · exact exists_1324 h0
  · exact exists_1325 h0
  · exact exists_1326 h0
  · exact exists_1327 h0
  · exact exists_1328 h0
  · exact exists_1329 h0
  · exact exists_1330 h0
  · exact exists_1331 h0
private theorem block_1332_1356 (n : ℕ) (hlo : 1332 ≤ n) (hhi : n ≤ 1356) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1332 h0
  · exact exists_1333 h0
  · exact exists_1334 h0
  · exact exists_1335 h0
  · exact exists_1336 h0
  · exact exists_1337 h0
  · exact exists_1338 h0
  · exact exists_1339 h0
  · exact exists_1340 h0
  · exact exists_1341 h0
  · exact exists_1342 h0
  · exact exists_1343 h0
  · exact exists_1344 h0
  · exact exists_1345 h0
  · exact exists_1346 h0
  · exact exists_1347 h0
  · exact exists_1348 h0
  · exact exists_1349 h0
  · exact exists_1350 h0
  · exact exists_1351 h0
  · exact exists_1352 h0
  · exact exists_1353 h0
  · exact exists_1354 h0
  · exact exists_1355 h0
  · exact exists_1356 h0
private theorem block_1357_1381 (n : ℕ) (hlo : 1357 ≤ n) (hhi : n ≤ 1381) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1357 h0
  · exact exists_1358 h0
  · exact exists_1359 h0
  · exact exists_1360 h0
  · exact exists_1361 h0
  · exact exists_1362 h0
  · exact exists_1363 h0
  · exact exists_1364 h0
  · exact exists_1365 h0
  · exact exists_1366 h0
  · exact exists_1367 h0
  · exact exists_1368 h0
  · exact exists_1369 h0
  · exact exists_1370 h0
  · exact exists_1371 h0
  · exact exists_1372 h0
  · exact exists_1373 h0
  · exact exists_1374 h0
  · exact exists_1375 h0
  · exact exists_1376 h0
  · exact exists_1377 h0
  · exact exists_1378 h0
  · exact exists_1379 h0
  · exact exists_1380 h0
  · exact exists_1381 h0
private theorem block_1382_1406 (n : ℕ) (hlo : 1382 ≤ n) (hhi : n ≤ 1406) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1382 h0
  · exact exists_1383 h0
  · exact exists_1384 h0
  · exact exists_1385 h0
  · exact exists_1386 h0
  · exact exists_1387 h0
  · exact exists_1388 h0
  · exact exists_1389 h0
  · exact exists_1390 h0
  · exact exists_1391 h0
  · exact exists_1392 h0
  · exact exists_1393 h0
  · exact exists_1394 h0
  · exact exists_1395 h0
  · exact exists_1396 h0
  · exact exists_1397 h0
  · exact exists_1398 h0
  · exact exists_1399 h0
  · exact exists_1400 h0
  · exact exists_1401 h0
  · exact exists_1402 h0
  · exact exists_1403 h0
  · exact exists_1404 h0
  · exact exists_1405 h0
  · exact exists_1406 h0

private theorem of_range (n : ℕ) (hlo : 1257 ≤ n) (hN : n ≤ 1406) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  rcases Nat.lt_or_ge n 1282 with h1282 | h1282
  · exact block_1257_1281 n hlo (Nat.lt_succ_iff.mp h1282) h0
  rcases Nat.lt_or_ge n 1307 with h1307 | h1307
  · exact block_1282_1306 n h1282 (Nat.lt_succ_iff.mp h1307) h0
  rcases Nat.lt_or_ge n 1332 with h1332 | h1332
  · exact block_1307_1331 n h1307 (Nat.lt_succ_iff.mp h1332) h0
  rcases Nat.lt_or_ge n 1357 with h1357 | h1357
  · exact block_1332_1356 n h1332 (Nat.lt_succ_iff.mp h1357) h0
  rcases Nat.lt_or_ge n 1382 with h1382 | h1382
  · exact block_1357_1381 n h1357 (Nat.lt_succ_iff.mp h1382) h0
  exact block_1382_1406 n h1382 hN h0

def H1 : Prop := ∀ n : ℕ, 1256 < n → n ≤ 1406 → n % 27 = 14 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop := ∀ n : ℕ, 1406 < n → n % 27 = 14 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1257 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1406
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a353313_R1_H3_R1_H2_R1_H2_R1
