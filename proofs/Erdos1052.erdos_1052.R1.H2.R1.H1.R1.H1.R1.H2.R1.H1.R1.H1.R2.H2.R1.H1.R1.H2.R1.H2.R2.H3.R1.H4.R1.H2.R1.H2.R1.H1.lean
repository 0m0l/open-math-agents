import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! Refute window `{5,11,19,31,37,43,47,61,71,73,487,563,8191}` up to `8191` by `TernarySound`. -/

namespace Erdos1052Window8191H1

open scoped BigOperators

open private TernarySound.Refuted from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch0 :
    TernarySound.Refuted 12 8 88 (56671259292260904458425069949317320762510772051819584552960, 35379599154567384329477429099485650046164949669684311446765, [781567, 524287, 144103, 131071, 16381, 487, 73], 781567, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch1 :
    TernarySound.Refuted 12 8 88 (72509697546804506400498830491163047569131249042718720, 45267519169268129705421837282645825688859623896203795, [524287, 144103, 131071, 16381, 487, 73, 71, 43], 524287, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(56671259292260904458425069949317320762510772051819584552960, 35379599154567384329477429099485650046164949669684311446765, [781567, 524287, 144103, 131071, 16381, 487, 73], 781567, 6)]) ?_ ?_
  · intro st member
    obtain rfl := List.mem_singleton.mp member
    exact branch0
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch2 :
    TernarySound.Refuted 12 8 88 (138301272481545460511205349905325026644003389440, 86341105480906697487105034613953475269956386285, [144103, 131071, 16381, 487, 73, 71, 43], 144103, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(72509697546804506400498830491163047569131249042718720, 45267519169268129705421837282645825688859623896203795, [524287, 144103, 131071, 16381, 487, 73, 71, 43], 524287, 6)]) ?_ ?_
  · intro st member
    obtain rfl := List.mem_singleton.mp member
    exact branch1
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch3 :
    TernarySound.Refuted 12 8 88 (959732363303901768939136664529263772303360, 599162442703529402490614592437030979715595, [131071, 18013, 16381, 487, 73, 71, 43], 131071, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(138301272481545460511205349905325026644003389440, 86341105480906697487105034613953475269956386285, [144103, 131071, 16381, 487, 73, 71, 43], 144103, 6)]) ?_ ?_
  · intro st member
    obtain rfl := List.mem_singleton.mp member
    exact branch2
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch4 :
    TernarySound.Refuted 12 8 88 (7322176844054426337731450382455930880, 4571281539803079266127630005394259445, [18013, 16381, 487, 73, 71, 43], 18013, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(959732363303901768939136664529263772303360, 599162442703529402490614592437030979715595, [131071, 18013, 16381, 487, 73, 71, 43], 131071, 6)]) ?_ ?_
  · intro st member
    obtain rfl := List.mem_singleton.mp member
    exact branch3
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch5 :
    TernarySound.Refuted 12 8 88 (406471457980150235246555478097920, 253776802298511034593217676422265, [16381, 9007, 487, 73, 71, 43], 16381, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(7322176844054426337731450382455930880, 4571281539803079266127630005394259445, [18013, 16381, 487, 73, 71, 43], 18013, 6)]) ?_ ?_
  · intro st member
    obtain rfl := List.mem_singleton.mp member
    exact branch4
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch6 :
    TernarySound.Refuted 12 8 88 (145947704197815819957230275720171896815684650971599606906880, 91114499583780673799421040927362992249372736997734824357735, [1163263, 524287, 262111, 131071, 18013, 15583, 73, 43], 1163263, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch7 :
    TernarySound.Refuted 12 8 88 (125463956761161541969174904166355957732453382010961920, 78326654921355423321657304433617326648722375763464345, [524287, 262111, 131071, 18013, 15583, 73, 71, 43], 524287, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(145947704197815819957230275720171896815684650971599606906880, 91114499583780673799421040927362992249372736997734824357735, [1163263, 524287, 262111, 131071, 18013, 15583, 73, 43], 1163263, 6)]) ?_ ?_
  · intro st member
    obtain rfl := List.mem_singleton.mp member
    exact branch6
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch8 :
    TernarySound.Refuted 12 8 88 (239303506395648082674360092480384746041208995840, 149396523128277877043789574095137446949328088935, [262111, 131071, 18013, 15583, 73, 71, 43], 262111, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(125463956761161541969174904166355957732453382010961920, 78326654921355423321657304433617326648722375763464345, [524287, 262111, 131071, 18013, 15583, 73, 71, 43], 524287, 6)]) ?_ ?_
  · intro st member
    obtain rfl := List.mem_singleton.mp member
    exact branch7
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch9 :
    TernarySound.Refuted 12 8 88 (302847045207824200342133648962479340430127267840, 189066731588541430432421696963012378973063204935, [331711, 131071, 18013, 15583, 8191, 43], 331711, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch10 :
    TernarySound.Refuted 12 8 88 (478665443631583223847725034208109349180706652160, 298830094583422379532554163822263570200115125895, [524287, 131071, 18013, 15583, 8191, 73, 71, 43], 524287, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch11 :
    TernarySound.Refuted 12 8 88 (912981879485289046950769489685267160760320, 569974259486545307307932799825789253214585, [131071, 18013, 15583, 8191, 73, 71, 43], 131071, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(239303506395648082674360092480384746041208995840, 149396523128277877043789574095137446949328088935, [262111, 131071, 18013, 15583, 73, 71, 43], 262111, 6),
        (302847045207824200342133648962479340430127267840, 189066731588541430432421696963012378973063204935, [331711, 131071, 18013, 15583, 8191, 43], 331711, 6),
        (478665443631583223847725034208109349180706652160, 298830094583422379532554163822263570200115125895, [524287, 131071, 18013, 15583, 8191, 73, 71, 43], 524287, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact branch8
    · exact branch9
    · exact branch10
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch12 :
    TernarySound.Refuted 12 8 88 (1003756261912140600752210132916303550218240, 626645106200377188081231090426529962813905, [144103, 15583, 8191, 73, 71, 43], 144103, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch13 :
    TernarySound.Refuted 12 8 88 (6965498958475410819631725232584130560, 4348591675401464147736210144317120135, [18013, 15583, 8191, 73, 71, 43], 18013, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(912981879485289046950769489685267160760320, 569974259486545307307932799825789253214585, [131071, 18013, 15583, 8191, 73, 71, 43], 131071, 6),
        (1003756261912140600752210132916303550218240, 626645106200377188081231090426529962813905, [144103, 15583, 8191, 73, 71, 43], 144103, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch11
    · exact branch12
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch14 :
    TernarySound.Refuted 12 8 88 (33511758952679118376864448580371247704569014292316160, 20921250881465586143530120203650350065938531139298865, [524287, 131071, 50221, 15583, 9007, 8191, 71], 524287, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch15 :
    TernarySound.Refuted 12 8 88 (63918607621534573320130250130407805832994488320, 39904195376703191464846773243758380554807826895, [131071, 50221, 15583, 9007, 8191, 71], 131071, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(33511758952679118376864448580371247704569014292316160, 20921250881465586143530120203650350065938531139298865, [524287, 131071, 50221, 15583, 9007, 8191, 71], 524287, 6)]) ?_ ?_
  · intro st member
    obtain rfl := List.mem_singleton.mp member
    exact branch14
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch16 :
    TernarySound.Refuted 12 8 88 (487660275432850443421403885882627913154560, 304447172728545532305748588503623078749745, [50221, 15583, 9007, 8191, 71], 50221, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(63918607621534573320130250130407805832994488320, 39904195376703191464846773243758380554807826895, [131071, 50221, 15583, 9007, 8191, 71], 131071, 6)]) ?_ ?_
  · intro st member
    obtain rfl := List.mem_singleton.mp member
    exact branch15
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch17 :
    TernarySound.Refuted 12 8 88 (9710092697081964944076378596683284480, 6062148757064684739566089653802653845, [25111, 15583, 9007, 8191, 71], 25111, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(487660275432850443421403885882627913154560, 304447172728545532305748588503623078749745, [50221, 15583, 9007, 8191, 71], 50221, 6)]) ?_ ?_
  · intro st member
    obtain rfl := List.mem_singleton.mp member
    exact branch16
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch18 :
    TernarySound.Refuted 12 8 88 (386671419922027912714095993815040, 241414071803778612542952875385395, [15583, 9007, 8191, 73, 71, 43], 15583, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(6965498958475410819631725232584130560, 4348591675401464147736210144317120135, [18013, 15583, 8191, 73, 71, 43], 18013, 6),
        (9710092697081964944076378596683284480, 6062148757064684739566089653802653845, [25111, 15583, 9007, 8191, 71], 25111, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch13
    · exact branch17
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch19 :
    TernarySound.Refuted 12 8 88 (446964768896009421177600438435840, 279059980453151777432856968768345, [18013, 8191, 487, 73, 71, 43], 18013, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch20 :
    TernarySound.Refuted 12 8 88 (24812077767070579614610882560, 15492143477108298308602507565, [9007, 8191, 487, 73, 71, 43], 9007, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(406471457980150235246555478097920, 253776802298511034593217676422265, [16381, 9007, 487, 73, 71, 43], 16381, 6),
        (386671419922027912714095993815040, 241414071803778612542952875385395, [15583, 9007, 8191, 73, 71, 43], 15583, 6),
        (446964768896009421177600438435840, 279059980453151777432856968768345, [18013, 8191, 487, 73, 71, 43], 18013, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact branch5
    · exact branch18
    · exact branch19
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch21 :
    TernarySound.Refuted 12 8 88 (401094332565655952087090693406720, 250419859316387651492040492364355, [15583, 9343, 8191, 563, 71, 43], 15583, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch22 :
    TernarySound.Refuted 12 8 88 (25737572674900920950146990080, 16070067337251341300907430685, [9343, 8191, 563, 487, 71, 43], 9343, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(401094332565655952087090693406720, 250419859316387651492040492364355, [15583, 9343, 8191, 563, 71, 43], 15583, 6)]) ?_ ?_
  · intro st member
    obtain rfl := List.mem_singleton.mp member
    exact branch21
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch23 :
    TernarySound.Refuted 12 8 88 (2754449130447444451000320, 1720011488520961286621795, [8191, 563, 487, 73, 71, 43], 8191, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(24812077767070579614610882560, 15492143477108298308602507565, [9007, 8191, 487, 73, 71, 43], 9007, 6),
        (25737572674900920950146990080, 16070067337251341300907430685, [9343, 8191, 563, 487, 71, 43], 9343, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch20
    · exact branch22
  · decide +kernel

theorem excluded : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro p prime high mod3 far T allowed balance W member window
  obtain rfl := Finset.mem_singleton.mp member
  have normalized :
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4 = 12 by decide, show (9 : ℕ)^4 = 3^8 by decide] using balance
  have profile := BalanceProfile.extract prime high mod3 (by omega : 12 ≤ p)
    far allowed normalized
  have steps := BalanceProfile.steps (bits := 88) (by decide : 2 ≤ 8) profile
  have gap := BalanceProfile.search_gap (bits := 88) profile
    (BalanceProfile.gap (by decide : 1 ≤ 8) profile)
  refine branch23 T steps gap ?_
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · change (2754449130447444451000320 : ℚ) / 1720011488520961286621795 =
      ∏ r ∈ T.filter (· ≤ 8191), (1 + 1/(r : ℚ))
    rw [window]
    decide +kernel
  · intro q
    change q ∈ ([8191,563,487,73,71,43] : List ℕ) ↔
      q ∈ (T.filter (· ≤ 8191)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 8191), ¬ t ∣ r+1)
    have tops :
        ([8191,563,487,73,71,43] : List ℕ).toFinset =
          (T.filter (· ≤ 8191)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 8191), ¬ t ∣ r+1) := by
      rw [window]
      decide +kernel
    rw [← tops]
    exact List.mem_toFinset.symm
  · change 6 ≤ ∑ r ∈ T.filter (· ≤ 8191), (r+1).factorization 3
    have spent : (∑ r ∈ T.filter (· ≤ 8191), (r+1).factorization 3) = 6 := by
      rw [window]
      decide +kernel
    rw [spent]

end Erdos1052Window8191H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H2_R1.H1 := Erdos1052Window8191H1.excluded
