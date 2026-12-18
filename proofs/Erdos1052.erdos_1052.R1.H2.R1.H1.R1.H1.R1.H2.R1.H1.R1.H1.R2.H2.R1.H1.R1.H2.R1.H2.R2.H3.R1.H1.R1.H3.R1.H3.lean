import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1
import Mathlib

/-! Exclude the four small continuations of the window through 1471. -/
namespace Profile267After1471Small

open Finset
open scoped BigOperators
open private SharpCheck.Inv TernarySound.Inv TernarySound.Refuted TernarySupport.tops from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch0 :
    TernarySound.Refuted 12 8 88 (2396180482948501223162516814731621322431153294548915866839285760, 1495936957260031500510882706225016405327512474593924781105183315, [131071, 48991, 24571, 16381, 9343, 7933, 4127, 1471, 127], 131071, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch1 :
    TernarySound.Refuted 12 8 88 (12110281255358342801259563236164894720, 7563169914316607412067325962694346205, [7933, 6143, 4127, 1531, 1471, 127, 73], 7933, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(2396180482948501223162516814731621322431153294548915866839285760, 1495936957260031500510882706225016405327512474593924781105183315, [131071, 48991, 24571, 16381, 9343, 7933, 4127, 1471, 127], 131071, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch0
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch2 :
    TernarySound.Refuted 12 8 88 (516614157604496887801829736124960491448430144490425294966439902060120123006983315815861069689675883549981974118441647688520826880, 322519675697203594174542786051454537270058925110618300455934230530502936858358220421092908848682154969744325181057353034031131785, [2147477503, 536866807, 4702903, 786271, 63463, 16381, 9343, 5503, 1471, 127], 2147477503, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch3 :
    TernarySound.Refuted 12 8 88 (240567901941801616098247023185096187833421022179157269982950145986777295249833413768725127324861552333161006243743006720, 150185357120923279900149336303177345681399170918633972975284868691126370723315661398615782774364251381749783658179423095, [536866807, 4702903, 1048573, 786271, 63463, 16381, 9343, 5503, 1471, 127], 536866807, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(516614157604496887801829736124960491448430144490425294966439902060120123006983315815861069689675883549981974118441647688520826880, 322519675697203594174542786051454537270058925110618300455934230530502936858358220421092908848682154969744325181057353034031131785, [2147477503, 536866807, 4702903, 786271, 63463, 16381, 9343, 5503, 1471, 127], 2147477503, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch2
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch4 :
    TernarySound.Refuted 12 8 88 (448096060991354146256415656795635218024916567721872032705270440162464458502775261473652376223753345416655011840, 279744165894993168948419149152533368823822946682255908168457262605781420052135317426349628604184224378300563585, [67108351, 4702903, 1048573, 786271, 63463, 16381, 9343, 5503, 1471, 127], 67108351, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(240567901941801616098247023185096187833421022179157269982950145986777295249833413768725127324861552333161006243743006720, 150185357120923279900149336303177345681399170918633972975284868691126370723315661398615782774364251381749783658179423095, [536866807, 4702903, 1048573, 786271, 63463, 16381, 9343, 5503, 1471, 127], 536866807, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch3
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch5 :
    TernarySound.Refuted 12 8 88 (1892616331317503826408574537459843585101490177723001186116069459554354338980475554065952265994240, 1181551612840205112166506826675450523244418528738432098687768886327071519898198461385733634872365, [1397761, 786271, 587863, 524287, 131071, 63463, 16381, 9343, 1471], 1397761, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch6 :
    TernarySound.Refuted 12 8 88 (1354033327073925193565553032247151936525309872298002940497788221138043772101742323847659520, 845317341691609017683643217027410639762032657041105094996761882987915330230417404252753965, [786271, 587863, 524287, 131071, 63463, 16381, 9343, 5503, 1471, 127], 786271, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(1892616331317503826408574537459843585101490177723001186116069459554354338980475554065952265994240, 1181551612840205112166506826675450523244418528738432098687768886327071519898198461385733634872365, [1397761, 786271, 587863, 524287, 131071, 63463, 16381, 9343, 1471], 1397761, 6),
        (448096060991354146256415656795635218024916567721872032705270440162464458502775261473652376223753345416655011840, 279744165894993168948419149152533368823822946682255908168457262605781420052135317426349628604184224378300563585, [67108351, 4702903, 1048573, 786271, 63463, 16381, 9343, 5503, 1471, 127], 67108351, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch5
    · exact branch4
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch7 :
    TernarySound.Refuted 12 8 88 (2929406751883340834580133316811895001644515734575667507305337401726855481917440, 1828821817352697041101722101999543915336349193185868448982220043296035088395205, [524287, 131071, 73483, 63463, 24571, 16381, 9343, 5503, 1471, 127], 524287, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(1354033327073925193565553032247151936525309872298002940497788221138043772101742323847659520, 845317341691609017683643217027410639762032657041105094996761882987915330230417404252753965, [786271, 587863, 524287, 131071, 63463, 16381, 9343, 5503, 1471, 127], 786271, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch6
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch8 :
    TernarySound.Refuted 12 8 88 (1235992227021546620354225317246017822869422080, 771777611713292351007014729124676208512930685, [9343, 8191, 7933, 6143, 5503, 1531, 1471, 127], 9343, 5) := by
  refine TernarySound.refuted_of_closed (fr := [(2929406751883340834580133316811895001644515734575667507305337401726855481917440, 1828821817352697041101722101999543915336349193185868448982220043296035088395205, [524287, 131071, 73483, 63463, 24571, 16381, 9343, 5503, 1471, 127], 524287, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch7
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch9 :
    TernarySound.Refuted 12 8 88 (16147041673811123735012750981553192960, 10084837421488803147227161321227765245, [7933, 6143, 5503, 1531, 1471, 127, 73], 7933, 5) := by
  refine TernarySound.refuted_of_closed (fr := [(1235992227021546620354225317246017822869422080, 771777611713292351007014729124676208512930685, [9343, 8191, 7933, 6143, 5503, 1531, 1471, 127], 9343, 5)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch8
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch10 :
    TernarySound.Refuted 12 8 88 (2933692164573241957669467838218240, 1832607199979793412180112905910915, [7933, 6143, 1531, 1471, 127, 73, 43], 7933, 5) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch11 :
    TernarySound.Refuted 12 8 88 (369762057546413153222771343360, 231010613888792816359525136255, [6143, 3967, 1531, 1471, 127, 73, 43], 6143, 5) := by
  refine TernarySound.refuted_of_closed (fr := [(2933692164573241957669467838218240, 1832607199979793412180112905910915, [7933, 6143, 1531, 1471, 127, 73, 43], 7933, 5)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch10
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch12 :
    TernarySound.Refuted 12 8 88 (331245176551995116428732661760, 206943091035329133717477913855, [5503, 3967, 1531, 1471, 127, 73], 5503, 4) := by
  refine TernarySound.refuted_of_closed (fr := [(16147041673811123735012750981553192960, 10084837421488803147227161321227765245, [7933, 6143, 5503, 1531, 1471, 127, 73], 7933, 5)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch9
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch13 :
    TernarySound.Refuted 12 8 88 (60182626553778182490685440, 37605504458537004128198785, [3967, 1531, 1471, 127, 73, 43], 3967, 4) := by
  refine TernarySound.refuted_of_closed (fr := [(369762057546413153222771343360, 231010613888792816359525136255, [6143, 3967, 1531, 1471, 127, 73, 43], 6143, 5),
        (331245176551995116428732661760, 206943091035329133717477913855, [5503, 3967, 1531, 1471, 127, 73], 5503, 4),
        (12110281255358342801259563236164894720, 7563169914316607412067325962694346205, [7933, 6143, 4127, 1531, 1471, 127, 73], 7933, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact branch11
    · exact branch12
    · exact branch1
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch14 :
    TernarySound.Refuted 12 8 88 (62609345366430528558858240, 39122237686005096051695585, [4127, 1531, 1471, 127, 73, 31], 4127, 5) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch15 :
    TernarySound.Refuted 12 8 88 (67705454873000455302021120, 42307377463688089091038865, [4463, 1531, 1471, 127, 73, 43], 4463, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch16 :
    TernarySound.Refuted 12 8 88 (83479127155240704745144320, 52166143442230686593768065, [5503, 1531, 1471, 127, 73, 31], 5503, 4) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

private theorem transfer {st : Nat × Nat × List Nat × Nat × Nat} (closed : TernarySound.Refuted 12 8 88 st) :
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False := by
  intro p prime high mod3 far T allowed balance seen
  have above : (2 : ℕ)^88 < p := lt_of_le_of_lt (by decide) far
  have normalized :
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4=12 by decide, show (9 : ℕ)^4=3^8 by decide] using balance
  have profile := BalanceProfile.extract prime high mod3 (by omega : 12 ≤ p)
    above allowed normalized
  have steps := BalanceProfile.steps (bits := 88) (by decide : 2 ≤ 8) profile
  have gap := BalanceProfile.search_gap (bits := 88) profile
    (BalanceProfile.gap (by decide : 1 ≤ 8) profile)
  apply closed T steps gap
  obtain ⟨positive, weight, unique, tops, spent⟩ := seen
  refine ⟨positive, weight, unique, ?_, spent.le⟩
  intro q
  change q ∈ st.2.2.1 ↔ q ∈ TernarySupport.tops (T.filter (· ≤ st.2.2.2.1))
  rw [← tops]
  exact List.mem_toFinset.symm

theorem group :
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ st ∈ ([
    (60182626553778182490685440,37605504458537004128198785,[3967, 1531, 1471, 127, 73, 43],3967,4),
    (62609345366430528558858240,39122237686005096051695585,[4127, 1531, 1471, 127, 73, 31],4127,5),
    (67705454873000455302021120,42307377463688089091038865,[4463, 1531, 1471, 127, 73, 43],4463,6),
    (83479127155240704745144320,52166143442230686593768065,[5503, 1531, 1471, 127, 73, 31],5503,4)] : List (Nat × Nat × List Nat × Nat × Nat)), SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False := by
  intro p prime high mod3 far T allowed balance st member seen
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact transfer branch13 p prime high mod3 far T allowed balance seen
  · exact transfer branch14 p prime high mod3 far T allowed balance seen
  · exact transfer branch15 p prime high mod3 far T allowed balance seen
  · exact transfer branch16 p prime high mod3 far T allowed balance seen

end Profile267After1471Small

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1.H3 := Profile267After1471Small.group
