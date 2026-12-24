import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-! Exclude block 20 of the accepted local H3. -/

namespace PublicH4Block20

open scoped BigOperators

open private TernarySound.Refuted from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch0 :
    TernarySound.Refuted 12 8 88 (9179373880286761598236753920, 5732653988847907083644935385, [6007, 3407, 487, 73, 43], 6007, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch1 :
    TernarySound.Refuted 12 8 88 (10050493543151556508330054431187518074788241090175233837843982023898106429440, 6274473895638233141061764763883273494432689881856621364422461756109615165015, [36400327, 33548287, 1048573, 131071, 6143, 6007, 5503, 71], 36400327, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch2 :
    TernarySound.Refuted 12 8 88 (207086692839979727621228780802755797298058446631411362149507667066880, 129283210378358213154493068694159161972756343884039050089942223567345, [25161727, 1048573, 131071, 16381, 9343, 6007, 5503, 487, 71], 25161727, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch3 :
    TernarySound.Refuted 12 8 88 (153182798675706964400270809045697923314728566090368424158776304599040, 95631279753869443730176240293903880947402554836603226685212246904155, [16777183, 1163263, 131071, 16381, 9343, 6143, 6007, 5503, 487], 16777183, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch4 :
    TernarySound.Refuted 12 8 88 (8230225397873298988894116525015920897724450666957824285736960, 5138089701806168279088834748670437524926502218390615639774735, [1048573, 131071, 16381, 9343, 6143, 6007, 5503, 487, 71], 1048573, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(207086692839979727621228780802755797298058446631411362149507667066880, 129283210378358213154493068694159161972756343884039050089942223567345, [25161727, 1048573, 131071, 16381, 9343, 6007, 5503, 487, 71], 25161727, 6),
        (10050493543151556508330054431187518074788241090175233837843982023898106429440, 6274473895638233141061764763883273494432689881856621364422461756109615165015, [36400327, 33548287, 1048573, 131071, 6143, 6007, 5503, 71], 36400327, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch2
    · exact branch1
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch5 :
    TernarySound.Refuted 12 8 88 (114217539534838830094351637155557914852720640, 71306202653822370959334975137257394567319035, [16381, 9343, 6143, 6007, 5503, 487, 71], 16381, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(8230225397873298988894116525015920897724450666957824285736960, 5138089701806168279088834748670437524926502218390615639774735, [1048573, 131071, 16381, 9343, 6143, 6007, 5503, 487, 71], 1048573, 6),
        (153182798675706964400270809045697923314728566090368424158776304599040, 95631279753869443730176240293903880947402554836603226685212246904155, [16777183, 1163263, 131071, 16381, 9343, 6143, 6007, 5503, 487], 16777183, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch4
    · exact branch3
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch6 :
    TernarySound.Refuted 12 8 88 (190492951210501747451880983886153097716695040, 118930167607247565734701585953535478919247835, [16381, 15583, 6143, 6007, 5503, 73, 71], 16381, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch7 :
    TernarySound.Refuted 12 8 88 (14824904294923220609358888960, 9259405606290000786996794665, [6007, 5503, 487, 73, 71], 6007, 5) := by
  refine TernarySound.refuted_of_closed (fr := [(114217539534838830094351637155557914852720640, 71306202653822370959334975137257394567319035, [16381, 9343, 6143, 6007, 5503, 487, 71], 16381, 6),
        (190492951210501747451880983886153097716695040, 118930167607247565734701585953535478919247835, [16381, 15583, 6143, 6007, 5503, 73, 71], 16381, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact branch5
    · exact branch6
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch8 :
    TernarySound.Refuted 12 8 88 (140564074089698199928629717331386097103340745052952754913280, 87753906209246369913806205566209537128557659615964561856695, [262111, 131071, 24571, 15583, 12553, 6007, 71], 262111, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch9 :
    TernarySound.Refuted 12 8 88 (103892929298821930030387093831680, 64880806518219440947899374982605, [6277, 6143, 6007, 487, 71], 6277, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(140564074089698199928629717331386097103340745052952754913280, 87753906209246369913806205566209537128557659615964561856695, [262111, 131071, 24571, 15583, 12553, 6007, 71], 262111, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch8
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch10 :
    TernarySound.Refuted 12 8 88 (2693478251257852581642240, 1682610504504815698164055, [6007, 487, 73, 71, 43], 6007, 5) := by
  refine TernarySound.refuted_of_closed (fr := [(103892929298821930030387093831680, 64880806518219440947899374982605, [6277, 6143, 6007, 487, 71], 6277, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch9
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch11 :
    TernarySound.Refuted 12 8 88 (1527858502045066843914240, 954328947702331793515055, [3407, 751, 487, 73, 43], 3407, 6) := by
  refine TernarySound.refuted_of_closed (fr := [(9179373880286761598236753920, 5732653988847907083644935385, [6007, 3407, 487, 73, 43], 6007, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch0
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch12 :
    TernarySound.Refuted 12 8 88 (2467527346025835654021120, 1541435925801564972032095, [5503, 751, 487, 73, 71], 5503, 5) := by
  refine TernarySound.refuted_of_closed (fr := [(14824904294923220609358888960, 9259405606290000786996794665, [6007, 5503, 487, 73, 71], 6007, 5)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    exact branch7
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch13 :
    TernarySound.Refuted 12 8 88 (2619954543999815327416320, 1636672744768043636486195, [5843, 751, 73, 71, 43], 5843, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch14 :
    TernarySound.Refuted 12 8 88 (925322754759688370257920, 577863404493663190496495, [2063, 751, 487, 73, 71], 2063, 6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem branch15 :
    TernarySound.Refuted 12 8 88 (448315288158763745280, 280108291077878424865, [751, 487, 73, 71, 43], 751, 5) := by
  refine TernarySound.refuted_of_closed (fr := [(2693478251257852581642240, 1682610504504815698164055, [6007, 487, 73, 71, 43], 6007, 5),
        (1527858502045066843914240, 954328947702331793515055, [3407, 751, 487, 73, 43], 3407, 6),
        (2467527346025835654021120, 1541435925801564972032095, [5503, 751, 487, 73, 71], 5503, 5),
        (2619954543999815327416320, 1636672744768043636486195, [5843, 751, 73, 71, 43], 5843, 6),
        (925322754759688370257920, 577863404493663190496495, [2063, 751, 487, 73, 71], 2063, 6)]) ?_ ?_
  · intro st member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact branch10
    · exact branch11
    · exact branch12
    · exact branch13
    · exact branch14
  · decide +kernel


theorem excluded :
    ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p →
      ∀ T : Finset ℕ,
      (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
      T.filter (· ≤ 751) = ({5,11,19,31,37,43,47,61,71,73,487,751} : Finset ℕ) → False := by
  intro p prime high mod3 far T allowed balance window
  have normalized :
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4 = 12 by decide, show (9 : ℕ)^4 = 3^8 by decide] using balance
  have profile := BalanceProfile.extract prime high mod3 (by omega : 12 ≤ p)
    far allowed normalized
  have steps := BalanceProfile.steps (bits := 88) (by decide : 2 ≤ 8) profile
  have gap := BalanceProfile.search_gap (bits := 88) profile
    (BalanceProfile.gap (by decide : 1 ≤ 8) profile)
  refine branch15 T steps gap ?_
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · change (448315288158763745280 : ℚ) / 280108291077878424865 =
      ∏ r ∈ T.filter (· ≤ 751), (1 + 1/(r : ℚ))
    rw [window]
    decide +kernel
  · intro q
    change q ∈ ([751,487,73,71,43] : List ℕ) ↔
      q ∈ (T.filter (· ≤ 751)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 751), ¬ t ∣ r+1)
    have tops :
        ([751,487,73,71,43] : List ℕ).toFinset =
          (T.filter (· ≤ 751)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 751), ¬ t ∣ r+1) := by
      rw [window]
      decide +kernel
    rw [← tops]
    exact List.mem_toFinset.symm
  · change 5 ≤ ∑ r ∈ T.filter (· ≤ 751), (r+1).factorization 3
    have spent : (∑ r ∈ T.filter (· ≤ 751), (r+1).factorization 3) = 5 := by
      rw [window]
      decide +kernel
    rw [spent]

end PublicH4Block20

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1.H1 := PublicH4Block20.excluded
