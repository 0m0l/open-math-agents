import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Leaf certificates for the profile-267 continuation. -/
namespace Profile267Leaf

open private Profile267Arm367.Covers Profile267Arm367.table from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block0 : Profile267Arm367.Covers (5613643239427254523058183786215796920811520,3504581256521955073552250719242103186333235,[131071, 16381, 7933, 2063, 761, 367, 73],131071,5) := by
  refine Profile267Arm367.of_check (st := (5613643239427254523058183786215796920811520,3504581256521955073552250719242103186333235,[131071, 16381, 7933, 2063, 761, 367, 73],131071,5)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block1 : Profile267Arm367.Covers (5228750949978614337739217971445760,3265374409816221894629296452294305,[7933, 6143, 5503, 761, 367, 73],7933,5) := by
  refine Profile267Arm367.of_check (st := (5228750949978614337739217971445760,3265374409816221894629296452294305,[7933, 6143, 5503, 761, 367, 73],7933,5)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block2 : Profile267Arm367.Covers (19488397449029631344640,12176304564462522629365,[3967, 761, 367, 73, 43],3967,4) := by
  refine Profile267Arm367.of_check (st := (19488397449029631344640,12176304564462522629365,[3967, 761, 367, 73, 43],3967,4)) (frontier := [(5228750949978614337739217971445760,3265374409816221894629296452294305,[7933, 6143, 5503, 761, 367, 73],7933,5)]) ?_ (by decide +kernel)
  intro s mem
  obtain rfl := List.mem_singleton.mp mem
  exact block1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block3 : Profile267Arm367.Covers (7308149043386111754240,4564195837498303793765,[1487, 761, 367, 73, 43],1487,5) := by
  refine Profile267Arm367.of_check (st := (7308149043386111754240,4564195837498303793765,[1487, 761, 367, 73, 43],1487,5)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block4 : Profile267Arm367.Covers (4872099362257407836160,3041774092105460026645,[991, 761, 367, 73, 43],991,4) := by
  refine Profile267Arm367.of_check (st := (4872099362257407836160,3041774092105460026645,[991, 761, 367, 73, 43],991,4)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block5 : Profile267Arm367.Covers (4911390486146580480,3069398680227507595,[761, 367, 73, 43, 31],761,4) := by
  refine Profile267Arm367.of_check (st := (4911390486146580480,3069398680227507595,[761, 367, 73, 43, 31],761,4)) (frontier := [(19488397449029631344640,12176304564462522629365,[3967, 761, 367, 73, 43],3967,4),
    (7308149043386111754240,4564195837498303793765,[1487, 761, 367, 73, 43],1487,5),
    (4872099362257407836160,3041774092105460026645,[991, 761, 367, 73, 43],991,4),
    (5613643239427254523058183786215796920811520,3504581256521955073552250719242103186333235,[131071, 16381, 7933, 2063, 761, 367, 73],131071,5)]) ?_ (by decide +kernel)
  intro s mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact block2
  · exact block3
  · exact block4
  · exact block0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block6 : Profile267Arm367.Covers (18757220730794570840006324653507215360,11711197057249048666980420272153182235,[9343, 8191, 6091, 3967, 1031, 367],9343,5) := by
  refine Profile267Arm367.of_check (st := (18757220730794570840006324653507215360,11711197057249048666980420272153182235,[9343, 8191, 6091, 3967, 1031, 367],9343,5)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block7 : Profile267Arm367.Covers (1944186449418317782318561760378880,1213991003002458744692395552217135,[7933, 6091, 1031, 367, 73],7933,5) := by
  refine Profile267Arm367.of_check (st := (1944186449418317782318561760378880,1213991003002458744692395552217135,[7933, 6091, 1031, 367, 73],7933,5)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block8 : Profile267Arm367.Covers (40224052334797159095336960,25124036424544534882290545,[3967, 1523, 1031, 367, 73],3967,5) := by
  refine Profile267Arm367.of_check (st := (40224052334797159095336960,25124036424544534882290545,[3967, 1523, 1031, 367, 73],3967,5)) (frontier := [(1944186449418317782318561760378880,1213991003002458744692395552217135,[7933, 6091, 1031, 367, 73],7933,5),
    (18757220730794570840006324653507215360,11711197057249048666980420272153182235,[9343, 8191, 6091, 3967, 1031, 367],9343,5)]) ?_ (by decide +kernel)
  intro s mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact block7
  · exact block6

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block9 : Profile267Arm367.Covers (7662697295173449154560,4786329954337790985995,[1151, 1031, 367, 127, 73, 31],1151,6) := by
  refine Profile267Arm367.of_check (st := (7662697295173449154560,4786329954337790985995,[1151, 1031, 367, 127, 73, 31],1151,6)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block10 : Profile267Arm367.Covers (6651646957615841280,4158410038521104245,[1031, 367, 127, 73, 31],1031,4) := by
  refine Profile267Arm367.of_check (st := (6651646957615841280,4158410038521104245,[1031, 367, 127, 73, 31],1031,4)) (frontier := [(7662697295173449154560,4786329954337790985995,[1151, 1031, 367, 127, 73, 31],1151,6),
    (40224052334797159095336960,25124036424544534882290545,[3967, 1523, 1031, 367, 73],3967,5)]) ?_ (by decide +kernel)
  intro s mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact block9
  · exact block8

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block11 : Profile267Arm367.Covers (44901267722564270618050560,28048269568041473956853945,[3967, 1523, 1151, 367, 73, 43],3967,6) := by
  refine Profile267Arm367.of_check (st := (44901267722564270618050560,28048269568041473956853945,[3967, 1523, 1151, 367, 73, 43],3967,6)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block12 : Profile267Arm367.Covers (7425094278268846080,4642415086651591645,[1151, 367, 127, 73, 43, 31],1151,5) := by
  refine Profile267Arm367.of_check (st := (7425094278268846080,4642415086651591645,[1151, 367, 127, 73, 43, 31],1151,5)) (frontier := [(44901267722564270618050560,28048269568041473956853945,[3967, 1523, 1151, 367, 73, 43],3967,6)]) ?_ (by decide +kernel)
  intro s mem
  obtain rfl := List.mem_singleton.mp mem
  exact block11

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block13 : Profile267Arm367.Covers (3596530041036472320,2246590098405679015,[557, 367, 127, 73, 43],557,5) := by
  refine Profile267Arm367.of_check (st := (3596530041036472320,2246590098405679015,[557, 367, 127, 73, 43],557,5)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block14 : Profile267Arm367.Covers (5568820708701634560,3480802971138421885,[863, 367, 127, 73, 43, 31],863,6) := by
  refine Profile267Arm367.of_check (st := (5568820708701634560,3480802971138421885,[863, 367, 127, 73, 43, 31],863,6)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block15 : Profile267Arm367.Covers (2784410354350817280,1738384797868667245,[431, 367, 127, 73, 43, 31],431,6) := by
  refine Profile267Arm367.of_check (st := (2784410354350817280,1738384797868667245,[431, 367, 127, 73, 43, 31],431,6)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block16 : Profile267Arm367.Covers (4988735218211880960,3117799185040556335,[773, 367, 127, 73, 31],773,5) := by
  refine Profile267Arm367.of_check (st := (4988735218211880960,3117799185040556335,[773, 367, 127, 73, 31],773,5)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block17 : Profile267Arm367.Covers (9590746776097259520,5997629221416956365,[1487, 367, 127, 73, 43],1487,4) := by
  refine Profile267Arm367.of_check (st := (9590746776097259520,5997629221416956365,[1487, 367, 127, 73, 43],1487,4)) (frontier := []) ?_ (by decide +kernel)
  simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block18 : Profile267Arm367.Covers (9822780972293160960,6142830735856102585,[1523, 367, 73, 43, 31],1523,4) := by
  refine Profile267Arm367.of_check (st := (9822780972293160960,6142830735856102585,[1523, 367, 73, 43, 31],1523,4)) (frontier := []) ?_ (by decide +kernel)
  simp

theorem solved : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro p prime high mod3 far T allowed balance st member inv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block5 p prime high mod3 far T allowed balance inv
  · exact block10 p prime high mod3 far T allowed balance inv
  · exact block12 p prime high mod3 far T allowed balance inv
  · exact block13 p prime high mod3 far T allowed balance inv
  · exact block14 p prime high mod3 far T allowed balance inv
  · exact block15 p prime high mod3 far T allowed balance inv
  · exact block16 p prime high mod3 far T allowed balance inv
  · exact block17 p prime high mod3 far T allowed balance inv
  · exact block18 p prime high mod3 far T allowed balance inv

end Profile267Leaf

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := Profile267Leaf.solved
