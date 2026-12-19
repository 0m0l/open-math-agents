import OMAReductions.R_oeis_a292570_R1
import Mathlib

namespace PandigitalAddition

open Finset
open OMA.S_oeis_a292570

-- Digits 5 through 9 send a carry. A row is indexed by the set of digits
-- receiving a carry. Its decimal digit at position d is the partner of d.
private def carry (d : ℕ) := if 5 ≤ d then 1 else 0
private def bit (S : Finset ℕ) (d : ℕ) := if d ∈ S then 1 else 0
private def code (S : Finset ℕ) := ∑ d ∈ S, 2 ^ d
private def mate (row d : ℕ) := row / 10 ^ d % 10
private def out (S : Finset ℕ) (row : ℕ) (d : ℕ) := (d + mate row d + bit S d) % 10
private def valid (S : Finset ℕ) (row : ℕ) : Prop :=
  (∀ d ∈ range 10, d + mate row d + bit S d = out S row d + 10 * carry d) ∧
  (range 10).image (mate row) = range 10 ∧
  (range 10).image (out S row) ∪ (if S.card = 4 then {1} else ∅) = range 10 ∧
  ∀ d ∈ range 10, (if S.card = 4 then 5 ≤ d else d ≠ 0) → mate row d ≠ 0

private instance (S : Finset ℕ) (row : ℕ) : Decidable (valid S row) := by unfold valid; infer_instance

private def certified (m row : ℕ) : Prop :=
  let S := m.bitIndices.toFinset
  (S.card = 5 ∨ S.card = 4) → valid S row

private instance (m row : ℕ) : Decidable (certified m row) := by unfold certified; infer_instance

private def row0 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9836510472, 0, 0, 0, 0, 0, 0, 0, 9836504172, 0, 0, 0, 3974502618, 0, 3964502187, 3964502178, 9468513270]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check0 : ∀ i : Fin 32, certified (0 + i.val) (row0[i.val]?.getD 0) := by decide +kernel

private def row1 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 7936405218, 0, 0, 0, 9836410752, 0, 7936410582, 8296410573, 9538621470, 0, 0, 0, 9836401752, 0, 7936405182, 8296405173, 9538614270, 0, 5936402187, 5936402718, 9586413720, 8536402179, 9576413280, 9468513270, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check1 : ∀ i : Fin 32, certified (32 + i.val) (row1[i.val]?.getD 0) := by decide +kernel

private def row2 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 9863504271, 0, 0, 0, 8493510762, 0, 3296510487, 9863510472, 9653821470, 0, 0, 0, 8493501762, 0, 3296504187, 9863504172, 9583716420, 0, 4973502681, 8473502619, 9486513720, 8463502179, 9476513280, 9584713620, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check2 : ∀ i : Fin 32, certified (64 + i.val) (row2[i.val]?.getD 0) := by decide +kernel

private def row3 : Array ℕ := #[0, 0, 0, 9853402716, 0, 1965403287, 1965403278, 9265814370, 0, 9853410762, 9863410752, 9463821750, 8265410379, 9573621480, 9365821470, 0, 0, 9853401762, 9863401752, 9463812750, 8265403179, 9573614280, 9365814270, 0, 8653402179, 9765413280, 9486513720, 0, 9476513280, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check3 : ∀ i : Fin 32, certified (96 + i.val) (row3[i.val]?.getD 0) := by decide +kernel

private def row4 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 3984506217, 0, 0, 0, 3984510762, 0, 3984510672, 4926510378, 3964821570, 0, 0, 0, 3984501762, 0, 3984506172, 4926503178, 9528716430, 0, 3964502187, 3964502718, 5429813760, 1947502638, 9647513280, 9548613270, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check4 : ∀ i : Fin 32, certified (128 + i.val) (row4[i.val]?.getD 0) := by decide +kernel

private def row5 : Array ℕ := #[0, 0, 0, 9726403518, 0, 1956403287, 1956403278, 9528614370, 0, 3927410685, 9826410753, 3958421760, 8526410379, 3967421580, 9538621470, 0, 0, 5926403187, 9826401753, 3958412760, 8526403179, 3967415280, 9538614270, 0, 1956402738, 9756413280, 2549813760, 0, 9647513280, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check5 : ∀ i : Fin 32, certified (160 + i.val) (row5[i.val]?.getD 0) := by decide +kernel

private def row6 : Array ℕ := #[0, 0, 0, 4983502761, 0, 1946503287, 1946503278, 9853716420, 0, 9843510762, 4983510762, 9643821750, 8426510379, 9653721480, 9635821470, 0, 0, 9843501762, 4983501762, 9643812750, 8426503179, 9653714280, 9538716420, 0, 4963502718, 9746513280, 9548613720, 0, 9547613280, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check6 : ∀ i : Fin 32, certified (192 + i.val) (row6[i.val]?.getD 0) := by decide +kernel

private def row7 : Array ℕ := #[0, 9853402761, 1985402763, 9426813750, 9853406217, 9527614380, 2946815370, 0, 9853410762, 3957421680, 9436821750, 0, 9537621480, 0, 0, 0, 9853401762, 3957412680, 9436812750, 0, 9537614280, 0, 0, 0, 9746513280, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check7 : ∀ i : Fin 32, certified (224 + i.val) (row7[i.val]?.getD 0) := by decide +kernel

private def row8 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 9864503271, 0, 0, 0, 8394510762, 0, 8394510672, 9864510372, 9368521470, 0, 0, 0, 8394501762, 0, 8394506172, 9864503172, 9368514270, 0, 9864502731, 8374502619, 9486513720, 8364502179, 9476513280, 9458613270, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check8 : ∀ i : Fin 32, certified (256 + i.val) (row8[i.val]?.getD 0) := by decide +kernel

private def row9 : Array ℕ := #[0, 0, 0, 9836402715, 0, 9157403286, 8736405219, 9857416320, 0, 9836410752, 9836420715, 9368421750, 8736410529, 9537621480, 9368521470, 0, 0, 9836401752, 8736405219, 9368412750, 8736405129, 9537614280, 9368514270, 0, 8536402179, 9586413720, 9486513720, 0, 9476513280, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check9 : ∀ i : Fin 32, certified (288 + i.val) (row9[i.val]?.getD 0) := by decide +kernel

private def row10 : Array ℕ := #[0, 0, 0, 9863502741, 0, 9763504281, 3196504278, 8493716520, 0, 9863520741, 9863510742, 8453921760, 9763510482, 9376521480, 9374821650, 0, 0, 9763504281, 9863501742, 9386514720, 9763504182, 9376514280, 9374816250, 0, 9863502714, 8653914720, 9485613720, 0, 9475613280, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check10 : ∀ i : Fin 32, certified (320 + i.val) (row10[i.val]?.getD 0) := by decide +kernel

private def row11 : Array ℕ := #[0, 9753402186, 8753402619, 9865413720, 8165403279, 9875416320, 9265814370, 0, 8753410629, 9376421580, 9364821750, 0, 9376521480, 0, 0, 0, 8753401629, 9376412580, 9364812750, 0, 9376514280, 0, 0, 0, 9584613720, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check11 : ∀ i : Fin 32, certified (352 + i.val) (row11[i.val]?.getD 0) := by decide +kernel

private def row12 : Array ℕ := #[0, 0, 0, 9384502716, 0, 9874506321, 9384506217, 9847516320, 0, 9384510762, 9826510743, 4398521760, 9384510627, 9367521480, 9358621470, 0, 0, 9384501762, 9864503712, 4398512760, 9384506127, 9367514280, 9358614270, 0, 9864502713, 9476513280, 9645813720, 0, 9547613280, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check12 : ∀ i : Fin 32, certified (384 + i.val) (row12[i.val]?.getD 0) := by decide +kernel

private def row13 : Array ℕ := #[0, 9176403582, 9186402753, 9856413720, 8156403279, 9527614380, 9258614370, 0, 9826410753, 9856421730, 4398521760, 0, 9367521480, 0, 0, 0, 9826401753, 9856412730, 4398512760, 0, 9367514280, 0, 0, 0, 9476513280, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check13 : ∀ i : Fin 32, certified (416 + i.val) (row13[i.val]?.getD 0) := by decide +kernel

private def row14 : Array ℕ := #[0, 9483502761, 8743502619, 9846513720, 8146503279, 9847516320, 9854716320, 0, 8743510629, 4397521680, 9364821750, 0, 9357621480, 0, 0, 0, 8743501629, 4397512680, 9358614720, 0, 9357614280, 0, 0, 0, 9475613280, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check14 : ∀ i : Fin 32, certified (448 + i.val) (row14[i.val]?.getD 0) := by decide +kernel

private def row15 : Array ℕ := #[8753402619, 9865413720, 9846513720, 0, 9257614380, 0, 0, 0, 4397521680, 0, 0, 0, 0, 0, 0, 0, 4397512680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check15 : ∀ i : Fin 32, certified (480 + i.val) (row15[i.val]?.getD 0) := by decide +kernel

private def row16 : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 8964503271, 0, 0, 0, 8936510742, 0, 2964510387, 2964510378, 9538721460, 0, 0, 0, 8964503721, 0, 2964503187, 2964503178, 9538714260, 0, 8964502731, 4936502718, 9487513620, 3974502618, 9468513270, 9487613520, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check16 : ∀ i : Fin 32, certified (512 + i.val) (row16[i.val]?.getD 0) := by decide +kernel

private def row17 : Array ℕ := #[0, 0, 0, 8936402715, 0, 9837405261, 7836405219, 9258714360, 0, 8936410752, 3296410758, 3958421760, 7836410529, 9538621470, 9358721460, 0, 0, 8936401752, 3296401758, 3958412760, 7836405129, 9538614270, 9358714260, 0, 8637402519, 9586413270, 9487513620, 0, 9468513270, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check17 : ∀ i : Fin 32, certified (544 + i.val) (row17[i.val]?.getD 0) := by decide +kernel

private def row18 : Array ℕ := #[0, 0, 0, 8963502741, 0, 9863504271, 7493506218, 9863715420, 0, 2963510487, 2963510748, 9473821650, 2863510479, 4963721580, 9375821460, 0, 0, 2963501487, 2963501748, 9583714620, 2863504179, 4963715280, 9386715420, 0, 4963502718, 9486513270, 9584713620, 0, 9487613520, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check18 : ∀ i : Fin 32, certified (576 + i.val) (row18[i.val]?.getD 0) := by decide +kernel

private def row19 : Array ℕ := #[0, 9853402176, 7853402619, 8965413720, 7863405219, 9265814370, 2964815370, 0, 7853410629, 3975421680, 3954821760, 0, 9365821470, 0, 0, 0, 7853401629, 3975412680, 3954812760, 0, 9365814270, 0, 0, 0, 9486513270, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check19 : ∀ i : Fin 32, certified (608 + i.val) (row19[i.val]?.getD 0) := by decide +kernel

private def row20 : Array ℕ := #[0, 0, 0, 3984502761, 0, 3984506271, 2974506318, 8947516320, 0, 3926510487, 2984510763, 3948521760, 2984510673, 8947521630, 3948621570, 0, 0, 8964503721, 2984501763, 3948512760, 2984506173, 8947516230, 3948615270, 0, 3964502718, 9748513620, 8549613720, 0, 9548613270, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check20 : ∀ i : Fin 32, certified (640 + i.val) (row20[i.val]?.getD 0) := by decide +kernel

private def row21 : Array ℕ := #[0, 5926403187, 8726403519, 8956413720, 5927406318, 9528614370, 8947516320, 0, 3926410758, 8956421730, 3948521760, 0, 9538621470, 0, 0, 0, 3926401758, 8956412730, 3948512760, 0, 9538614270, 0, 0, 0, 9748513620, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check21 : ∀ i : Fin 32, certified (672 + i.val) (row21[i.val]?.getD 0) := by decide +kernel

private def row22 : Array ℕ := #[0, 9843502176, 7843502619, 8946513720, 8726504319, 8947516320, 8954716320, 0, 7843510629, 3947521680, 9437821650, 0, 3947621580, 0, 0, 0, 7843501629, 3947512680, 3948615720, 0, 3947615280, 0, 0, 0, 9548613270, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check22 : ∀ i : Fin 32, certified (704 + i.val) (row22[i.val]?.getD 0) := by decide +kernel

private def row23 : Array ℕ := #[7853402619, 2957413680, 8946513720, 0, 2964715380, 0, 0, 0, 3947521680, 0, 0, 0, 0, 0, 0, 0, 3947512680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check23 : ∀ i : Fin 32, certified (736 + i.val) (row23[i.val]?.getD 0) := by decide +kernel

private def row24 : Array ℕ := #[0, 0, 0, 3894502761, 0, 9864503271, 7394506218, 2968514370, 0, 8394510762, 2894510763, 9438721650, 2864510379, 3976521480, 3958621470, 0, 0, 8394501762, 2894501763, 3986514720, 2864503179, 3976514280, 3958614270, 0, 3874502619, 9486513270, 8459613720, 0, 4957613280, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check24 : ∀ i : Fin 32, certified (768 + i.val) (row24[i.val]?.getD 0) := by decide +kernel

private def row25 : Array ℕ := #[0, 9836402175, 8736402519, 9857413620, 3196405287, 9876415320, 2968514370, 0, 8736410529, 3976421580, 3948621750, 0, 3976521480, 0, 0, 0, 8736401529, 3976412580, 3948612750, 0, 3976514280, 0, 0, 0, 9486513270, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check25 : ∀ i : Fin 32, certified (800 + i.val) (row25[i.val]?.getD 0) := by decide +kernel

private def row26 : Array ℕ := #[0, 9863502471, 2783504619, 8396514720, 8763504219, 2976514380, 9864715320, 0, 2863510479, 4963721580, 9374821650, 0, 3975621480, 0, 0, 0, 2863501479, 9386514270, 3985614720, 0, 3975614280, 0, 0, 0, 9485613270, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check26 : ∀ i : Fin 32, certified (832 + i.val) (row26[i.val]?.getD 0) := by decide +kernel

private def row27 : Array ℕ := #[8753402169, 9865413270, 9854713620, 0, 2976514380, 0, 0, 0, 3974621580, 0, 0, 0, 0, 0, 0, 0, 3974612580, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check27 : ∀ i : Fin 32, certified (864 + i.val) (row27[i.val]?.getD 0) := by decide +kernel

private def row28 : Array ℕ := #[0, 3984502761, 7384502619, 8496513720, 3984506217, 2967514380, 2958614370, 0, 7384510629, 8496521730, 3948621750, 0, 9358621470, 0, 0, 0, 7384501629, 8496512730, 3948612750, 0, 9358614270, 0, 0, 0, 5947613280, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check28 : ∀ i : Fin 32, certified (896 + i.val) (row28[i.val]?.getD 0) := by decide +kernel

private def row29 : Array ℕ := #[3196402758, 9856413270, 8496513720, 0, 2967514380, 0, 0, 0, 8496521730, 0, 0, 0, 0, 0, 0, 0, 8496512730, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check29 : ∀ i : Fin 32, certified (928 + i.val) (row29[i.val]?.getD 0) := by decide +kernel

private def row30 : Array ℕ := #[7483502619, 9846513270, 8495613720, 0, 2957614380, 0, 0, 0, 3947621580, 0, 0, 0, 0, 0, 0, 0, 3947612580, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check30 : ∀ i : Fin 32, certified (960 + i.val) (row30[i.val]?.getD 0) := by decide +kernel

private def row31 : Array ℕ := #[9846513270, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem check31 : ∀ i : Fin 32, certified (992 + i.val) (row31[i.val]?.getD 0) := by decide +kernel

private theorem table (S : Finset ℕ) (hs : S ⊆ range 10) (hc : S.card = 5 ∨ S.card = 4) :
    ∃ row, valid S row := by
  let m := code S
  have hm : m < 1024 := by
    have ub : code S ≤ code (range 10) := Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
    have bound : code (range 10) = 1023 := by decide
    omega
  have hdecode : m.bitIndices.toFinset = S := toFinset_bitIndices_sum_two_pow S
  let i : Fin 32 := ⟨m % 32, Nat.mod_lt _ (by decide)⟩
  let j : Fin 32 := ⟨m / 32, by omega⟩
  have he : 32 * j.val + i.val = m := Nat.div_add_mod _ _
  have finish (row : ℕ) (h : certified (32 * j.val + i.val) row) : ∃ r, valid S r := by
    refine ⟨row, ?_⟩
    rw [he] at h
    simp only [certified, hdecode] at h
    exact h hc
  suffices all : ∀ b : Fin 32, ∃ row, certified (32 * b.val + i.val) row by
    obtain ⟨row, hr⟩ := all j
    exact finish row hr
  intro b
  fin_cases b
  · exact ⟨_, check0 i⟩
  · exact ⟨_, check1 i⟩
  · exact ⟨_, check2 i⟩
  · exact ⟨_, check3 i⟩
  · exact ⟨_, check4 i⟩
  · exact ⟨_, check5 i⟩
  · exact ⟨_, check6 i⟩
  · exact ⟨_, check7 i⟩
  · exact ⟨_, check8 i⟩
  · exact ⟨_, check9 i⟩
  · exact ⟨_, check10 i⟩
  · exact ⟨_, check11 i⟩
  · exact ⟨_, check12 i⟩
  · exact ⟨_, check13 i⟩
  · exact ⟨_, check14 i⟩
  · exact ⟨_, check15 i⟩
  · exact ⟨_, check16 i⟩
  · exact ⟨_, check17 i⟩
  · exact ⟨_, check18 i⟩
  · exact ⟨_, check19 i⟩
  · exact ⟨_, check20 i⟩
  · exact ⟨_, check21 i⟩
  · exact ⟨_, check22 i⟩
  · exact ⟨_, check23 i⟩
  · exact ⟨_, check24 i⟩
  · exact ⟨_, check25 i⟩
  · exact ⟨_, check26 i⟩
  · exact ⟨_, check27 i⟩
  · exact ⟨_, check28 i⟩
  · exact ⟨_, check29 i⟩
  · exact ⟨_, check30 i⟩
  · exact ⟨_, check31 i⟩

-- Record which input digits receive a carry, reading from the units upward.
private def mask (c : ℕ) : List ℕ → Finset ℕ
  | [] => ∅
  | d :: ds => if c = 1 then insert d (mask (carry d) ds) else mask (carry d) ds

private def finish (c : ℕ) : List ℕ → ℕ
  | [] => c
  | d :: ds => finish (carry d) ds

private theorem finish_last (c z : ℕ) (l : List ℕ) :
    finish c (l ++ [z]) = carry z := by
  induction l generalizing c with
  | nil => rfl
  | cons d l ih => exact ih (carry d)

private theorem subset_mask (c : ℕ) (l : List ℕ) : mask c l ⊆ l.toFinset := by
  induction l generalizing c with
  | nil => simp [mask]
  | cons d l ih =>
    simp only [mask, List.toFinset_cons]
    split <;> grind [ih (carry d)]

private theorem count_mask (c : ℕ) (hc : c ≤ 1) (l : List ℕ) (hn : l.Nodup) :
    (mask c l).card + finish c l = c + l.countP (fun d => decide (5 ≤ d)) := by
  induction l generalizing c with
  | nil => simp [mask, finish]
  | cons d l ih =>
    obtain ⟨hd,hn⟩ := List.nodup_cons.mp hn
    have hm : d ∉ mask (carry d) l :=
      fun h => hd (List.mem_toFinset.mp (subset_mask _ _ h))
    have hh := ih (carry d) (by simp [carry]; split <;> decide) hn
    simp only [mask, finish, List.countP_cons]
    by_cases h : c = 1 <;> by_cases q : 5 ≤ d <;>
      simp only [h, if_true, if_false, Finset.card_insert_of_notMem hm] <;> simp [q, carry] at hh ⊢ <;> omega

private def agrees (S : Finset ℕ) (c : ℕ) : List ℕ → Prop
  | [] => True
  | d :: ds => bit S d = c ∧ agrees S (carry d) ds

private theorem agrees_of_mask (l : List ℕ) (hn : l.Nodup) (c : ℕ) (hc : c ≤ 1)
    (S : Finset ℕ) (hs : ∀ d ∈ l, d ∈ S ↔ d ∈ mask c l) : agrees S c l := by
  induction l generalizing c with
  | nil => trivial
  | cons d l ih =>
    obtain ⟨hd,hn⟩ := List.nodup_cons.mp hn
    have hm : d ∉ mask (carry d) l :=
      fun h => hd (List.mem_toFinset.mp (subset_mask _ _ h))
    have he := hs d List.mem_cons_self
    constructor
    · by_cases h : c = 1 <;> simp [bit, he, mask, h, hm]
      omega
    · apply ih hn (carry d) (by unfold carry; split <;> decide)
      intro a ha
      have h := hs a (List.mem_cons_of_mem _ ha)
      have hne : a ≠ d := fun e => hd (e ▸ ha)
      by_cases hc' : c = 1 <;> simpa [mask, hc', hne] using h

-- The column identities telescope, leaving just the final carry.
private theorem add_columns (S : Finset ℕ) (row : ℕ) (l : List ℕ) (c : ℕ) (h : agrees S c l)
    (hv : ∀ d ∈ l, d + mate row d + bit S d = out S row d + 10 * carry d) :
    Nat.ofDigits 10 l + Nat.ofDigits 10 (l.map (mate row)) + c =
      Nat.ofDigits 10 (l.map (out S row)) + 10 ^ l.length * finish c l := by
  induction l generalizing c with
  | nil => simp [finish]
  | cons d l ih =>
    obtain ⟨hc, ht⟩ := h
    have hi := ih (carry d) ht (fun x hx => hv x (List.mem_cons_of_mem _ hx))
    have hd := hv d List.mem_cons_self
    rw [hc] at hd
    simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons, pow_succ, finish]
    nlinarith only [hi, hd]

private theorem realize {l pre : List ℕ} {z : ℕ} (form : l = pre ++ [z]) (hz : z ≠ 0)
    (bd : ∀ d ∈ l, d < 10) (all : range 10 ⊆ l.toFinset) :
    IsPandigital (Nat.ofDigits 10 l) := by
  intro d hd
  rw [Nat.digits_ofDigits 10 (by decide) l bd (by subst l; simpa using hz)]
  exact List.mem_toFinset.mp (all (mem_range.mpr hd))

private theorem map_set (f : ℕ → ℕ) (l : List ℕ) : (l.map f).toFinset = l.toFinset.image f := by
  ext x
  simp

set_option maxHeartbeats 1000000 in
theorem result : OMA.R_oeis_a292570_R1.H1 := by
  intro N hn hp
  let ds := Nat.digits 10 N
  have dsall : ds.toFinset = range 10 := by
    ext d
    constructor
    · intro hd
      exact mem_range.mpr (Nat.digits_lt_base (by decide : 1 < 10) (List.mem_toFinset.mp hd))
    · intro hd
      exact List.mem_toFinset.mpr (hp d (mem_range.mp hd))
  have dslen : ds.length ≤ 10 := (Nat.digits_length_le_iff (by decide : 1 < 10) N).mpr hn
  have lower := List.toFinset_card_le (l := ds)
  rw [dsall, card_range] at lower
  have nodup : ds.Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (ds : Multiset ℕ))).mp
    change ds.toFinset.card = ds.length
    rw [dsall, card_range]
    omega
  have dsne : ds ≠ [] := by intro h; simp [h] at lower
  let z := ds.getLast dsne
  let l := ds.dropLast
  have form : ds = l ++ [z] := (List.dropLast_append_getLast dsne).symm
  have hN : N ≠ 0 := by intro e; subst N; simp [ds] at dsne
  have hz : z ≠ 0 := Nat.getLast_digit_ne_zero 10 hN
  let S := mask 0 ds
  have hfinish : finish 0 ds = carry z := by rw [form, finish_last]
  have hcount := count_mask 0 (by decide) ds nodup
  have hhigh := nodup.card_eq_countP (P := fun d => 5 ≤ d)
  rw [dsall] at hhigh
  have five : ((range 10).filter (fun d => 5 ≤ d)).card = 5 := by decide
  rw [five] at hhigh
  have htotal : S.card + carry z = 5 := by simpa [S, hfinish, ← hhigh] using hcount
  have casesS : S.card = 5 ∨ S.card = 4 := by unfold carry at htotal; split at htotal <;> omega
  have hsub : S ⊆ range 10 := dsall ▸ subset_mask 0 ds
  obtain ⟨row, step, allM, allO, lead⟩ := table S hsub casesS
  have agree := agrees_of_mask ds nodup 0 (by decide) S (fun _ _ => Iff.rfl)
  have memD {d : ℕ} (hd : d ∈ ds) : d ∈ range 10 := by
    rw [← dsall]; exact List.mem_toFinset.mpr hd
  have hzmem : z ∈ range 10 := memD (List.getLast_mem dsne)
  have hsum := add_columns S row ds 0 agree (fun d hd => step d (memD hd))
  rw [Nat.add_zero, Nat.ofDigits_digits, hfinish] at hsum
  let M := Nat.ofDigits 10 (ds.map (mate row))
  have mform : ds.map (mate row) = l.map (mate row) ++ [mate row z] := by rw [form]; simp
  have mnon : mate row z ≠ 0 := by
    apply lead z hzmem
    by_cases h : S.card = 4
    · simp [h]
      unfold carry at htotal
      split at htotal <;> omega
    · simpa [h] using hz
  have mbdd (d : ℕ) (hd : d ∈ ds.map (mate row)) : d < 10 := by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd
    exact Nat.mod_lt _ (by decide)
  have mall : (ds.map (mate row)).toFinset = range 10 := by
    simpa only [map_set, dsall] using allM
  refine ⟨M, realize mform mnon mbdd mall.ge, ?_, ?_⟩
  · exact (Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) mbdd).trans_le
      (Nat.pow_le_pow_right (by decide) (by simpa using dslen))
  have obdd (d : ℕ) (hd : d ∈ ds.map (out S row)) : d < 10 := by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd
    exact Nat.mod_lt _ (by decide)
  have oform : ds.map (out S row) = l.map (out S row) ++ [out S row z] := by rw [form]; simp
  change IsPandigital (N + Nat.ofDigits 10 (ds.map (mate row)))
  rw [hsum]
  by_cases high : 5 ≤ z
  · have hc : carry z = 1 := by simp [carry, high]
    have hfour : S.card = 4 := by omega
    have e : Nat.ofDigits 10 (ds.map (out S row) ++ [1]) =
        Nat.ofDigits 10 (ds.map (out S row)) + 10 ^ ds.length * carry z := by
      simp [Nat.ofDigits_append, hc]
    rw [← e]
    apply realize rfl (by decide : (1:ℕ) ≠ 0)
    · intro d hd
      simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with h | rfl
      · exact obdd _ h
      · decide
    · simpa [map_set, dsall, hfour] using allO.ge
  · have hc : carry z = 0 := by simp [carry, high]
    have hfive : S.card ≠ 4 := by omega
    have hzout : out S row z ≠ 0 := by
      have hh := step z hzmem
      rw [hc] at hh
      omega
    rw [hc, Nat.mul_zero, Nat.add_zero]
    apply realize oform hzout obdd
    simpa [map_set, dsall, hfive] using allO.ge

end PandigitalAddition

theorem OMA.solution : OMA.R_oeis_a292570_R1.H1 := PandigitalAddition.result
