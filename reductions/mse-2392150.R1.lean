import OMAStatements.S_mse_2392150

/-!
For odd n from 161 through 1407, Lean checks the finite search for a
positive a at most n / 2. At larger n, the two open hypotheses separate
the cases in which divisibility by 3 excludes multiples of 3 for a from
the remaining residue class.

Source: https://math.stackexchange.com/questions/2392150
-/

namespace OMA.R_mse_2392150_R1

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem finiteBlocks (q : Fin 39) (r : Fin 16) :
    let n := 161 + 32 * q.val + 2 * r.val
    ∃ a : ℕ, 0 < a ∧ 2 * a ≤ n ∧
      (a ^ 2 + (n - a) ^ 2).Prime ∧ (a ^ 2 + (n - a + 2) ^ 2).Prime := by
  -- In each block, r runs through the consecutive odd inputs.
  fin_cases q
  · -- 161 through 191
    fin_cases r
    · exact ⟨10, by norm_num⟩
    · exact ⟨23, by norm_num⟩
    · exact ⟨31, by norm_num⟩
    · exact ⟨12, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨19, by norm_num⟩
    · exact ⟨16, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨35, by norm_num⟩
    · exact ⟨38, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨6, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨3, by norm_num⟩
  · -- 193 through 223
    fin_cases r
    · exact ⟨14, by norm_num⟩
    · exact ⟨46, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨11, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨4, by norm_num⟩
  · -- 225 through 255
    fin_cases r
    · exact ⟨26, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨85, by norm_num⟩
    · exact ⟨68, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨65, by norm_num⟩
    · exact ⟨35, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨50, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨59, by norm_num⟩
    · exact ⟨2, by norm_num⟩
  · -- 257 through 287
    fin_cases r
    · exact ⟨12, by norm_num⟩
    · exact ⟨85, by norm_num⟩
    · exact ⟨23, by norm_num⟩
    · exact ⟨23, by norm_num⟩
    · exact ⟨32, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨25, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨36, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨18, by norm_num⟩
    · exact ⟨29, by norm_num⟩
    · exact ⟨22, by norm_num⟩
    · exact ⟨5, by norm_num⟩
  · -- 289 through 319
    fin_cases r
    · exact ⟨40, by norm_num⟩
    · exact ⟨40, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨61, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨23, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨17, by norm_num⟩
    · exact ⟨25, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨23, by norm_num⟩
    · exact ⟨37, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨5, by norm_num⟩
  · -- 321 through 351
    fin_cases r
    · exact ⟨5, by norm_num⟩
    · exact ⟨23, by norm_num⟩
    · exact ⟨37, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨55, by norm_num⟩
    · exact ⟨28, by norm_num⟩
    · exact ⟨14, by norm_num⟩
    · exact ⟨11, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨19, by norm_num⟩
    · exact ⟨61, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨80, by norm_num⟩
  · -- 353 through 383
    fin_cases r
    · exact ⟨8, by norm_num⟩
    · exact ⟨26, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨14, by norm_num⟩
    · exact ⟨27, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨80, by norm_num⟩
    · exact ⟨73, by norm_num⟩
    · exact ⟨3, by norm_num⟩
  · -- 385 through 415
    fin_cases r
    · exact ⟨1, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨37, by norm_num⟩
    · exact ⟨97, by norm_num⟩
    · exact ⟨80, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨14, by norm_num⟩
    · exact ⟨17, by norm_num⟩
    · exact ⟨15, by norm_num⟩
    · exact ⟨35, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨47, by norm_num⟩
  · -- 417 through 447
    fin_cases r
    · exact ⟨10, by norm_num⟩
    · exact ⟨95, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨28, by norm_num⟩
    · exact ⟨34, by norm_num⟩
    · exact ⟨22, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨215, by norm_num⟩
    · exact ⟨38, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨17, by norm_num⟩
    · exact ⟨5, by norm_num⟩
  · -- 449 through 479
    fin_cases r
    · exact ⟨5, by norm_num⟩
    · exact ⟨23, by norm_num⟩
    · exact ⟨38, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨35, by norm_num⟩
    · exact ⟨35, by norm_num⟩
    · exact ⟨73, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨12, by norm_num⟩
    · exact ⟨40, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨48, by norm_num⟩
    · exact ⟨17, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨90, by norm_num⟩
  · -- 481 through 511
    fin_cases r
    · exact ⟨5, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨11, by norm_num⟩
    · exact ⟨25, by norm_num⟩
    · exact ⟨25, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨92, by norm_num⟩
    · exact ⟨12, by norm_num⟩
    · exact ⟨85, by norm_num⟩
    · exact ⟨28, by norm_num⟩
    · exact ⟨23, by norm_num⟩
    · exact ⟨31, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨15, by norm_num⟩
    · exact ⟨85, by norm_num⟩
  · -- 513 through 543
    fin_cases r
    · exact ⟨13, by norm_num⟩
    · exact ⟨16, by norm_num⟩
    · exact ⟨50, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨26, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨35, by norm_num⟩
    · exact ⟨35, by norm_num⟩
    · exact ⟨24, by norm_num⟩
    · exact ⟨17, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨8, by norm_num⟩
  · -- 545 through 575
    fin_cases r
    · exact ⟨6, by norm_num⟩
    · exact ⟨47, by norm_num⟩
    · exact ⟨25, by norm_num⟩
    · exact ⟨33, by norm_num⟩
    · exact ⟨23, by norm_num⟩
    · exact ⟨67, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨25, by norm_num⟩
    · exact ⟨53, by norm_num⟩
    · exact ⟨29, by norm_num⟩
    · exact ⟨22, by norm_num⟩
    · exact ⟨67, by norm_num⟩
    · exact ⟨50, by norm_num⟩
    · exact ⟨38, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨17, by norm_num⟩
  · -- 577 through 607
    fin_cases r
    · exact ⟨17, by norm_num⟩
    · exact ⟨100, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨11, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨35, by norm_num⟩
    · exact ⟨73, by norm_num⟩
    · exact ⟨47, by norm_num⟩
    · exact ⟨47, by norm_num⟩
    · exact ⟨30, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨43, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨2, by norm_num⟩
  · -- 609 through 639
    fin_cases r
    · exact ⟨25, by norm_num⟩
    · exact ⟨15, by norm_num⟩
    · exact ⟨34, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨12, by norm_num⟩
    · exact ⟨35, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨26, by norm_num⟩
    · exact ⟨47, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨23, by norm_num⟩
    · exact ⟨103, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨80, by norm_num⟩
    · exact ⟨10, by norm_num⟩
  · -- 641 through 671
    fin_cases r
    · exact ⟨8, by norm_num⟩
    · exact ⟨38, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨25, by norm_num⟩
    · exact ⟨125, by norm_num⟩
    · exact ⟨73, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨52, by norm_num⟩
    · exact ⟨55, by norm_num⟩
    · exact ⟨28, by norm_num⟩
    · exact ⟨53, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨125, by norm_num⟩
    · exact ⟨48, by norm_num⟩
  · -- 673 through 703
    fin_cases r
    · exact ⟨29, by norm_num⟩
    · exact ⟨17, by norm_num⟩
    · exact ⟨17, by norm_num⟩
    · exact ⟨65, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨31, by norm_num⟩
    · exact ⟨112, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨6, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨40, by norm_num⟩
    · exact ⟨40, by norm_num⟩
    · exact ⟨4, by norm_num⟩
  · -- 705 through 735
    fin_cases r
    · exact ⟨26, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨50, by norm_num⟩
    · exact ⟨19, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨115, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨16, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨125, by norm_num⟩
    · exact ⟨18, by norm_num⟩
    · exact ⟨19, by norm_num⟩
    · exact ⟨17, by norm_num⟩
  · -- 737 through 767
    fin_cases r
    · exact ⟨12, by norm_num⟩
    · exact ⟨35, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨25, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨50, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨38, by norm_num⟩
    · exact ⟨47, by norm_num⟩
    · exact ⟨17, by norm_num⟩
  · -- 769 through 799
    fin_cases r
    · exact ⟨55, by norm_num⟩
    · exact ⟨85, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨22, by norm_num⟩
    · exact ⟨65, by norm_num⟩
    · exact ⟨25, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨32, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨55, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨14, by norm_num⟩
    · exact ⟨16, by norm_num⟩
    · exact ⟨30, by norm_num⟩
    · exact ⟨25, by norm_num⟩
  · -- 801 through 831
    fin_cases r
    · exact ⟨8, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨137, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨29, by norm_num⟩
    · exact ⟨32, by norm_num⟩
    · exact ⟨32, by norm_num⟩
    · exact ⟨25, by norm_num⟩
    · exact ⟨95, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨17, by norm_num⟩
    · exact ⟨22, by norm_num⟩
    · exact ⟨130, by norm_num⟩
    · exact ⟨58, by norm_num⟩
  · -- 833 through 863
    fin_cases r
    · exact ⟨38, by norm_num⟩
    · exact ⟨52, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨14, by norm_num⟩
    · exact ⟨27, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨35, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨28, by norm_num⟩
    · exact ⟨37, by norm_num⟩
    · exact ⟨47, by norm_num⟩
    · exact ⟨25, by norm_num⟩
    · exact ⟨25, by norm_num⟩
    · exact ⟨4, by norm_num⟩
  · -- 865 through 895
    fin_cases r
    · exact ⟨22, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨80, by norm_num⟩
    · exact ⟨23, by norm_num⟩
    · exact ⟨128, by norm_num⟩
    · exact ⟨97, by norm_num⟩
    · exact ⟨22, by norm_num⟩
    · exact ⟨55, by norm_num⟩
    · exact ⟨33, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨31, by norm_num⟩
    · exact ⟨45, by norm_num⟩
    · exact ⟨115, by norm_num⟩
    · exact ⟨70, by norm_num⟩
    · exact ⟨18, by norm_num⟩
    · exact ⟨31, by norm_num⟩
  · -- 897 through 927
    fin_cases r
    · exact ⟨25, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨19, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨112, by norm_num⟩
    · exact ⟨160, by norm_num⟩
    · exact ⟨18, by norm_num⟩
    · exact ⟨23, by norm_num⟩
    · exact ⟨11, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨80, by norm_num⟩
    · exact ⟨68, by norm_num⟩
    · exact ⟨14, by norm_num⟩
    · exact ⟨86, by norm_num⟩
    · exact ⟨55, by norm_num⟩
  · -- 929 through 959
    fin_cases r
    · exact ⟨25, by norm_num⟩
    · exact ⟨53, by norm_num⟩
    · exact ⟨53, by norm_num⟩
    · exact ⟨26, by norm_num⟩
    · exact ⟨17, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨32, by norm_num⟩
    · exact ⟨32, by norm_num⟩
    · exact ⟨80, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨29, by norm_num⟩
    · exact ⟨17, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨125, by norm_num⟩
  · -- 961 through 991
    fin_cases r
    · exact ⟨13, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨21, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨55, by norm_num⟩
    · exact ⟨18, by norm_num⟩
    · exact ⟨58, by norm_num⟩
    · exact ⟨62, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨125, by norm_num⟩
    · exact ⟨25, by norm_num⟩
    · exact ⟨28, by norm_num⟩
    · exact ⟨22, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨10, by norm_num⟩
  · -- 993 through 1023
    fin_cases r
    · exact ⟨19, by norm_num⟩
    · exact ⟨6, by norm_num⟩
    · exact ⟨97, by norm_num⟩
    · exact ⟨230, by norm_num⟩
    · exact ⟨18, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨32, by norm_num⟩
    · exact ⟨47, by norm_num⟩
    · exact ⟨145, by norm_num⟩
    · exact ⟨55, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨17, by norm_num⟩
    · exact ⟨17, by norm_num⟩
    · exact ⟨35, by norm_num⟩
    · exact ⟨35, by norm_num⟩
    · exact ⟨13, by norm_num⟩
  · -- 1025 through 1055
    fin_cases r
    · exact ⟨11, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨50, by norm_num⟩
    · exact ⟨78, by norm_num⟩
    · exact ⟨19, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨170, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨23, by norm_num⟩
    · exact ⟨26, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨25, by norm_num⟩
    · exact ⟨28, by norm_num⟩
    · exact ⟨34, by norm_num⟩
    · exact ⟨26, by norm_num⟩
  · -- 1057 through 1087
    fin_cases r
    · exact ⟨2, by norm_num⟩
    · exact ⟨85, by norm_num⟩
    · exact ⟨40, by norm_num⟩
    · exact ⟨103, by norm_num⟩
    · exact ⟨56, by norm_num⟩
    · exact ⟨65, by norm_num⟩
    · exact ⟨50, by norm_num⟩
    · exact ⟨23, by norm_num⟩
    · exact ⟨24, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨35, by norm_num⟩
    · exact ⟨80, by norm_num⟩
    · exact ⟨68, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨17, by norm_num⟩
    · exact ⟨35, by norm_num⟩
  · -- 1089 through 1119
    fin_cases r
    · exact ⟨20, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨28, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨22, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨14, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨65, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨46, by norm_num⟩
    · exact ⟨22, by norm_num⟩
    · exact ⟨110, by norm_num⟩
  · -- 1121 through 1151
    fin_cases r
    · exact ⟨13, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨37, by norm_num⟩
    · exact ⟨12, by norm_num⟩
    · exact ⟨50, by norm_num⟩
    · exact ⟨50, by norm_num⟩
    · exact ⟨14, by norm_num⟩
    · exact ⟨101, by norm_num⟩
    · exact ⟨35, by norm_num⟩
    · exact ⟨145, by norm_num⟩
    · exact ⟨40, by norm_num⟩
    · exact ⟨64, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨52, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨23, by norm_num⟩
  · -- 1153 through 1183
    fin_cases r
    · exact ⟨94, by norm_num⟩
    · exact ⟨47, by norm_num⟩
    · exact ⟨27, by norm_num⟩
    · exact ⟨40, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨28, by norm_num⟩
    · exact ⟨22, by norm_num⟩
    · exact ⟨50, by norm_num⟩
    · exact ⟨85, by norm_num⟩
    · exact ⟨40, by norm_num⟩
    · exact ⟨58, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨140, by norm_num⟩
    · exact ⟨18, by norm_num⟩
    · exact ⟨23, by norm_num⟩
  · -- 1185 through 1215
    fin_cases r
    · exact ⟨2, by norm_num⟩
    · exact ⟨37, by norm_num⟩
    · exact ⟨85, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨31, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨49, by norm_num⟩
    · exact ⟨31, by norm_num⟩
    · exact ⟨37, by norm_num⟩
    · exact ⟨185, by norm_num⟩
    · exact ⟨23, by norm_num⟩
    · exact ⟨28, by norm_num⟩
    · exact ⟨26, by norm_num⟩
  · -- 1217 through 1247
    fin_cases r
    · exact ⟨35, by norm_num⟩
    · exact ⟨65, by norm_num⟩
    · exact ⟨58, by norm_num⟩
    · exact ⟨38, by norm_num⟩
    · exact ⟨37, by norm_num⟩
    · exact ⟨62, by norm_num⟩
    · exact ⟨50, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨28, by norm_num⟩
    · exact ⟨27, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨45, by norm_num⟩
  · -- 1249 through 1279
    fin_cases r
    · exact ⟨130, by norm_num⟩
    · exact ⟨58, by norm_num⟩
    · exact ⟨44, by norm_num⟩
    · exact ⟨16, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨25, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨98, by norm_num⟩
    · exact ⟨36, by norm_num⟩
    · exact ⟨52, by norm_num⟩
    · exact ⟨80, by norm_num⟩
    · exact ⟨73, by norm_num⟩
    · exact ⟨43, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨25, by norm_num⟩
    · exact ⟨20, by norm_num⟩
  · -- 1281 through 1311
    fin_cases r
    · exact ⟨10, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨61, by norm_num⟩
    · exact ⟨40, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨41, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨34, by norm_num⟩
    · exact ⟨31, by norm_num⟩
    · exact ⟨30, by norm_num⟩
    · exact ⟨50, by norm_num⟩
    · exact ⟨8, by norm_num⟩
  · -- 1313 through 1343
    fin_cases r
    · exact ⟨34, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨55, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨73, by norm_num⟩
    · exact ⟨143, by norm_num⟩
    · exact ⟨12, by norm_num⟩
    · exact ⟨17, by norm_num⟩
    · exact ⟨265, by norm_num⟩
    · exact ⟨30, by norm_num⟩
    · exact ⟨28, by norm_num⟩
    · exact ⟨22, by norm_num⟩
    · exact ⟨22, by norm_num⟩
    · exact ⟨95, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨8, by norm_num⟩
  · -- 1345 through 1375
    fin_cases r
    · exact ⟨7, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨60, by norm_num⟩
    · exact ⟨118, by norm_num⟩
    · exact ⟨49, by norm_num⟩
    · exact ⟨56, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨79, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨73, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  · -- 1377 through 1407
    fin_cases r
    · exact ⟨20, by norm_num⟩
    · exact ⟨40, by norm_num⟩
    · exact ⟨38, by norm_num⟩
    · exact ⟨58, by norm_num⟩
    · exact ⟨16, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨43, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨42, by norm_num⟩
    · exact ⟨125, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨18, by norm_num⟩
    · exact ⟨31, by norm_num⟩
    · exact ⟨5, by norm_num⟩

private theorem finiteRange (n : ℕ) (hlo : 159 < n) (hhi : n < 1408) (ho : Odd n) :
    ∃ a : ℕ, 0 < a ∧ 2 * a ≤ n ∧
      (a ^ 2 + (n - a) ^ 2).Prime ∧ (a ^ 2 + (n - a + 2) ^ 2).Prime := by
  have hodd := Nat.odd_iff.mp ho
  let k := (n - 161) / 2
  let q := k / 16
  let r : Fin 16 := ⟨k % 16, Nat.mod_lt _ (by decide)⟩
  have hq : q < 39 := by dsimp [q, k]; omega
  have heq : n = 161 + 32 * q + 2 * r.val := by dsimp [q, r, k]; omega
  obtain ⟨a, ha, hab, hp, hq⟩ := finiteBlocks ⟨q, hq⟩ r
  exact ⟨a, ha, by simpa only [← heq] using hab,
    by simpa only [← heq] using hp, by simpa only [← heq] using hq⟩

def H1 : Prop :=
  ∀ n : ℕ, Odd n → 1408 ≤ n → n % 3 ≠ 2 →
    ∃ a : ℕ, 0 < a ∧ 2 * a ≤ n ∧ a % 3 ≠ 0 ∧
      (a ^ 2 + (n - a) ^ 2).Prime ∧ (a ^ 2 + (n - a + 2) ^ 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1408 ≤ n → n % 3 = 2 →
    ∃ a : ℕ, 0 < a ∧ 2 * a ≤ n ∧
      (a ^ 2 + (n - a) ^ 2).Prime ∧ (a ^ 2 + (n - a + 2) ^ 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mse_2392150.main := by
  intro h1 h2 n hn hlo
  have hw : ∃ a : ℕ, 0 < a ∧ 2 * a ≤ n ∧
      (a ^ 2 + (n - a) ^ 2).Prime ∧ (a ^ 2 + (n - a + 2) ^ 2).Prime := by
    by_cases hsmall : n < 1408
    · exact finiteRange n hlo hsmall hn
    · have hlarge : 1408 ≤ n := Nat.le_of_not_gt hsmall
      by_cases hres : n % 3 = 2
      · exact h2 n hn hlarge hres
      · obtain ⟨a, ha, hab, _, hp, hq⟩ := h1 n hn hlarge hres
        exact ⟨a, ha, hab, hp, hq⟩
  obtain ⟨a, ha, hab, hp, hq⟩ := hw
  exact ⟨a, n - a, ha, by omega, by omega, hp, hq⟩

end OMA.R_mse_2392150_R1
