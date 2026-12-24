import OMAReductions.R_oeis_a337366_R1_H2_R1

namespace CubeWindow

open OMA.S_oeis_a337366

private def composite (i : ℕ) : ℕ :=
  ([4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35, 36, 38, 39, 40, 42, 44, 45, 46, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 60, 62, 63, 64, 65, 66, 68, 69, 70, 72, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98] : List ℕ).getD i 0

private def partialProduct : ℕ → ℕ
  | 0 => 1
  | n+1 => partialProduct n * composite n

private theorem correct (n : ℕ) (h : n ≤ 72) : cp n = partialProduct n := by
  have table : ∀ i : Fin 72, let m := composite i.val
      Nat.count (fun j => 1 < j ∧ ¬ j.Prime) m = i.val ∧ 1 < m ∧ ¬ m.Prime := by
    decide +kernel
  induction n with
  | zero => simp [cp, partialProduct]
  | succ n ih =>
    obtain ⟨hc, hm⟩ : Nat.count (fun j => 1 < j ∧ ¬ j.Prime) (composite n) = n ∧
        1 < composite n ∧ ¬ (composite n).Prime := table ⟨n,h⟩
    have hn : Nat.nth (fun j => 1 < j ∧ ¬ j.Prime) n = composite n :=
      (congrArg (Nat.nth (fun j => 1 < j ∧ ¬ j.Prime)) hc.symm).trans (Nat.nth_count hm)
    rw [partialProduct, ← ih (by omega)]
    unfold cp
    rw [Finset.prod_range_succ, hn]

theorem cubes49 : ∃ x y z : ℕ, cp 49 = x^3 + y^3 + z^3 := by
  rw [correct 49 (by decide)]
  exact ⟨615195894345060188160000, 1568925749513779937280000, 2605175543280679649280000, by decide +kernel⟩

theorem cubes50 : ∃ x y z : ℕ, cp 50 = x^3 + y^3 + z^3 := by
  rw [correct 50 (by decide)]
  exact ⟨590288611870192435200000, 4524613838726588006400000, 11270124043687821312000000, by decide +kernel⟩

theorem cubes51 : ∃ x y z : ℕ, cp 51 = x^3 + y^3 + z^3 := by
  rw [correct 51 (by decide)]
  exact ⟨16810963612179274137600000, 36144636608980176076800000, 38659601682367355289600000, by decide +kernel⟩

theorem cubes52 : ∃ x y z : ℕ, cp 52 = x^3 + y^3 + z^3 := by
  rw [correct 52 (by decide)]
  exact ⟨73075320808256883916800000, 141500182720227390259200000, 169828873215840328089600000, by decide +kernel⟩

theorem cubes53 : ∃ x y z : ℕ, cp 53 = x^3 + y^3 + z^3 := by
  rw [correct 53 (by decide)]
  exact ⟨223331092738297941196800000, 289930878636016730112000000, 830879408032754643763200000, by decide +kernel⟩

theorem cubes54 : ∃ x y z : ℕ, cp 54 = x^3 + y^3 + z^3 := by
  rw [correct 54 (by decide)]
  exact ⟨313117991831225342361600000, 824865304999935777177600000, 3575266474944125612851200000, by decide +kernel⟩

theorem cubes55 : ∃ x y z : ℕ, cp 55 = x^3 + y^3 + z^3 := by
  rw [correct 55 (by decide)]
  exact ⟨2535700681837171821772800000, 8793822013899113653862400000, 14208133519603849848422400000, by decide +kernel⟩

theorem cubes56 : ∃ x y z : ℕ, cp 56 = x^3 + y^3 + z^3 := by
  rw [correct 56 (by decide)]
  exact ⟨15048247631568122711900160000, 42920030734228704806830080000, 58044674447262415957524480000, by decide +kernel⟩

theorem cubes57 : ∃ x y z : ℕ, cp 57 = x^3 + y^3 + z^3 := by
  rw [correct 57 (by decide)]
  exact ⟨105025189282608106281369600000, 106931854197151817741107200000, 270814397429223016995225600000, by decide +kernel⟩

theorem cubes58 : ∃ x y z : ℕ, cp 58 = x^3 + y^3 + z^3 := by
  rw [correct 58 (by decide)]
  exact ⟨54917776358631689158656000000, 503567565127919583363072000000, 1187321864861529793363968000000, by decide +kernel⟩

theorem cubes59 : ∃ x y z : ℕ, cp 59 = x^3 + y^3 + z^3 := by
  rw [correct 59 (by decide)]
  exact ⟨1341698087934156957548544000000, 3308905278478299255275520000000, 4778210719436756901691392000000, by decide +kernel⟩

theorem cubes60 : ∃ x y z : ℕ, cp 60 = x^3 + y^3 + z^3 := by
  rw [correct 60 (by decide)]
  exact ⟨1626750966902633819799552000000, 5611033213879790868627456000000, 23038954040659073458765824000000, by decide +kernel⟩

theorem cubes61 : ∃ x y z : ℕ, cp 61 = x^3 + y^3 + z^3 := by
  rw [correct 61 (by decide)]
  exact ⟨7494094328948312300385730560000, 70921801122078566430466375680000, 88692610869754501130386145280000, by decide +kernel⟩

theorem cubes62 : ∃ x y z : ℕ, cp 62 = x^3 + y^3 + z^3 := by
  rw [correct 62 (by decide)]
  exact ⟨103913633112277680811671552000000, 312678802647946281552445440000000, 389352881344145271960895488000000, by decide +kernel⟩

theorem cubes63 : ∃ x y z : ℕ, cp 63 = x^3 + y^3 + z^3 := by
  rw [correct 63 (by decide)]
  exact ⟨91424084135568180569859686400000, 338926528069288101419994316800000, 1987641964023744261282752102400000, by decide +kernel⟩

theorem cubes64 : ∃ x y z : ℕ, cp 64 = x^3 + y^3 + z^3 := by
  rw [correct 64 (by decide)]
  exact ⟨793908855499698095832170496000000, 3804989060294870581704130560000000, 8612955600265380740374462464000000, by decide +kernel⟩

theorem cubes65 : ∃ x y z : ℕ, cp 65 = x^3 + y^3 + z^3 := by
  rw [correct 65 (by decide)]
  exact ⟨9571690037406156612748443648000000, 13309049531326056949000175616000000, 38989863845785023088592683008000000, by decide +kernel⟩

theorem cubes66 : ∃ x y z : ℕ, cp 66 = x^3 + y^3 + z^3 := by
  rw [correct 66 (by decide)]
  exact ⟨41620042802645396737181614080000000, 114902952289457007775347376128000000, 160039391674644148527638249472000000, by decide +kernel⟩

theorem cubes67 : ∃ x y z : ℕ, cp 67 = x^3 + y^3 + z^3 := by
  rw [correct 67 (by decide)]
  exact ⟨411181512759451188831077793792000000, 572336843979065057789947674624000000, 643373389166837493575914094592000000, by decide +kernel⟩

theorem cubes68 : ∃ x y z : ℕ, cp 68 = x^3 + y^3 + z^3 := by
  rw [correct 68 (by decide)]
  exact ⟨1122824169629876253480915566592000000, 2767759096900862270228203044864000000, 2964387466370870873714570821632000000, by decide +kernel⟩

theorem cubes69 : ∃ x y z : ℕ, cp 69 = x^3 + y^3 + z^3 := by
  rw [correct 69 (by decide)]
  exact ⟨671524070549481665580849168384000000, 2494994010014416481497399689216000000, 16581403146062308244528321003520000000, by decide +kernel⟩

theorem cubes70 : ∃ x y z : ℕ, cp 70 = x^3 + y^3 + z^3 := by
  rw [correct 70 (by decide)]
  exact ⟨11008249788415402773049623183360000000, 56281900593970999906400835993600000000, 63412263331736229619177409740800000000, by decide +kernel⟩

theorem cubes71 : ∃ x y z : ℕ, cp 71 = x^3 + y^3 + z^3 := by
  rw [correct 71 (by decide)]
  exact ⟨133269476011482987255615172116480000000, 182330352269535018215680707133440000000, 321701595308333588367175738982400000000, by decide +kernel⟩

theorem cubes72 : ∃ x y z : ℕ, cp 72 = x^3 + y^3 + z^3 := by
  rw [correct 72 (by decide)]
  exact ⟨389574423903874329639707832483840000000, 837174319475817559474143661916160000000, 1509989917959703789771313349918720000000, by decide +kernel⟩

end CubeWindow

open CubeWindow

theorem OMA.solution : OMA.R_oeis_a337366_R1_H2_R1.H1 := by
  intro n hn h
  interval_cases n
  · exact cubes49
  · exact cubes50
  · exact cubes51
  · exact cubes52
  · exact cubes53
  · exact cubes54
  · exact cubes55
  · exact cubes56
  · exact cubes57
  · exact cubes58
  · exact cubes59
  · exact cubes60
  · exact cubes61
  · exact cubes62
  · exact cubes63
  · exact cubes64
  · exact cubes65
  · exact cubes66
  · exact cubes67
  · exact cubes68
  · exact cubes69
  · exact cubes70
  · exact cubes71
  · exact cubes72
