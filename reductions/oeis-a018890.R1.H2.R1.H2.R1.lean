import OMAReductions.R_oeis_a018890_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a018890.R1.H2.R1 at n = 20300 (cases in [20151, 20300]). -/

namespace OMA.R_oeis_a018890_R1_H2_R1_H2_R1

private theorem exists_20151 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20151 :=
  ⟨[5, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20152 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20152 :=
  ⟨[1, 5, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20153 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20153 :=
  ⟨[6, 6, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20154 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20154 :=
  ⟨[4, 4, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20155 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20155 :=
  ⟨[1, 4, 4, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20156 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20156 :=
  ⟨[2, 8, 9, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20157 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20157 :=
  ⟨[2, 5, 5, 6, 27], by decide, by decide, by decide⟩
private theorem exists_20158 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20158 :=
  ⟨[5, 9, 12, 26], by decide, by decide, by decide⟩
private theorem exists_20159 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20159 :=
  ⟨[2, 5, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20160 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20160 :=
  ⟨[4, 16, 20, 20], by decide, by decide, by decide⟩
private theorem exists_20161 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20161 :=
  ⟨[4, 12, 14, 25], by decide, by decide, by decide⟩
private theorem exists_20162 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20162 :=
  ⟨[15, 16, 18, 19], by decide, by decide, by decide⟩
private theorem exists_20163 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20163 :=
  ⟨[1, 15, 16, 18, 19], by decide, by decide, by decide⟩
private theorem exists_20164 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20164 :=
  ⟨[8, 17, 17, 17, 17], by decide, by decide, by decide⟩
private theorem exists_20165 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20165 :=
  ⟨[5, 6, 14, 17, 23], by decide, by decide, by decide⟩
private theorem exists_20166 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20166 :=
  ⟨[2, 5, 9, 12, 26], by decide, by decide, by decide⟩
private theorem exists_20167 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20167 :=
  ⟨[20, 23], by decide, by decide, by decide⟩
private theorem exists_20168 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20168 :=
  ⟨[1, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20169 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20169 :=
  ⟨[1, 1, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20170 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20170 :=
  ⟨[1, 1, 1, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20171 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20171 :=
  ⟨[11, 16, 16, 22], by decide, by decide, by decide⟩
private theorem exists_20172 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20172 :=
  ⟨[1, 11, 16, 16, 22], by decide, by decide, by decide⟩
private theorem exists_20173 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20173 :=
  ⟨[1, 1, 11, 16, 16, 22], by decide, by decide, by decide⟩
private theorem exists_20174 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20174 :=
  ⟨[8, 14, 14, 17, 21], by decide, by decide, by decide⟩
private theorem exists_20175 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20175 :=
  ⟨[2, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20176 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20176 :=
  ⟨[1, 2, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20177 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20177 :=
  ⟨[1, 1, 2, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20178 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20178 :=
  ⟨[3, 5, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20179 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20179 :=
  ⟨[4, 6, 6, 27], by decide, by decide, by decide⟩
private theorem exists_20180 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20180 :=
  ⟨[4, 7, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20181 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20181 :=
  ⟨[4, 13, 16, 24], by decide, by decide, by decide⟩
private theorem exists_20182 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20182 :=
  ⟨[1, 4, 13, 16, 24], by decide, by decide, by decide⟩
private theorem exists_20183 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20183 :=
  ⟨[2, 2, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20184 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20184 :=
  ⟨[1, 2, 2, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20185 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20185 :=
  ⟨[3, 5, 9, 12, 26], by decide, by decide, by decide⟩
private theorem exists_20186 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20186 :=
  ⟨[2, 3, 5, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20187 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20187 :=
  ⟨[9, 13, 20, 21], by decide, by decide, by decide⟩
private theorem exists_20188 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20188 :=
  ⟨[12, 13, 16, 23], by decide, by decide, by decide⟩
private theorem exists_20189 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20189 :=
  ⟨[4, 6, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20190 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20190 :=
  ⟨[1, 4, 6, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20191 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20191 :=
  ⟨[2, 2, 2, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20192 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20192 :=
  ⟨[4, 4, 7, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20193 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20193 :=
  ⟨[5, 11, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20194 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20194 :=
  ⟨[3, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20195 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20195 :=
  ⟨[8, 27], by decide, by decide, by decide⟩
private theorem exists_20196 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20196 :=
  ⟨[1, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20197 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20197 :=
  ⟨[1, 1, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20198 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20198 :=
  ⟨[7, 15, 18, 22], by decide, by decide, by decide⟩
private theorem exists_20199 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20199 :=
  ⟨[1, 7, 15, 18, 22], by decide, by decide, by decide⟩
private theorem exists_20200 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20200 :=
  ⟨[5, 11, 14, 20, 20], by decide, by decide, by decide⟩
private theorem exists_20201 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20201 :=
  ⟨[2, 5, 11, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20202 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20202 :=
  ⟨[2, 3, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20203 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20203 :=
  ⟨[2, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20204 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20204 :=
  ⟨[1, 2, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20205 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20205 :=
  ⟨[6, 6, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20206 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20206 :=
  ⟨[1, 6, 6, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20207 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20207 :=
  ⟨[3, 4, 7, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20208 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20208 :=
  ⟨[3, 4, 13, 16, 24], by decide, by decide, by decide⟩
private theorem exists_20209 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20209 :=
  ⟨[1, 3, 4, 13, 16, 24], by decide, by decide, by decide⟩
private theorem exists_20210 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20210 :=
  ⟨[2, 2, 3, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20211 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20211 :=
  ⟨[2, 2, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20212 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20212 :=
  ⟨[8, 11, 14, 25], by decide, by decide, by decide⟩
private theorem exists_20213 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20213 :=
  ⟨[1, 8, 11, 14, 25], by decide, by decide, by decide⟩
private theorem exists_20214 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20214 :=
  ⟨[3, 9, 13, 20, 21], by decide, by decide, by decide⟩
private theorem exists_20215 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20215 :=
  ⟨[4, 5, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20216 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20216 :=
  ⟨[16, 19, 21], by decide, by decide, by decide⟩
private theorem exists_20217 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20217 :=
  ⟨[1, 16, 19, 21], by decide, by decide, by decide⟩
private theorem exists_20218 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20218 :=
  ⟨[1, 1, 16, 19, 21], by decide, by decide, by decide⟩
private theorem exists_20219 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20219 :=
  ⟨[2, 2, 2, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20220 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20220 :=
  ⟨[2, 8, 11, 14, 25], by decide, by decide, by decide⟩
private theorem exists_20221 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20221 :=
  ⟨[3, 3, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20222 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20222 :=
  ⟨[3, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20223 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20223 :=
  ⟨[1, 3, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20224 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20224 :=
  ⟨[2, 16, 19, 21], by decide, by decide, by decide⟩
private theorem exists_20225 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20225 :=
  ⟨[1, 2, 16, 19, 21], by decide, by decide, by decide⟩
private theorem exists_20226 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20226 :=
  ⟨[4, 15, 16, 18, 19], by decide, by decide, by decide⟩
private theorem exists_20227 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20227 :=
  ⟨[6, 13, 16, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20228 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20228 :=
  ⟨[1, 6, 13, 16, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20229 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20229 :=
  ⟨[2, 3, 3, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20230 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20230 :=
  ⟨[2, 3, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20231 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20231 :=
  ⟨[4, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20232 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20232 :=
  ⟨[1, 4, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20233 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20233 :=
  ⟨[8, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20234 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20234 :=
  ⟨[1, 8, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20235 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20235 :=
  ⟨[6, 13, 13, 25], by decide, by decide, by decide⟩
private theorem exists_20236 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20236 :=
  ⟨[1, 6, 13, 13, 25], by decide, by decide, by decide⟩
private theorem exists_20237 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20237 :=
  ⟨[14, 14, 14, 14, 21], by decide, by decide, by decide⟩
private theorem exists_20238 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20238 :=
  ⟨[11, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20239 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20239 :=
  ⟨[1, 11, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20240 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20240 :=
  ⟨[5, 6, 6, 27], by decide, by decide, by decide⟩
private theorem exists_20241 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20241 :=
  ⟨[2, 8, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20242 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20242 :=
  ⟨[6, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20243 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20243 :=
  ⟨[1, 6, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20244 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20244 :=
  ⟨[1, 1, 6, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20245 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20245 :=
  ⟨[4, 4, 13, 16, 24], by decide, by decide, by decide⟩
private theorem exists_20246 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20246 :=
  ⟨[2, 11, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20247 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20247 :=
  ⟨[1, 2, 11, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20248 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20248 :=
  ⟨[11, 15, 15, 23], by decide, by decide, by decide⟩
private theorem exists_20249 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20249 :=
  ⟨[3, 3, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20250 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20250 :=
  ⟨[12, 21, 21], by decide, by decide, by decide⟩
private theorem exists_20251 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20251 :=
  ⟨[14, 19, 22], by decide, by decide, by decide⟩
private theorem exists_20252 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20252 :=
  ⟨[7, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20253 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20253 :=
  ⟨[1, 7, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20254 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20254 :=
  ⟨[1, 1, 7, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20255 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20255 :=
  ⟨[5, 5, 14, 20, 21], by decide, by decide, by decide⟩
private theorem exists_20256 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20256 :=
  ⟨[2, 11, 15, 15, 23], by decide, by decide, by decide⟩
private theorem exists_20257 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20257 :=
  ⟨[2, 3, 3, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20258 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20258 :=
  ⟨[2, 12, 21, 21], by decide, by decide, by decide⟩
private theorem exists_20259 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20259 :=
  ⟨[4, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20260 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20260 :=
  ⟨[1, 4, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20261 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20261 :=
  ⟨[1, 1, 4, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20262 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20262 :=
  ⟨[3, 6, 13, 13, 25], by decide, by decide, by decide⟩
private theorem exists_20263 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20263 :=
  ⟨[6, 7, 13, 19, 22], by decide, by decide, by decide⟩
private theorem exists_20264 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20264 :=
  ⟨[5, 11, 12, 17, 23], by decide, by decide, by decide⟩
private theorem exists_20265 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20265 :=
  ⟨[3, 11, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20266 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20266 :=
  ⟨[1, 3, 11, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20267 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20267 :=
  ⟨[2, 4, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20268 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20268 :=
  ⟨[1, 2, 4, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20269 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20269 :=
  ⟨[3, 6, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20270 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20270 :=
  ⟨[1, 3, 6, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20271 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20271 :=
  ⟨[9, 12, 16, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20272 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20272 :=
  ⟨[1, 9, 12, 16, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20273 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20273 :=
  ⟨[2, 3, 11, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20274 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20274 :=
  ⟨[5, 5, 5, 6, 27], by decide, by decide, by decide⟩
private theorem exists_20275 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20275 :=
  ⟨[2, 2, 4, 8, 27], by decide, by decide, by decide⟩
private theorem exists_20276 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20276 :=
  ⟨[5, 5, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20277 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20277 :=
  ⟨[3, 12, 21, 21], by decide, by decide, by decide⟩
private theorem exists_20278 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20278 :=
  ⟨[3, 14, 19, 22], by decide, by decide, by decide⟩
private theorem exists_20279 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20279 :=
  ⟨[3, 7, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20280 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20280 :=
  ⟨[4, 16, 19, 21], by decide, by decide, by decide⟩
private theorem exists_20281 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20281 :=
  ⟨[1, 4, 16, 19, 21], by decide, by decide, by decide⟩
private theorem exists_20282 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20282 :=
  ⟨[1, 1, 4, 16, 19, 21], by decide, by decide, by decide⟩
private theorem exists_20283 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20283 :=
  ⟨[5, 5, 9, 12, 26], by decide, by decide, by decide⟩
private theorem exists_20284 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20284 :=
  ⟨[6, 11, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20285 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20285 :=
  ⟨[8, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20286 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20286 :=
  ⟨[1, 8, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20287 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20287 :=
  ⟨[1, 1, 8, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20288 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20288 :=
  ⟨[16, 16, 16, 20], by decide, by decide, by decide⟩
private theorem exists_20289 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20289 :=
  ⟨[1, 16, 16, 16, 20], by decide, by decide, by decide⟩
private theorem exists_20290 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20290 :=
  ⟨[10, 13, 15, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20291 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20291 :=
  ⟨[6, 11, 14, 20, 20], by decide, by decide, by decide⟩
private theorem exists_20292 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20292 :=
  ⟨[5, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20293 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20293 :=
  ⟨[1, 5, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20294 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20294 :=
  ⟨[1, 1, 5, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20295 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20295 :=
  ⟨[4, 4, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20296 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20296 :=
  ⟨[1, 4, 4, 20, 23], by decide, by decide, by decide⟩
private theorem exists_20297 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20297 :=
  ⟨[4, 8, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20298 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20298 :=
  ⟨[1, 4, 8, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20299 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20299 :=
  ⟨[4, 6, 13, 13, 25], by decide, by decide, by decide⟩
private theorem exists_20300 : ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20300 :=
  ⟨[2, 5, 20, 23], by decide, by decide, by decide⟩

private theorem block_20151_20175 (n : ℕ) (hlo : 20151 ≤ n) (hhi : n ≤ 20175) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20151
  · exact exists_20152
  · exact exists_20153
  · exact exists_20154
  · exact exists_20155
  · exact exists_20156
  · exact exists_20157
  · exact exists_20158
  · exact exists_20159
  · exact exists_20160
  · exact exists_20161
  · exact exists_20162
  · exact exists_20163
  · exact exists_20164
  · exact exists_20165
  · exact exists_20166
  · exact exists_20167
  · exact exists_20168
  · exact exists_20169
  · exact exists_20170
  · exact exists_20171
  · exact exists_20172
  · exact exists_20173
  · exact exists_20174
  · exact exists_20175
private theorem block_20176_20200 (n : ℕ) (hlo : 20176 ≤ n) (hhi : n ≤ 20200) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20176
  · exact exists_20177
  · exact exists_20178
  · exact exists_20179
  · exact exists_20180
  · exact exists_20181
  · exact exists_20182
  · exact exists_20183
  · exact exists_20184
  · exact exists_20185
  · exact exists_20186
  · exact exists_20187
  · exact exists_20188
  · exact exists_20189
  · exact exists_20190
  · exact exists_20191
  · exact exists_20192
  · exact exists_20193
  · exact exists_20194
  · exact exists_20195
  · exact exists_20196
  · exact exists_20197
  · exact exists_20198
  · exact exists_20199
  · exact exists_20200
private theorem block_20201_20225 (n : ℕ) (hlo : 20201 ≤ n) (hhi : n ≤ 20225) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20201
  · exact exists_20202
  · exact exists_20203
  · exact exists_20204
  · exact exists_20205
  · exact exists_20206
  · exact exists_20207
  · exact exists_20208
  · exact exists_20209
  · exact exists_20210
  · exact exists_20211
  · exact exists_20212
  · exact exists_20213
  · exact exists_20214
  · exact exists_20215
  · exact exists_20216
  · exact exists_20217
  · exact exists_20218
  · exact exists_20219
  · exact exists_20220
  · exact exists_20221
  · exact exists_20222
  · exact exists_20223
  · exact exists_20224
  · exact exists_20225
private theorem block_20226_20250 (n : ℕ) (hlo : 20226 ≤ n) (hhi : n ≤ 20250) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20226
  · exact exists_20227
  · exact exists_20228
  · exact exists_20229
  · exact exists_20230
  · exact exists_20231
  · exact exists_20232
  · exact exists_20233
  · exact exists_20234
  · exact exists_20235
  · exact exists_20236
  · exact exists_20237
  · exact exists_20238
  · exact exists_20239
  · exact exists_20240
  · exact exists_20241
  · exact exists_20242
  · exact exists_20243
  · exact exists_20244
  · exact exists_20245
  · exact exists_20246
  · exact exists_20247
  · exact exists_20248
  · exact exists_20249
  · exact exists_20250
private theorem block_20251_20275 (n : ℕ) (hlo : 20251 ≤ n) (hhi : n ≤ 20275) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20251
  · exact exists_20252
  · exact exists_20253
  · exact exists_20254
  · exact exists_20255
  · exact exists_20256
  · exact exists_20257
  · exact exists_20258
  · exact exists_20259
  · exact exists_20260
  · exact exists_20261
  · exact exists_20262
  · exact exists_20263
  · exact exists_20264
  · exact exists_20265
  · exact exists_20266
  · exact exists_20267
  · exact exists_20268
  · exact exists_20269
  · exact exists_20270
  · exact exists_20271
  · exact exists_20272
  · exact exists_20273
  · exact exists_20274
  · exact exists_20275
private theorem block_20276_20300 (n : ℕ) (hlo : 20276 ≤ n) (hhi : n ≤ 20300) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20276
  · exact exists_20277
  · exact exists_20278
  · exact exists_20279
  · exact exists_20280
  · exact exists_20281
  · exact exists_20282
  · exact exists_20283
  · exact exists_20284
  · exact exists_20285
  · exact exists_20286
  · exact exists_20287
  · exact exists_20288
  · exact exists_20289
  · exact exists_20290
  · exact exists_20291
  · exact exists_20292
  · exact exists_20293
  · exact exists_20294
  · exact exists_20295
  · exact exists_20296
  · exact exists_20297
  · exact exists_20298
  · exact exists_20299
  · exact exists_20300

private theorem of_range (n : ℕ) (hlo : 20151 ≤ n) (hN : n ≤ 20300) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  rcases Nat.lt_or_ge n 20176 with h20176 | h20176
  · exact block_20151_20175 n hlo (Nat.lt_succ_iff.mp h20176)
  rcases Nat.lt_or_ge n 20201 with h20201 | h20201
  · exact block_20176_20200 n h20176 (Nat.lt_succ_iff.mp h20201)
  rcases Nat.lt_or_ge n 20226 with h20226 | h20226
  · exact block_20201_20225 n h20201 (Nat.lt_succ_iff.mp h20226)
  rcases Nat.lt_or_ge n 20251 with h20251 | h20251
  · exact block_20226_20250 n h20226 (Nat.lt_succ_iff.mp h20251)
  rcases Nat.lt_or_ge n 20276 with h20276 | h20276
  · exact block_20251_20275 n h20251 (Nat.lt_succ_iff.mp h20276)
  exact block_20276_20300 n h20276 hN

def H1 : Prop := ∀ n : ℕ, 20150 < n → n ≤ 20300 → ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n

def H2 : Prop := ∀ n : ℕ, 20300 < n → ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 20151 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a018890_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 20300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a018890_R1_H2_R1_H2_R1
