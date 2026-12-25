import OMAReductions.R_mo_113959_R1_H2_R3_H2_R1

open OMA.S_mo_113959

private def time (n : ℕ) : ℕ :=
  if n = 25 then 1 else
  if n = 49 then 6 else
  if n = 55 then 5 else
  if n = 65 then 4 else
  if n = 77 then 3 else
  if n = 85 then 1 else
  if n = 95 then 1 else
  if n = 119 then 2 else
  if n = 121 then 1 else
  if n = 125 then 1 else
  if n = 133 then 1 else
  if n = 143 then 6 else
  if n = 145 then 1 else
  if n = 161 then 7 else
  if n = 169 then 1 else
  if n = 175 then 2 else
  if n = 185 then 4 else
  if n = 205 then 2 else
  if n = 209 then 1 else
  if n = 215 then 1 else
  if n = 217 then 3 else
  if n = 221 then 3 else
  if n = 245 then 1 else
  if n = 247 then 2 else
  if n = 253 then 4 else
  if n = 265 then 1 else
  if n = 287 then 11 else
  if n = 289 then 8 else
  if n = 295 then 1 else
  0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem checkAll : ∀ i : Fin 301, let n := i.val;
    2 < n → n % 2 = 1 → ¬ n.Prime → n % 3 ≠ 0 → n % 8 ≠ 3 →
    (f^[time n] n).Prime := by decide +kernel

theorem OMA.solution : OMA.R_mo_113959_R1_H2_R3_H2_R1.H1 := by
  intro n h hn ho hcomp h3 h8 _
  obtain ⟨i,hi⟩ := ho
  exact ⟨time n,checkAll ⟨n,by omega⟩ h (by change n % 2 = 1; omega)
    hcomp (by change n % 3 ≠ 0; omega) h8⟩
