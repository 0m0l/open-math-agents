import OMAReductions.R_oeis_a072296_R1_H2_R1_H1_R1_H2_R1_H2_R1

private def primeGapWitness (n : ℕ) : ℕ :=
  if n = 46 then 1 else
  if n = 51 then 4 else
  if n = 52 then 6 else
  if n = 56 then 5 else
  if n = 58 then 3 else
  if n = 61 then 5 else
  if n = 63 then 5 else
  if n = 66 then 4 else
  if n = 68 then 2 else
  if n = 73 then 3 else
  if n = 77 then 4 else
  if n = 83 then 7 else
  if n = 87 then 4 else
  if n = 90 then 13 else
  if n = 95 then 5 else
  if n = 100 then 5 else
  if n = 101 then 1 else
  if n = 103 then 2 else
  if n = 112 then 9 else
  if n = 115 then 3 else
  if n = 118 then 3 else
  if n = 122 then 1 else
  if n = 123 then 2 else
  if n = 128 then 3 else
  if n = 137 then 6 else
  if n = 138 then 13 else
  if n = 142 then 4 else
  if n = 143 then 8 else
  if n = 146 then 15 else
  if n = 147 then 4 else
  if n = 153 then 15 else
  if n = 166 then 15 else
  if n = 168 then 2 else
  if n = 173 then 5 else
  if n = 177 then 4 else
  if n = 178 then 3 else
  if n = 181 then 6 else
  if n = 182 then 4 else
  if n = 186 then 9 else
  if n = 188 then 7 else
  if n = 192 then 10 else
  if n = 206 then 11 else
  if n = 208 then 8 else
  if n = 213 then 7 else
  if n = 217 then 4 else
  if n = 220 then 18 else
  if n = 221 then 16 else
  if n = 230 then 13 else
  if n = 233 then 12 else
  if n = 238 then 5 else
  if n = 241 then 4 else
  if n = 243 then 2 else
  if n = 248 then 7 else
  if n = 255 then 8 else
  if n = 258 then 3 else
  if n = 261 then 16 else
  if n = 263 then 5 else
  if n = 268 then 2 else
  if n = 270 then 7 else
  if n = 276 then 6 else
  if n = 278 then 12 else
  if n = 282 then 5 else
  if n = 283 then 7 else
  if n = 287 then 4 else
  if n = 290 then 3 else
  if n = 292 then 1 else
  if n = 293 then 3 else
  if n = 296 then 4 else
  if n = 297 then 1 else
  if n = 298 then 2 else
  if n = 300 then 10 else
  if n = 311 then 1 else
  if n = 312 then 1 else
  if n = 313 then 20 else
  if n = 325 then 13 else
  if n = 331 then 21 else
  if n = 332 then 1 else
  if n = 333 then 2 else
  if n = 336 then 11 else
  if n = 338 then 25 else
  if n = 342 then 6 else
  0

private abbrev primeTest (p : ℕ) := 2 ≤ p ∧ p.minFac = p

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem certified : ∀ i : Fin 346, let n := i.val
    45 < n → primeTest (6*n+1) → ¬ primeTest (2*(6*n+1)-3) →
    0 < primeGapWitness n ∧ primeGapWitness n ≤ n ∧ primeTest (6*(n-primeGapWitness n)+1) ∧ primeTest (6*(n+primeGapWitness n)+1) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a072296_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hp hc
  obtain ⟨hd,hu,hl,hr⟩ := certified ⟨n,by omega⟩ hlo (Nat.prime_def_minFac.mp hp)
    (fun h => hc (Nat.prime_def_minFac.mpr h))
  exact ⟨primeGapWitness n,hd,hu,Nat.prime_def_minFac.mpr hl,Nat.prime_def_minFac.mpr hr⟩
