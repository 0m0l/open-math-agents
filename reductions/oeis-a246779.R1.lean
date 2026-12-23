import OMAStatements.S_oeis_a246779

/-! The certified first 171 terms identify the 23rd record as 40. Unboundedness makes the record values an infinite increasing sequence. The no-jumps hypothesis only involves earlier raw prime-root differences. -/

namespace PrimeRecordEuler
open OMA.S_oeis_a246779

lemma exact_floor (n p q v : ℕ) (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (hc : Nat.count Nat.Prime p=n-1) (hd : Nat.count Nat.Prime q=n)
    (lo : (p+v)^n ≤ p^(n+1)) (hi : p^(n+1) < (p+v+1)^n) : b n= (p:ℤ)+v-q := by
  have hp0 : (0:ℝ)<p := Nat.cast_pos.mpr hp.pos
  have hn0 : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hroot : ((p:ℝ)^(1+1/(n:ℝ)))^n = (p:ℝ)^(n+1) := by
    rw [← Real.rpow_natCast ((p:ℝ)^(1+1/(n:ℝ))) n,← Real.rpow_mul hp0.le,
      add_mul,one_mul,one_div_mul_cancel hn0.ne',← Nat.cast_add_one,Real.rpow_natCast]
  have flo : ⌊(p:ℝ)^(1+1/(n:ℝ))⌋ = (p:ℤ)+v := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor
    · by_contra! h
      have hlt := pow_lt_pow_left₀ h (Real.rpow_nonneg hp0.le _) hn.ne'
      rw [hroot] at hlt
      exact (not_lt_of_ge lo) (by exact_mod_cast hlt)
    · by_contra! h
      have hle := pow_le_pow_left₀ (show 0 ≤ (p:ℝ)+(v:ℝ)+1 by positivity) h n
      rw [hroot] at hle
      exact (not_le_of_gt hi) (by exact_mod_cast hle)
  have pp : prime n=p := by unfold prime; rw [←hc,Nat.nth_count hp]
  have pq : prime (n+1)=q := by unfold prime; rw [Nat.add_sub_cancel,←hd,Nat.nth_count hq]
  unfold b
  rw [pp,pq,flo]


lemma certify_successor (p q i : ℕ) (prev : p.Prime ∧ Nat.count Nat.Prime p=i) (hpq : p<q)
    (hq : q.Prime) (gap : Nat.count (fun k => Nat.Prime (p+1+k)) (q-p-1)=0) :
    q.Prime ∧ Nat.count Nat.Prime q=i+1 := by
  refine ⟨hq,?_⟩
  have eq : p+1+(q-p-1)=q := by omega
  rw [←eq,Nat.count_add,Nat.count_succ,if_pos prev.1,gap,Nat.add_zero,prev.2]
lemma pc1 : Nat.Prime 2 ∧ Nat.count Nat.Prime 2=0 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc2 : Nat.Prime 3 ∧ Nat.count Nat.Prime 3=1 := certify_successor 2 3 0 pc1 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc3 : Nat.Prime 5 ∧ Nat.count Nat.Prime 5=2 := certify_successor 3 5 1 pc2 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc4 : Nat.Prime 7 ∧ Nat.count Nat.Prime 7=3 := certify_successor 5 7 2 pc3 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc5 : Nat.Prime 11 ∧ Nat.count Nat.Prime 11=4 := certify_successor 7 11 3 pc4 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc6 : Nat.Prime 13 ∧ Nat.count Nat.Prime 13=5 := certify_successor 11 13 4 pc5 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc7 : Nat.Prime 17 ∧ Nat.count Nat.Prime 17=6 := certify_successor 13 17 5 pc6 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc8 : Nat.Prime 19 ∧ Nat.count Nat.Prime 19=7 := certify_successor 17 19 6 pc7 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc9 : Nat.Prime 23 ∧ Nat.count Nat.Prime 23=8 := certify_successor 19 23 7 pc8 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc10 : Nat.Prime 29 ∧ Nat.count Nat.Prime 29=9 := certify_successor 23 29 8 pc9 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc11 : Nat.Prime 31 ∧ Nat.count Nat.Prime 31=10 := certify_successor 29 31 9 pc10 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc12 : Nat.Prime 37 ∧ Nat.count Nat.Prime 37=11 := certify_successor 31 37 10 pc11 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc13 : Nat.Prime 41 ∧ Nat.count Nat.Prime 41=12 := certify_successor 37 41 11 pc12 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc14 : Nat.Prime 43 ∧ Nat.count Nat.Prime 43=13 := certify_successor 41 43 12 pc13 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc15 : Nat.Prime 47 ∧ Nat.count Nat.Prime 47=14 := certify_successor 43 47 13 pc14 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc16 : Nat.Prime 53 ∧ Nat.count Nat.Prime 53=15 := certify_successor 47 53 14 pc15 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc17 : Nat.Prime 59 ∧ Nat.count Nat.Prime 59=16 := certify_successor 53 59 15 pc16 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc18 : Nat.Prime 61 ∧ Nat.count Nat.Prime 61=17 := certify_successor 59 61 16 pc17 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc19 : Nat.Prime 67 ∧ Nat.count Nat.Prime 67=18 := certify_successor 61 67 17 pc18 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc20 : Nat.Prime 71 ∧ Nat.count Nat.Prime 71=19 := certify_successor 67 71 18 pc19 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc21 : Nat.Prime 73 ∧ Nat.count Nat.Prime 73=20 := certify_successor 71 73 19 pc20 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc22 : Nat.Prime 79 ∧ Nat.count Nat.Prime 79=21 := certify_successor 73 79 20 pc21 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc23 : Nat.Prime 83 ∧ Nat.count Nat.Prime 83=22 := certify_successor 79 83 21 pc22 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc24 : Nat.Prime 89 ∧ Nat.count Nat.Prime 89=23 := certify_successor 83 89 22 pc23 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc25 : Nat.Prime 97 ∧ Nat.count Nat.Prime 97=24 := certify_successor 89 97 23 pc24 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc26 : Nat.Prime 101 ∧ Nat.count Nat.Prime 101=25 := certify_successor 97 101 24 pc25 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc27 : Nat.Prime 103 ∧ Nat.count Nat.Prime 103=26 := certify_successor 101 103 25 pc26 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc28 : Nat.Prime 107 ∧ Nat.count Nat.Prime 107=27 := certify_successor 103 107 26 pc27 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc29 : Nat.Prime 109 ∧ Nat.count Nat.Prime 109=28 := certify_successor 107 109 27 pc28 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc30 : Nat.Prime 113 ∧ Nat.count Nat.Prime 113=29 := certify_successor 109 113 28 pc29 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc31 : Nat.Prime 127 ∧ Nat.count Nat.Prime 127=30 := certify_successor 113 127 29 pc30 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc32 : Nat.Prime 131 ∧ Nat.count Nat.Prime 131=31 := certify_successor 127 131 30 pc31 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc33 : Nat.Prime 137 ∧ Nat.count Nat.Prime 137=32 := certify_successor 131 137 31 pc32 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc34 : Nat.Prime 139 ∧ Nat.count Nat.Prime 139=33 := certify_successor 137 139 32 pc33 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc35 : Nat.Prime 149 ∧ Nat.count Nat.Prime 149=34 := certify_successor 139 149 33 pc34 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc36 : Nat.Prime 151 ∧ Nat.count Nat.Prime 151=35 := certify_successor 149 151 34 pc35 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc37 : Nat.Prime 157 ∧ Nat.count Nat.Prime 157=36 := certify_successor 151 157 35 pc36 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc38 : Nat.Prime 163 ∧ Nat.count Nat.Prime 163=37 := certify_successor 157 163 36 pc37 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc39 : Nat.Prime 167 ∧ Nat.count Nat.Prime 167=38 := certify_successor 163 167 37 pc38 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc40 : Nat.Prime 173 ∧ Nat.count Nat.Prime 173=39 := certify_successor 167 173 38 pc39 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc41 : Nat.Prime 179 ∧ Nat.count Nat.Prime 179=40 := certify_successor 173 179 39 pc40 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc42 : Nat.Prime 181 ∧ Nat.count Nat.Prime 181=41 := certify_successor 179 181 40 pc41 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc43 : Nat.Prime 191 ∧ Nat.count Nat.Prime 191=42 := certify_successor 181 191 41 pc42 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc44 : Nat.Prime 193 ∧ Nat.count Nat.Prime 193=43 := certify_successor 191 193 42 pc43 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc45 : Nat.Prime 197 ∧ Nat.count Nat.Prime 197=44 := certify_successor 193 197 43 pc44 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc46 : Nat.Prime 199 ∧ Nat.count Nat.Prime 199=45 := certify_successor 197 199 44 pc45 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc47 : Nat.Prime 211 ∧ Nat.count Nat.Prime 211=46 := certify_successor 199 211 45 pc46 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc48 : Nat.Prime 223 ∧ Nat.count Nat.Prime 223=47 := certify_successor 211 223 46 pc47 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc49 : Nat.Prime 227 ∧ Nat.count Nat.Prime 227=48 := certify_successor 223 227 47 pc48 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc50 : Nat.Prime 229 ∧ Nat.count Nat.Prime 229=49 := certify_successor 227 229 48 pc49 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc51 : Nat.Prime 233 ∧ Nat.count Nat.Prime 233=50 := certify_successor 229 233 49 pc50 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc52 : Nat.Prime 239 ∧ Nat.count Nat.Prime 239=51 := certify_successor 233 239 50 pc51 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc53 : Nat.Prime 241 ∧ Nat.count Nat.Prime 241=52 := certify_successor 239 241 51 pc52 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc54 : Nat.Prime 251 ∧ Nat.count Nat.Prime 251=53 := certify_successor 241 251 52 pc53 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc55 : Nat.Prime 257 ∧ Nat.count Nat.Prime 257=54 := certify_successor 251 257 53 pc54 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc56 : Nat.Prime 263 ∧ Nat.count Nat.Prime 263=55 := certify_successor 257 263 54 pc55 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc57 : Nat.Prime 269 ∧ Nat.count Nat.Prime 269=56 := certify_successor 263 269 55 pc56 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc58 : Nat.Prime 271 ∧ Nat.count Nat.Prime 271=57 := certify_successor 269 271 56 pc57 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc59 : Nat.Prime 277 ∧ Nat.count Nat.Prime 277=58 := certify_successor 271 277 57 pc58 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc60 : Nat.Prime 281 ∧ Nat.count Nat.Prime 281=59 := certify_successor 277 281 58 pc59 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc61 : Nat.Prime 283 ∧ Nat.count Nat.Prime 283=60 := certify_successor 281 283 59 pc60 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc62 : Nat.Prime 293 ∧ Nat.count Nat.Prime 293=61 := certify_successor 283 293 60 pc61 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc63 : Nat.Prime 307 ∧ Nat.count Nat.Prime 307=62 := certify_successor 293 307 61 pc62 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc64 : Nat.Prime 311 ∧ Nat.count Nat.Prime 311=63 := certify_successor 307 311 62 pc63 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc65 : Nat.Prime 313 ∧ Nat.count Nat.Prime 313=64 := certify_successor 311 313 63 pc64 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc66 : Nat.Prime 317 ∧ Nat.count Nat.Prime 317=65 := certify_successor 313 317 64 pc65 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc67 : Nat.Prime 331 ∧ Nat.count Nat.Prime 331=66 := certify_successor 317 331 65 pc66 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc68 : Nat.Prime 337 ∧ Nat.count Nat.Prime 337=67 := certify_successor 331 337 66 pc67 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc69 : Nat.Prime 347 ∧ Nat.count Nat.Prime 347=68 := certify_successor 337 347 67 pc68 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc70 : Nat.Prime 349 ∧ Nat.count Nat.Prime 349=69 := certify_successor 347 349 68 pc69 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc71 : Nat.Prime 353 ∧ Nat.count Nat.Prime 353=70 := certify_successor 349 353 69 pc70 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc72 : Nat.Prime 359 ∧ Nat.count Nat.Prime 359=71 := certify_successor 353 359 70 pc71 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc73 : Nat.Prime 367 ∧ Nat.count Nat.Prime 367=72 := certify_successor 359 367 71 pc72 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc74 : Nat.Prime 373 ∧ Nat.count Nat.Prime 373=73 := certify_successor 367 373 72 pc73 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc75 : Nat.Prime 379 ∧ Nat.count Nat.Prime 379=74 := certify_successor 373 379 73 pc74 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc76 : Nat.Prime 383 ∧ Nat.count Nat.Prime 383=75 := certify_successor 379 383 74 pc75 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc77 : Nat.Prime 389 ∧ Nat.count Nat.Prime 389=76 := certify_successor 383 389 75 pc76 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc78 : Nat.Prime 397 ∧ Nat.count Nat.Prime 397=77 := certify_successor 389 397 76 pc77 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc79 : Nat.Prime 401 ∧ Nat.count Nat.Prime 401=78 := certify_successor 397 401 77 pc78 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc80 : Nat.Prime 409 ∧ Nat.count Nat.Prime 409=79 := certify_successor 401 409 78 pc79 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc81 : Nat.Prime 419 ∧ Nat.count Nat.Prime 419=80 := certify_successor 409 419 79 pc80 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc82 : Nat.Prime 421 ∧ Nat.count Nat.Prime 421=81 := certify_successor 419 421 80 pc81 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc83 : Nat.Prime 431 ∧ Nat.count Nat.Prime 431=82 := certify_successor 421 431 81 pc82 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc84 : Nat.Prime 433 ∧ Nat.count Nat.Prime 433=83 := certify_successor 431 433 82 pc83 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc85 : Nat.Prime 439 ∧ Nat.count Nat.Prime 439=84 := certify_successor 433 439 83 pc84 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc86 : Nat.Prime 443 ∧ Nat.count Nat.Prime 443=85 := certify_successor 439 443 84 pc85 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc87 : Nat.Prime 449 ∧ Nat.count Nat.Prime 449=86 := certify_successor 443 449 85 pc86 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc88 : Nat.Prime 457 ∧ Nat.count Nat.Prime 457=87 := certify_successor 449 457 86 pc87 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc89 : Nat.Prime 461 ∧ Nat.count Nat.Prime 461=88 := certify_successor 457 461 87 pc88 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc90 : Nat.Prime 463 ∧ Nat.count Nat.Prime 463=89 := certify_successor 461 463 88 pc89 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc91 : Nat.Prime 467 ∧ Nat.count Nat.Prime 467=90 := certify_successor 463 467 89 pc90 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc92 : Nat.Prime 479 ∧ Nat.count Nat.Prime 479=91 := certify_successor 467 479 90 pc91 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc93 : Nat.Prime 487 ∧ Nat.count Nat.Prime 487=92 := certify_successor 479 487 91 pc92 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc94 : Nat.Prime 491 ∧ Nat.count Nat.Prime 491=93 := certify_successor 487 491 92 pc93 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc95 : Nat.Prime 499 ∧ Nat.count Nat.Prime 499=94 := certify_successor 491 499 93 pc94 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc96 : Nat.Prime 503 ∧ Nat.count Nat.Prime 503=95 := certify_successor 499 503 94 pc95 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc97 : Nat.Prime 509 ∧ Nat.count Nat.Prime 509=96 := certify_successor 503 509 95 pc96 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc98 : Nat.Prime 521 ∧ Nat.count Nat.Prime 521=97 := certify_successor 509 521 96 pc97 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc99 : Nat.Prime 523 ∧ Nat.count Nat.Prime 523=98 := certify_successor 521 523 97 pc98 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc100 : Nat.Prime 541 ∧ Nat.count Nat.Prime 541=99 := certify_successor 523 541 98 pc99 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc101 : Nat.Prime 547 ∧ Nat.count Nat.Prime 547=100 := certify_successor 541 547 99 pc100 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc102 : Nat.Prime 557 ∧ Nat.count Nat.Prime 557=101 := certify_successor 547 557 100 pc101 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc103 : Nat.Prime 563 ∧ Nat.count Nat.Prime 563=102 := certify_successor 557 563 101 pc102 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc104 : Nat.Prime 569 ∧ Nat.count Nat.Prime 569=103 := certify_successor 563 569 102 pc103 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc105 : Nat.Prime 571 ∧ Nat.count Nat.Prime 571=104 := certify_successor 569 571 103 pc104 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc106 : Nat.Prime 577 ∧ Nat.count Nat.Prime 577=105 := certify_successor 571 577 104 pc105 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc107 : Nat.Prime 587 ∧ Nat.count Nat.Prime 587=106 := certify_successor 577 587 105 pc106 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc108 : Nat.Prime 593 ∧ Nat.count Nat.Prime 593=107 := certify_successor 587 593 106 pc107 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc109 : Nat.Prime 599 ∧ Nat.count Nat.Prime 599=108 := certify_successor 593 599 107 pc108 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc110 : Nat.Prime 601 ∧ Nat.count Nat.Prime 601=109 := certify_successor 599 601 108 pc109 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc111 : Nat.Prime 607 ∧ Nat.count Nat.Prime 607=110 := certify_successor 601 607 109 pc110 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc112 : Nat.Prime 613 ∧ Nat.count Nat.Prime 613=111 := certify_successor 607 613 110 pc111 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc113 : Nat.Prime 617 ∧ Nat.count Nat.Prime 617=112 := certify_successor 613 617 111 pc112 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc114 : Nat.Prime 619 ∧ Nat.count Nat.Prime 619=113 := certify_successor 617 619 112 pc113 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc115 : Nat.Prime 631 ∧ Nat.count Nat.Prime 631=114 := certify_successor 619 631 113 pc114 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc116 : Nat.Prime 641 ∧ Nat.count Nat.Prime 641=115 := certify_successor 631 641 114 pc115 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc117 : Nat.Prime 643 ∧ Nat.count Nat.Prime 643=116 := certify_successor 641 643 115 pc116 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc118 : Nat.Prime 647 ∧ Nat.count Nat.Prime 647=117 := certify_successor 643 647 116 pc117 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc119 : Nat.Prime 653 ∧ Nat.count Nat.Prime 653=118 := certify_successor 647 653 117 pc118 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc120 : Nat.Prime 659 ∧ Nat.count Nat.Prime 659=119 := certify_successor 653 659 118 pc119 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc121 : Nat.Prime 661 ∧ Nat.count Nat.Prime 661=120 := certify_successor 659 661 119 pc120 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc122 : Nat.Prime 673 ∧ Nat.count Nat.Prime 673=121 := certify_successor 661 673 120 pc121 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc123 : Nat.Prime 677 ∧ Nat.count Nat.Prime 677=122 := certify_successor 673 677 121 pc122 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc124 : Nat.Prime 683 ∧ Nat.count Nat.Prime 683=123 := certify_successor 677 683 122 pc123 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc125 : Nat.Prime 691 ∧ Nat.count Nat.Prime 691=124 := certify_successor 683 691 123 pc124 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc126 : Nat.Prime 701 ∧ Nat.count Nat.Prime 701=125 := certify_successor 691 701 124 pc125 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc127 : Nat.Prime 709 ∧ Nat.count Nat.Prime 709=126 := certify_successor 701 709 125 pc126 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc128 : Nat.Prime 719 ∧ Nat.count Nat.Prime 719=127 := certify_successor 709 719 126 pc127 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc129 : Nat.Prime 727 ∧ Nat.count Nat.Prime 727=128 := certify_successor 719 727 127 pc128 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc130 : Nat.Prime 733 ∧ Nat.count Nat.Prime 733=129 := certify_successor 727 733 128 pc129 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc131 : Nat.Prime 739 ∧ Nat.count Nat.Prime 739=130 := certify_successor 733 739 129 pc130 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc132 : Nat.Prime 743 ∧ Nat.count Nat.Prime 743=131 := certify_successor 739 743 130 pc131 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc133 : Nat.Prime 751 ∧ Nat.count Nat.Prime 751=132 := certify_successor 743 751 131 pc132 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc134 : Nat.Prime 757 ∧ Nat.count Nat.Prime 757=133 := certify_successor 751 757 132 pc133 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc135 : Nat.Prime 761 ∧ Nat.count Nat.Prime 761=134 := certify_successor 757 761 133 pc134 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc136 : Nat.Prime 769 ∧ Nat.count Nat.Prime 769=135 := certify_successor 761 769 134 pc135 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc137 : Nat.Prime 773 ∧ Nat.count Nat.Prime 773=136 := certify_successor 769 773 135 pc136 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc138 : Nat.Prime 787 ∧ Nat.count Nat.Prime 787=137 := certify_successor 773 787 136 pc137 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc139 : Nat.Prime 797 ∧ Nat.count Nat.Prime 797=138 := certify_successor 787 797 137 pc138 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc140 : Nat.Prime 809 ∧ Nat.count Nat.Prime 809=139 := certify_successor 797 809 138 pc139 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc141 : Nat.Prime 811 ∧ Nat.count Nat.Prime 811=140 := certify_successor 809 811 139 pc140 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc142 : Nat.Prime 821 ∧ Nat.count Nat.Prime 821=141 := certify_successor 811 821 140 pc141 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc143 : Nat.Prime 823 ∧ Nat.count Nat.Prime 823=142 := certify_successor 821 823 141 pc142 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc144 : Nat.Prime 827 ∧ Nat.count Nat.Prime 827=143 := certify_successor 823 827 142 pc143 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc145 : Nat.Prime 829 ∧ Nat.count Nat.Prime 829=144 := certify_successor 827 829 143 pc144 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc146 : Nat.Prime 839 ∧ Nat.count Nat.Prime 839=145 := certify_successor 829 839 144 pc145 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc147 : Nat.Prime 853 ∧ Nat.count Nat.Prime 853=146 := certify_successor 839 853 145 pc146 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc148 : Nat.Prime 857 ∧ Nat.count Nat.Prime 857=147 := certify_successor 853 857 146 pc147 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc149 : Nat.Prime 859 ∧ Nat.count Nat.Prime 859=148 := certify_successor 857 859 147 pc148 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc150 : Nat.Prime 863 ∧ Nat.count Nat.Prime 863=149 := certify_successor 859 863 148 pc149 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc151 : Nat.Prime 877 ∧ Nat.count Nat.Prime 877=150 := certify_successor 863 877 149 pc150 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc152 : Nat.Prime 881 ∧ Nat.count Nat.Prime 881=151 := certify_successor 877 881 150 pc151 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc153 : Nat.Prime 883 ∧ Nat.count Nat.Prime 883=152 := certify_successor 881 883 151 pc152 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc154 : Nat.Prime 887 ∧ Nat.count Nat.Prime 887=153 := certify_successor 883 887 152 pc153 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc155 : Nat.Prime 907 ∧ Nat.count Nat.Prime 907=154 := certify_successor 887 907 153 pc154 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc156 : Nat.Prime 911 ∧ Nat.count Nat.Prime 911=155 := certify_successor 907 911 154 pc155 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc157 : Nat.Prime 919 ∧ Nat.count Nat.Prime 919=156 := certify_successor 911 919 155 pc156 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc158 : Nat.Prime 929 ∧ Nat.count Nat.Prime 929=157 := certify_successor 919 929 156 pc157 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc159 : Nat.Prime 937 ∧ Nat.count Nat.Prime 937=158 := certify_successor 929 937 157 pc158 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc160 : Nat.Prime 941 ∧ Nat.count Nat.Prime 941=159 := certify_successor 937 941 158 pc159 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc161 : Nat.Prime 947 ∧ Nat.count Nat.Prime 947=160 := certify_successor 941 947 159 pc160 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc162 : Nat.Prime 953 ∧ Nat.count Nat.Prime 953=161 := certify_successor 947 953 160 pc161 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc163 : Nat.Prime 967 ∧ Nat.count Nat.Prime 967=162 := certify_successor 953 967 161 pc162 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc164 : Nat.Prime 971 ∧ Nat.count Nat.Prime 971=163 := certify_successor 967 971 162 pc163 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc165 : Nat.Prime 977 ∧ Nat.count Nat.Prime 977=164 := certify_successor 971 977 163 pc164 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc166 : Nat.Prime 983 ∧ Nat.count Nat.Prime 983=165 := certify_successor 977 983 164 pc165 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc167 : Nat.Prime 991 ∧ Nat.count Nat.Prime 991=166 := certify_successor 983 991 165 pc166 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc168 : Nat.Prime 997 ∧ Nat.count Nat.Prime 997=167 := certify_successor 991 997 166 pc167 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc169 : Nat.Prime 1009 ∧ Nat.count Nat.Prime 1009=168 := certify_successor 997 1009 167 pc168 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc170 : Nat.Prime 1013 ∧ Nat.count Nat.Prime 1013=169 := certify_successor 1009 1013 168 pc169 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc171 : Nat.Prime 1019 ∧ Nat.count Nat.Prime 1019=170 := certify_successor 1013 1019 169 pc170 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma pc172 : Nat.Prime 1021 ∧ Nat.count Nat.Prime 1021=171 := certify_successor 1019 1021 170 pc171 (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma prefix_certificate : ∃ (V : ℕ→ℤ) (C : ℕ→ℕ), (∀ n, 2≤n → n≤171 → b n=V n) ∧
    (∀ v : Fin 41, 2≤C v.val ∧ C v.val≤171 ∧ (v.val:ℤ)≤V (C v.val) ∧
      ∀ j : Fin 172, 2≤j.val → j.val<C v.val → V j.val < (v.val:ℤ)) ∧
    Nat.count (fun v => V (C v) = (v:ℤ)) 40=22 ∧ V (C 40)=40 := by
  let V : ℕ→ℤ := fun n => ([0, 1, 0, 1, 0, 4, 2, 6, 4, 3, 9, 5, 8, 11, 9, 7, 8, 13, 9, 12, 14, 10, 13, 11, 10, 15, 17, 15, 17, 15, 5, 17, 15, 20, 11, 20, 16, 16, 19, 17, 17, 22, 13, 22, 20, 22, 12, 13, 22, 24, 22, 20, 24, 16, 21, 21, 21, 25, 21, 23, 25, 17, 14, 25, 27, 24, 14, 23, 20, 28, 26, 24, 22, 24, 25, 27, 25, 23, 27, 23, 21, 30, 22, 30, 26, 28, 26, 24, 28, 30, 28, 20, 25, 29, 25, 29, 27, 21, 32, 16, 29, 25, 29, 29, 33, 29, 25, 30, 30, 34, 29, 30, 32, 34, 23, 26, 34, 32, 30, 30, 34, 24, 32, 30, 28, 27, 29, 27, 29, 32, 32, 34, 30, 32, 34, 30, 34, 24, 28, 27, 37, 29, 37, 35, 37, 29, 25, 36, 38, 35, 25, 36, 38, 36, 19, 36, 32, 30, 33, 37, 35, 35, 27, 37, 35, 35, 33, 35, 29, 38, 36, 40] : List ℤ).getD n 0
  let C : ℕ→ℕ := fun v => ([2, 3, 5, 5, 5, 7, 7, 10, 10, 10, 13, 13, 17, 17, 20, 25, 26, 26, 33, 33, 33, 41, 41, 49, 49, 57, 64, 64, 69, 81, 81, 98, 98, 104, 109, 140, 140, 140, 148, 171, 171] : List ℕ).getD v 0
  refine ⟨V,C,?_,by decide +kernel,by decide +kernel,by decide⟩
  intro n hn hn'
  interval_cases n
  · exact exact_floor 2 3 5 2 (by decide) pc2.1 pc3.1 pc2.2 pc3.2 (by decide) (by decide)
  · exact exact_floor 3 5 7 3 (by decide) pc3.1 pc4.1 pc3.2 pc4.2 (by decide) (by decide)
  · exact exact_floor 4 7 11 4 (by decide) pc4.1 pc5.1 pc4.2 pc5.2 (by decide) (by decide)
  · exact exact_floor 5 11 13 6 (by decide) pc5.1 pc6.1 pc5.2 pc6.2 (by decide) (by decide)
  · exact exact_floor 6 13 17 6 (by decide) pc6.1 pc7.1 pc6.2 pc7.2 (by decide) (by decide)
  · exact exact_floor 7 17 19 8 (by decide) pc7.1 pc8.1 pc7.2 pc8.2 (by decide) (by decide)
  · exact exact_floor 8 19 23 8 (by decide) pc8.1 pc9.1 pc8.2 pc9.2 (by decide) (by decide)
  · exact exact_floor 9 23 29 9 (by decide) pc9.1 pc10.1 pc9.2 pc10.2 (by decide) (by decide)
  · exact exact_floor 10 29 31 11 (by decide) pc10.1 pc11.1 pc10.2 pc11.2 (by decide) (by decide)
  · exact exact_floor 11 31 37 11 (by decide) pc11.1 pc12.1 pc11.2 pc12.2 (by decide) (by decide)
  · exact exact_floor 12 37 41 12 (by decide) pc12.1 pc13.1 pc12.2 pc13.2 (by decide) (by decide)
  · exact exact_floor 13 41 43 13 (by decide) pc13.1 pc14.1 pc13.2 pc14.2 (by decide) (by decide)
  · exact exact_floor 14 43 47 13 (by decide) pc14.1 pc15.1 pc14.2 pc15.2 (by decide) (by decide)
  · exact exact_floor 15 47 53 13 (by decide) pc15.1 pc16.1 pc15.2 pc16.2 (by decide) (by decide)
  · exact exact_floor 16 53 59 14 (by decide) pc16.1 pc17.1 pc16.2 pc17.2 (by decide) (by decide)
  · exact exact_floor 17 59 61 15 (by decide) pc17.1 pc18.1 pc17.2 pc18.2 (by decide) (by decide)
  · exact exact_floor 18 61 67 15 (by decide) pc18.1 pc19.1 pc18.2 pc19.2 (by decide) (by decide)
  · exact exact_floor 19 67 71 16 (by decide) pc19.1 pc20.1 pc19.2 pc20.2 (by decide) (by decide)
  · exact exact_floor 20 71 73 16 (by decide) pc20.1 pc21.1 pc20.2 pc21.2 (by decide) (by decide)
  · exact exact_floor 21 73 79 16 (by decide) pc21.1 pc22.1 pc21.2 pc22.2 (by decide) (by decide)
  · exact exact_floor 22 79 83 17 (by decide) pc22.1 pc23.1 pc22.2 pc23.2 (by decide) (by decide)
  · exact exact_floor 23 83 89 17 (by decide) pc23.1 pc24.1 pc23.2 pc24.2 (by decide) (by decide)
  · exact exact_floor 24 89 97 18 (by decide) pc24.1 pc25.1 pc24.2 pc25.2 (by decide) (by decide)
  · exact exact_floor 25 97 101 19 (by decide) pc25.1 pc26.1 pc25.2 pc26.2 (by decide) (by decide)
  · exact exact_floor 26 101 103 19 (by decide) pc26.1 pc27.1 pc26.2 pc27.2 (by decide) (by decide)
  · exact exact_floor 27 103 107 19 (by decide) pc27.1 pc28.1 pc27.2 pc28.2 (by decide) (by decide)
  · exact exact_floor 28 107 109 19 (by decide) pc28.1 pc29.1 pc28.2 pc29.2 (by decide) (by decide)
  · exact exact_floor 29 109 113 19 (by decide) pc29.1 pc30.1 pc29.2 pc30.2 (by decide) (by decide)
  · exact exact_floor 30 113 127 19 (by decide) pc30.1 pc31.1 pc30.2 pc31.2 (by decide) (by decide)
  · exact exact_floor 31 127 131 21 (by decide) pc31.1 pc32.1 pc31.2 pc32.2 (by decide) (by decide)
  · exact exact_floor 32 131 137 21 (by decide) pc32.1 pc33.1 pc32.2 pc33.2 (by decide) (by decide)
  · exact exact_floor 33 137 139 22 (by decide) pc33.1 pc34.1 pc33.2 pc34.2 (by decide) (by decide)
  · exact exact_floor 34 139 149 21 (by decide) pc34.1 pc35.1 pc34.2 pc35.2 (by decide) (by decide)
  · exact exact_floor 35 149 151 22 (by decide) pc35.1 pc36.1 pc35.2 pc36.2 (by decide) (by decide)
  · exact exact_floor 36 151 157 22 (by decide) pc36.1 pc37.1 pc36.2 pc37.2 (by decide) (by decide)
  · exact exact_floor 37 157 163 22 (by decide) pc37.1 pc38.1 pc37.2 pc38.2 (by decide) (by decide)
  · exact exact_floor 38 163 167 23 (by decide) pc38.1 pc39.1 pc38.2 pc39.2 (by decide) (by decide)
  · exact exact_floor 39 167 173 23 (by decide) pc39.1 pc40.1 pc39.2 pc40.2 (by decide) (by decide)
  · exact exact_floor 40 173 179 23 (by decide) pc40.1 pc41.1 pc40.2 pc41.2 (by decide) (by decide)
  · exact exact_floor 41 179 181 24 (by decide) pc41.1 pc42.1 pc41.2 pc42.2 (by decide) (by decide)
  · exact exact_floor 42 181 191 23 (by decide) pc42.1 pc43.1 pc42.2 pc43.2 (by decide) (by decide)
  · exact exact_floor 43 191 193 24 (by decide) pc43.1 pc44.1 pc43.2 pc44.2 (by decide) (by decide)
  · exact exact_floor 44 193 197 24 (by decide) pc44.1 pc45.1 pc44.2 pc45.2 (by decide) (by decide)
  · exact exact_floor 45 197 199 24 (by decide) pc45.1 pc46.1 pc45.2 pc46.2 (by decide) (by decide)
  · exact exact_floor 46 199 211 24 (by decide) pc46.1 pc47.1 pc46.2 pc47.2 (by decide) (by decide)
  · exact exact_floor 47 211 223 25 (by decide) pc47.1 pc48.1 pc47.2 pc48.2 (by decide) (by decide)
  · exact exact_floor 48 223 227 26 (by decide) pc48.1 pc49.1 pc48.2 pc49.2 (by decide) (by decide)
  · exact exact_floor 49 227 229 26 (by decide) pc49.1 pc50.1 pc49.2 pc50.2 (by decide) (by decide)
  · exact exact_floor 50 229 233 26 (by decide) pc50.1 pc51.1 pc50.2 pc51.2 (by decide) (by decide)
  · exact exact_floor 51 233 239 26 (by decide) pc51.1 pc52.1 pc51.2 pc52.2 (by decide) (by decide)
  · exact exact_floor 52 239 241 26 (by decide) pc52.1 pc53.1 pc52.2 pc53.2 (by decide) (by decide)
  · exact exact_floor 53 241 251 26 (by decide) pc53.1 pc54.1 pc53.2 pc54.2 (by decide) (by decide)
  · exact exact_floor 54 251 257 27 (by decide) pc54.1 pc55.1 pc54.2 pc55.2 (by decide) (by decide)
  · exact exact_floor 55 257 263 27 (by decide) pc55.1 pc56.1 pc55.2 pc56.2 (by decide) (by decide)
  · exact exact_floor 56 263 269 27 (by decide) pc56.1 pc57.1 pc56.2 pc57.2 (by decide) (by decide)
  · exact exact_floor 57 269 271 27 (by decide) pc57.1 pc58.1 pc57.2 pc58.2 (by decide) (by decide)
  · exact exact_floor 58 271 277 27 (by decide) pc58.1 pc59.1 pc58.2 pc59.2 (by decide) (by decide)
  · exact exact_floor 59 277 281 27 (by decide) pc59.1 pc60.1 pc59.2 pc60.2 (by decide) (by decide)
  · exact exact_floor 60 281 283 27 (by decide) pc60.1 pc61.1 pc60.2 pc61.2 (by decide) (by decide)
  · exact exact_floor 61 283 293 27 (by decide) pc61.1 pc62.1 pc61.2 pc62.2 (by decide) (by decide)
  · exact exact_floor 62 293 307 28 (by decide) pc62.1 pc63.1 pc62.2 pc63.2 (by decide) (by decide)
  · exact exact_floor 63 307 311 29 (by decide) pc63.1 pc64.1 pc63.2 pc64.2 (by decide) (by decide)
  · exact exact_floor 64 311 313 29 (by decide) pc64.1 pc65.1 pc64.2 pc65.2 (by decide) (by decide)
  · exact exact_floor 65 313 317 28 (by decide) pc65.1 pc66.1 pc65.2 pc66.2 (by decide) (by decide)
  · exact exact_floor 66 317 331 28 (by decide) pc66.1 pc67.1 pc66.2 pc67.2 (by decide) (by decide)
  · exact exact_floor 67 331 337 29 (by decide) pc67.1 pc68.1 pc67.2 pc68.2 (by decide) (by decide)
  · exact exact_floor 68 337 347 30 (by decide) pc68.1 pc69.1 pc68.2 pc69.2 (by decide) (by decide)
  · exact exact_floor 69 347 349 30 (by decide) pc69.1 pc70.1 pc69.2 pc70.2 (by decide) (by decide)
  · exact exact_floor 70 349 353 30 (by decide) pc70.1 pc71.1 pc70.2 pc71.2 (by decide) (by decide)
  · exact exact_floor 71 353 359 30 (by decide) pc71.1 pc72.1 pc71.2 pc72.2 (by decide) (by decide)
  · exact exact_floor 72 359 367 30 (by decide) pc72.1 pc73.1 pc72.2 pc73.2 (by decide) (by decide)
  · exact exact_floor 73 367 373 30 (by decide) pc73.1 pc74.1 pc73.2 pc74.2 (by decide) (by decide)
  · exact exact_floor 74 373 379 31 (by decide) pc74.1 pc75.1 pc74.2 pc75.2 (by decide) (by decide)
  · exact exact_floor 75 379 383 31 (by decide) pc75.1 pc76.1 pc75.2 pc76.2 (by decide) (by decide)
  · exact exact_floor 76 383 389 31 (by decide) pc76.1 pc77.1 pc76.2 pc77.2 (by decide) (by decide)
  · exact exact_floor 77 389 397 31 (by decide) pc77.1 pc78.1 pc77.2 pc78.2 (by decide) (by decide)
  · exact exact_floor 78 397 401 31 (by decide) pc78.1 pc79.1 pc78.2 pc79.2 (by decide) (by decide)
  · exact exact_floor 79 401 409 31 (by decide) pc79.1 pc80.1 pc79.2 pc80.2 (by decide) (by decide)
  · exact exact_floor 80 409 419 31 (by decide) pc80.1 pc81.1 pc80.2 pc81.2 (by decide) (by decide)
  · exact exact_floor 81 419 421 32 (by decide) pc81.1 pc82.1 pc81.2 pc82.2 (by decide) (by decide)
  · exact exact_floor 82 421 431 32 (by decide) pc82.1 pc83.1 pc82.2 pc83.2 (by decide) (by decide)
  · exact exact_floor 83 431 433 32 (by decide) pc83.1 pc84.1 pc83.2 pc84.2 (by decide) (by decide)
  · exact exact_floor 84 433 439 32 (by decide) pc84.1 pc85.1 pc84.2 pc85.2 (by decide) (by decide)
  · exact exact_floor 85 439 443 32 (by decide) pc85.1 pc86.1 pc85.2 pc86.2 (by decide) (by decide)
  · exact exact_floor 86 443 449 32 (by decide) pc86.1 pc87.1 pc86.2 pc87.2 (by decide) (by decide)
  · exact exact_floor 87 449 457 32 (by decide) pc87.1 pc88.1 pc87.2 pc88.2 (by decide) (by decide)
  · exact exact_floor 88 457 461 32 (by decide) pc88.1 pc89.1 pc88.2 pc89.2 (by decide) (by decide)
  · exact exact_floor 89 461 463 32 (by decide) pc89.1 pc90.1 pc89.2 pc90.2 (by decide) (by decide)
  · exact exact_floor 90 463 467 32 (by decide) pc90.1 pc91.1 pc90.2 pc91.2 (by decide) (by decide)
  · exact exact_floor 91 467 479 32 (by decide) pc91.1 pc92.1 pc91.2 pc92.2 (by decide) (by decide)
  · exact exact_floor 92 479 487 33 (by decide) pc92.1 pc93.1 pc92.2 pc93.2 (by decide) (by decide)
  · exact exact_floor 93 487 491 33 (by decide) pc93.1 pc94.1 pc93.2 pc94.2 (by decide) (by decide)
  · exact exact_floor 94 491 499 33 (by decide) pc94.1 pc95.1 pc94.2 pc95.2 (by decide) (by decide)
  · exact exact_floor 95 499 503 33 (by decide) pc95.1 pc96.1 pc95.2 pc96.2 (by decide) (by decide)
  · exact exact_floor 96 503 509 33 (by decide) pc96.1 pc97.1 pc96.2 pc97.2 (by decide) (by decide)
  · exact exact_floor 97 509 521 33 (by decide) pc97.1 pc98.1 pc97.2 pc98.2 (by decide) (by decide)
  · exact exact_floor 98 521 523 34 (by decide) pc98.1 pc99.1 pc98.2 pc99.2 (by decide) (by decide)
  · exact exact_floor 99 523 541 34 (by decide) pc99.1 pc100.1 pc99.2 pc100.2 (by decide) (by decide)
  · exact exact_floor 100 541 547 35 (by decide) pc100.1 pc101.1 pc100.2 pc101.2 (by decide) (by decide)
  · exact exact_floor 101 547 557 35 (by decide) pc101.1 pc102.1 pc101.2 pc102.2 (by decide) (by decide)
  · exact exact_floor 102 557 563 35 (by decide) pc102.1 pc103.1 pc102.2 pc103.2 (by decide) (by decide)
  · exact exact_floor 103 563 569 35 (by decide) pc103.1 pc104.1 pc103.2 pc104.2 (by decide) (by decide)
  · exact exact_floor 104 569 571 35 (by decide) pc104.1 pc105.1 pc104.2 pc105.2 (by decide) (by decide)
  · exact exact_floor 105 571 577 35 (by decide) pc105.1 pc106.1 pc105.2 pc106.2 (by decide) (by decide)
  · exact exact_floor 106 577 587 35 (by decide) pc106.1 pc107.1 pc106.2 pc107.2 (by decide) (by decide)
  · exact exact_floor 107 587 593 36 (by decide) pc107.1 pc108.1 pc107.2 pc108.2 (by decide) (by decide)
  · exact exact_floor 108 593 599 36 (by decide) pc108.1 pc109.1 pc108.2 pc109.2 (by decide) (by decide)
  · exact exact_floor 109 599 601 36 (by decide) pc109.1 pc110.1 pc109.2 pc110.2 (by decide) (by decide)
  · exact exact_floor 110 601 607 35 (by decide) pc110.1 pc111.1 pc110.2 pc111.2 (by decide) (by decide)
  · exact exact_floor 111 607 613 36 (by decide) pc111.1 pc112.1 pc111.2 pc112.2 (by decide) (by decide)
  · exact exact_floor 112 613 617 36 (by decide) pc112.1 pc113.1 pc112.2 pc113.2 (by decide) (by decide)
  · exact exact_floor 113 617 619 36 (by decide) pc113.1 pc114.1 pc113.2 pc114.2 (by decide) (by decide)
  · exact exact_floor 114 619 631 35 (by decide) pc114.1 pc115.1 pc114.2 pc115.2 (by decide) (by decide)
  · exact exact_floor 115 631 641 36 (by decide) pc115.1 pc116.1 pc115.2 pc116.2 (by decide) (by decide)
  · exact exact_floor 116 641 643 36 (by decide) pc116.1 pc117.1 pc116.2 pc117.2 (by decide) (by decide)
  · exact exact_floor 117 643 647 36 (by decide) pc117.1 pc118.1 pc117.2 pc118.2 (by decide) (by decide)
  · exact exact_floor 118 647 653 36 (by decide) pc118.1 pc119.1 pc118.2 pc119.2 (by decide) (by decide)
  · exact exact_floor 119 653 659 36 (by decide) pc119.1 pc120.1 pc119.2 pc120.2 (by decide) (by decide)
  · exact exact_floor 120 659 661 36 (by decide) pc120.1 pc121.1 pc120.2 pc121.2 (by decide) (by decide)
  · exact exact_floor 121 661 673 36 (by decide) pc121.1 pc122.1 pc121.2 pc122.2 (by decide) (by decide)
  · exact exact_floor 122 673 677 36 (by decide) pc122.1 pc123.1 pc122.2 pc123.2 (by decide) (by decide)
  · exact exact_floor 123 677 683 36 (by decide) pc123.1 pc124.1 pc123.2 pc124.2 (by decide) (by decide)
  · exact exact_floor 124 683 691 36 (by decide) pc124.1 pc125.1 pc124.2 pc125.2 (by decide) (by decide)
  · exact exact_floor 125 691 701 37 (by decide) pc125.1 pc126.1 pc125.2 pc126.2 (by decide) (by decide)
  · exact exact_floor 126 701 709 37 (by decide) pc126.1 pc127.1 pc126.2 pc127.2 (by decide) (by decide)
  · exact exact_floor 127 709 719 37 (by decide) pc127.1 pc128.1 pc127.2 pc128.2 (by decide) (by decide)
  · exact exact_floor 128 719 727 37 (by decide) pc128.1 pc129.1 pc128.2 pc129.2 (by decide) (by decide)
  · exact exact_floor 129 727 733 38 (by decide) pc129.1 pc130.1 pc129.2 pc130.2 (by decide) (by decide)
  · exact exact_floor 130 733 739 38 (by decide) pc130.1 pc131.1 pc130.2 pc131.2 (by decide) (by decide)
  · exact exact_floor 131 739 743 38 (by decide) pc131.1 pc132.1 pc131.2 pc132.2 (by decide) (by decide)
  · exact exact_floor 132 743 751 38 (by decide) pc132.1 pc133.1 pc132.2 pc133.2 (by decide) (by decide)
  · exact exact_floor 133 751 757 38 (by decide) pc133.1 pc134.1 pc133.2 pc134.2 (by decide) (by decide)
  · exact exact_floor 134 757 761 38 (by decide) pc134.1 pc135.1 pc134.2 pc135.2 (by decide) (by decide)
  · exact exact_floor 135 761 769 38 (by decide) pc135.1 pc136.1 pc135.2 pc136.2 (by decide) (by decide)
  · exact exact_floor 136 769 773 38 (by decide) pc136.1 pc137.1 pc136.2 pc137.2 (by decide) (by decide)
  · exact exact_floor 137 773 787 38 (by decide) pc137.1 pc138.1 pc137.2 pc138.2 (by decide) (by decide)
  · exact exact_floor 138 787 797 38 (by decide) pc138.1 pc139.1 pc138.2 pc139.2 (by decide) (by decide)
  · exact exact_floor 139 797 809 39 (by decide) pc139.1 pc140.1 pc139.2 pc140.2 (by decide) (by decide)
  · exact exact_floor 140 809 811 39 (by decide) pc140.1 pc141.1 pc140.2 pc141.2 (by decide) (by decide)
  · exact exact_floor 141 811 821 39 (by decide) pc141.1 pc142.1 pc141.2 pc142.2 (by decide) (by decide)
  · exact exact_floor 142 821 823 39 (by decide) pc142.1 pc143.1 pc142.2 pc143.2 (by decide) (by decide)
  · exact exact_floor 143 823 827 39 (by decide) pc143.1 pc144.1 pc143.2 pc144.2 (by decide) (by decide)
  · exact exact_floor 144 827 829 39 (by decide) pc144.1 pc145.1 pc144.2 pc145.2 (by decide) (by decide)
  · exact exact_floor 145 829 839 39 (by decide) pc145.1 pc146.1 pc145.2 pc146.2 (by decide) (by decide)
  · exact exact_floor 146 839 853 39 (by decide) pc146.1 pc147.1 pc146.2 pc147.2 (by decide) (by decide)
  · exact exact_floor 147 853 857 40 (by decide) pc147.1 pc148.1 pc147.2 pc148.2 (by decide) (by decide)
  · exact exact_floor 148 857 859 40 (by decide) pc148.1 pc149.1 pc148.2 pc149.2 (by decide) (by decide)
  · exact exact_floor 149 859 863 39 (by decide) pc149.1 pc150.1 pc149.2 pc150.2 (by decide) (by decide)
  · exact exact_floor 150 863 877 39 (by decide) pc150.1 pc151.1 pc150.2 pc151.2 (by decide) (by decide)
  · exact exact_floor 151 877 881 40 (by decide) pc151.1 pc152.1 pc151.2 pc152.2 (by decide) (by decide)
  · exact exact_floor 152 881 883 40 (by decide) pc152.1 pc153.1 pc152.2 pc153.2 (by decide) (by decide)
  · exact exact_floor 153 883 887 40 (by decide) pc153.1 pc154.1 pc153.2 pc154.2 (by decide) (by decide)
  · exact exact_floor 154 887 907 39 (by decide) pc154.1 pc155.1 pc154.2 pc155.2 (by decide) (by decide)
  · exact exact_floor 155 907 911 40 (by decide) pc155.1 pc156.1 pc155.2 pc156.2 (by decide) (by decide)
  · exact exact_floor 156 911 919 40 (by decide) pc156.1 pc157.1 pc156.2 pc157.2 (by decide) (by decide)
  · exact exact_floor 157 919 929 40 (by decide) pc157.1 pc158.1 pc157.2 pc158.2 (by decide) (by decide)
  · exact exact_floor 158 929 937 41 (by decide) pc158.1 pc159.1 pc158.2 pc159.2 (by decide) (by decide)
  · exact exact_floor 159 937 941 41 (by decide) pc159.1 pc160.1 pc159.2 pc160.2 (by decide) (by decide)
  · exact exact_floor 160 941 947 41 (by decide) pc160.1 pc161.1 pc160.2 pc161.2 (by decide) (by decide)
  · exact exact_floor 161 947 953 41 (by decide) pc161.1 pc162.1 pc161.2 pc162.2 (by decide) (by decide)
  · exact exact_floor 162 953 967 41 (by decide) pc162.1 pc163.1 pc162.2 pc163.2 (by decide) (by decide)
  · exact exact_floor 163 967 971 41 (by decide) pc163.1 pc164.1 pc163.2 pc164.2 (by decide) (by decide)
  · exact exact_floor 164 971 977 41 (by decide) pc164.1 pc165.1 pc164.2 pc165.2 (by decide) (by decide)
  · exact exact_floor 165 977 983 41 (by decide) pc165.1 pc166.1 pc165.2 pc166.2 (by decide) (by decide)
  · exact exact_floor 166 983 991 41 (by decide) pc166.1 pc167.1 pc166.2 pc167.2 (by decide) (by decide)
  · exact exact_floor 167 991 997 41 (by decide) pc167.1 pc168.1 pc167.2 pc168.2 (by decide) (by decide)
  · exact exact_floor 168 997 1009 41 (by decide) pc168.1 pc169.1 pc168.2 pc169.2 (by decide) (by decide)
  · exact exact_floor 169 1009 1013 42 (by decide) pc169.1 pc170.1 pc169.2 pc170.2 (by decide) (by decide)
  · exact exact_floor 170 1013 1019 42 (by decide) pc170.1 pc171.1 pc170.2 pc171.2 (by decide) (by decide)
  · exact exact_floor 171 1019 1021 42 (by decide) pc171.1 pc172.1 pc171.2 pc172.2 (by decide) (by decide)

theorem first_consecutive_record : a 23=40 := by
  classical
  obtain ⟨V,C,table,cross,count,mem⟩ := prefix_certificate
  have iff40 : ∀ v : ℕ, v≤40 → (IsRecordValue v ↔ V (C v)=(v:ℤ)) := by
    intro v hv
    obtain ⟨hC,hC',hit,prior⟩ := cross ⟨v,by omega⟩
    change 2≤C v at hC
    change C v ≤ 171 at hC'
    change (v:ℤ) ≤ V (C v) at hit
    have eqC := table (C v) hC hC'
    constructor
    · rintro ⟨k,hk,he,early⟩
      have eqk : k=C v := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with lt|gt
        · have ph := prior ⟨k,by omega⟩ hk lt
          change V k < (v:ℤ) at ph
          rw [←table k hk (by omega)] at ph
          omega
        · have ph := early (C v) hC gt
          omega
      rwa [←eqC,←eqk]
    · intro hitEq
      refine ⟨C v,hC,eqC.trans hitEq,?_⟩
      intro j hj hjk
      rw [table j hj (by omega)]
      exact prior ⟨j,by omega⟩ hj hjk
  have c : Nat.count IsRecordValue 40=22 := by
    have h : Nat.count IsRecordValue 40 = Nat.count (fun v => V (C v)=(v:ℤ)) 40 := by
      apply Nat.le_antisymm
      · apply Nat.count_mono_left
        exact fun n hn h => (iff40 n (by omega)).mp h
      · apply Nat.count_mono_left
        exact fun n hn h => (iff40 n (by omega)).mpr h
    rw [h]
    exact count
  have hr : IsRecordValue 40 := (iff40 40 (by decide)).mpr mem
  change Nat.nth IsRecordValue 22=40
  rw [←c,Nat.nth_count hr]
end PrimeRecordEuler
namespace PrimeRecordEuler
open OMA.S_oeis_a246779

lemma infinite_records (above : ∀ v N : ℕ, ∃ n : ℕ, N≤n ∧ (v:ℤ)<b n) :
    (Set.ofPred IsRecordValue).Infinite := by
  classical
  apply Set.infinite_of_forall_exists_gt
  intro v
  obtain ⟨n,hn,hnv⟩ := above v 2
  have existsk : ∃ k : ℕ, 2≤k ∧ (v:ℤ)<b k := ⟨n,hn,hnv⟩
  let k := Nat.find existsk
  have h := Nat.find_spec existsk
  change 2≤k ∧ (v:ℤ)<b k at h
  have hnon : 0 ≤ b k := by omega
  have hval : ((b k).toNat:ℤ) = b k := Int.toNat_of_nonneg hnon
  refine ⟨(b k).toNat,⟨k,h.1,hval.symm,?_⟩,by omega⟩
  intro j hj hjk
  have hprev := Nat.find_min existsk hjk
  omega

theorem record_lower_bound (base : a 23=40)
    (above : ∀ v N : ℕ, ∃ n : ℕ, N≤n ∧ (v:ℤ)<b n) :
    ∀ n : ℕ, 22<n → n+17≤a n := by
  intro n hn
  have inf := infinite_records above
  have hs := (Nat.nth_strictMono inf).add_le_nat (n-23) 22
  change Nat.nth IsRecordValue 22=40 at base
  rw [base] at hs
  change n+17 ≤ Nat.nth IsRecordValue (n-1)
  rw [show n-1=(n-23)+22 by omega]
  omega

end PrimeRecordEuler

namespace OMA.R_oeis_a246779_R1
open OMA.S_oeis_a246779

/-- The underlying prime-root differences are unbounded along every tail. -/
def H1 : Prop := ∀ v N : ℕ, ∃ n : ℕ, N≤n ∧ (v:ℤ)<b n

/-- Before each value above 40, some previous term lies at least one below that value. -/
def H2 : Prop := ∀ k : ℕ, 2≤k → 40<b k → ∃ j : ℕ, 2≤j ∧ j<k ∧ b k ≤ b j+1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a246779.main := by
  classical
  intro above controlled
  have inf := PrimeRecordEuler.infinite_records above
  have base := PrimeRecordEuler.first_consecutive_record
  change Nat.nth IsRecordValue 22=40 at base
  have c0 : Nat.count IsRecordValue 40=22 := by
    rw [←base,Nat.count_nth_of_infinite inf]
  have all : ∀ v : ℕ, 40≤v → IsRecordValue v := by
    intro v hv
    by_cases heq : v=40
    · rw [heq,←base]
      exact Nat.nth_mem_of_infinite inf 22
    obtain ⟨m,hm,hmv⟩ := above (v-1) 2
    have existsk : ∃ j : ℕ, 2≤j ∧ ((v-1:ℕ):ℤ)<b j := ⟨m,hm,hmv⟩
    let k := Nat.find existsk
    have h := Nat.find_spec existsk
    change 2≤k ∧ ((v-1:ℕ):ℤ)<b k at h
    obtain ⟨j,hj,hjk,hval⟩ := controlled k h.1 (by omega)
    have hjprev := Nat.find_min existsk hjk
    have hvk : b k=(v:ℤ) := by omega
    refine ⟨k,h.1,hvk,?_⟩
    intro i hi hik
    have := Nat.find_min existsk hik
    omega
  have count : ∀ t : ℕ, Nat.count IsRecordValue (40+t)=22+t := by
    intro t
    induction t with
    | zero => exact c0
    | succ t ih =>
      rw [←Nat.add_assoc,Nat.count_succ,if_pos (all (40+t) (by omega)),ih]
      omega
  intro n hn
  let v := n+17
  have vp : IsRecordValue v := all v (by dsimp only [v]; omega)
  have hc : Nat.count IsRecordValue v=n-1 := by
    have eq : v=40+(n-23) := by dsimp [v]; omega
    rw [eq,count]
    omega
  change Nat.nth IsRecordValue (n-1)=v
  rw [←hc,Nat.nth_count vp]

end OMA.R_oeis_a246779_R1
