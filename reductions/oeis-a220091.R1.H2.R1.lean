import OMAReductions.R_oeis_a220091_R1
import Mathlib

/-
  Every even n with 8270 < n ≤ 8570 is p + q with p, q, 6q-1, 6q+1 prime and q < p.
  The leftover is every n > 8570.
-/

namespace OMA.R_oeis_a220091_R1_H2_R1

private theorem exists_8271 (hc : (Even 8271 ∧ 8070 ≤ 8271) ∨ (Odd 8271 ∧ 18680 ≤ 8271)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8271 = p + q + (8271 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8272 (_ : (Even 8272 ∧ 8070 ≤ 8272) ∨ (Odd 8272 ∧ 18680 ≤ 8272)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8272 = p + q + (8272 % 2) * q :=
  ⟨8269, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8273 (hc : (Even 8273 ∧ 8070 ≤ 8273) ∨ (Odd 8273 ∧ 18680 ≤ 8273)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8273 = p + q + (8273 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8274 (_ : (Even 8274 ∧ 8070 ≤ 8274) ∨ (Odd 8274 ∧ 18680 ≤ 8274)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8274 = p + q + (8274 % 2) * q :=
  ⟨8269, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8275 (hc : (Even 8275 ∧ 8070 ≤ 8275) ∨ (Odd 8275 ∧ 18680 ≤ 8275)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8275 = p + q + (8275 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8276 (_ : (Even 8276 ∧ 8070 ≤ 8276) ∨ (Odd 8276 ∧ 18680 ≤ 8276)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8276 = p + q + (8276 % 2) * q :=
  ⟨8273, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8277 (hc : (Even 8277 ∧ 8070 ≤ 8277) ∨ (Odd 8277 ∧ 18680 ≤ 8277)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8277 = p + q + (8277 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8278 (_ : (Even 8278 ∧ 8070 ≤ 8278) ∨ (Odd 8278 ∧ 18680 ≤ 8278)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8278 = p + q + (8278 % 2) * q :=
  ⟨8273, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8279 (hc : (Even 8279 ∧ 8070 ≤ 8279) ∨ (Odd 8279 ∧ 18680 ≤ 8279)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8279 = p + q + (8279 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8280 (_ : (Even 8280 ∧ 8070 ≤ 8280) ∨ (Odd 8280 ∧ 18680 ≤ 8280)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8280 = p + q + (8280 % 2) * q :=
  ⟨8273, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8281 (hc : (Even 8281 ∧ 8070 ≤ 8281) ∨ (Odd 8281 ∧ 18680 ≤ 8281)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8281 = p + q + (8281 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8282 (_ : (Even 8282 ∧ 8070 ≤ 8282) ∨ (Odd 8282 ∧ 18680 ≤ 8282)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8282 = p + q + (8282 % 2) * q :=
  ⟨8179, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8283 (hc : (Even 8283 ∧ 8070 ≤ 8283) ∨ (Odd 8283 ∧ 18680 ≤ 8283)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8283 = p + q + (8283 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8284 (_ : (Even 8284 ∧ 8070 ≤ 8284) ∨ (Odd 8284 ∧ 18680 ≤ 8284)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8284 = p + q + (8284 % 2) * q :=
  ⟨8237, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8285 (hc : (Even 8285 ∧ 8070 ≤ 8285) ∨ (Odd 8285 ∧ 18680 ≤ 8285)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8285 = p + q + (8285 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8286 (_ : (Even 8286 ∧ 8070 ≤ 8286) ∨ (Odd 8286 ∧ 18680 ≤ 8286)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8286 = p + q + (8286 % 2) * q :=
  ⟨8269, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8287 (hc : (Even 8287 ∧ 8070 ≤ 8287) ∨ (Odd 8287 ∧ 18680 ≤ 8287)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8287 = p + q + (8287 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8288 (_ : (Even 8288 ∧ 8070 ≤ 8288) ∨ (Odd 8288 ∧ 18680 ≤ 8288)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8288 = p + q + (8288 % 2) * q :=
  ⟨6151, 2137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8289 (hc : (Even 8289 ∧ 8070 ≤ 8289) ∨ (Odd 8289 ∧ 18680 ≤ 8289)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8289 = p + q + (8289 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8290 (_ : (Even 8290 ∧ 8070 ≤ 8290) ∨ (Odd 8290 ∧ 18680 ≤ 8290)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8290 = p + q + (8290 % 2) * q :=
  ⟨8287, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8291 (hc : (Even 8291 ∧ 8070 ≤ 8291) ∨ (Odd 8291 ∧ 18680 ≤ 8291)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8291 = p + q + (8291 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8292 (_ : (Even 8292 ∧ 8070 ≤ 8292) ∨ (Odd 8292 ∧ 18680 ≤ 8292)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8292 = p + q + (8292 % 2) * q :=
  ⟨8287, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8293 (hc : (Even 8293 ∧ 8070 ≤ 8293) ∨ (Odd 8293 ∧ 18680 ≤ 8293)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8293 = p + q + (8293 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8294 (_ : (Even 8294 ∧ 8070 ≤ 8294) ∨ (Odd 8294 ∧ 18680 ≤ 8294)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8294 = p + q + (8294 % 2) * q :=
  ⟨8291, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8295 (hc : (Even 8295 ∧ 8070 ≤ 8295) ∨ (Odd 8295 ∧ 18680 ≤ 8295)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8295 = p + q + (8295 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8296 (_ : (Even 8296 ∧ 8070 ≤ 8296) ∨ (Odd 8296 ∧ 18680 ≤ 8296)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8296 = p + q + (8296 % 2) * q :=
  ⟨8293, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8297 (hc : (Even 8297 ∧ 8070 ≤ 8297) ∨ (Odd 8297 ∧ 18680 ≤ 8297)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8297 = p + q + (8297 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8298 (_ : (Even 8298 ∧ 8070 ≤ 8298) ∨ (Odd 8298 ∧ 18680 ≤ 8298)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8298 = p + q + (8298 % 2) * q :=
  ⟨8293, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8299 (hc : (Even 8299 ∧ 8070 ≤ 8299) ∨ (Odd 8299 ∧ 18680 ≤ 8299)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8299 = p + q + (8299 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8300 (_ : (Even 8300 ∧ 8070 ≤ 8300) ∨ (Odd 8300 ∧ 18680 ≤ 8300)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8300 = p + q + (8300 % 2) * q :=
  ⟨8297, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8301 (hc : (Even 8301 ∧ 8070 ≤ 8301) ∨ (Odd 8301 ∧ 18680 ≤ 8301)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8301 = p + q + (8301 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8302 (_ : (Even 8302 ∧ 8070 ≤ 8302) ∨ (Odd 8302 ∧ 18680 ≤ 8302)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8302 = p + q + (8302 % 2) * q :=
  ⟨8297, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8303 (hc : (Even 8303 ∧ 8070 ≤ 8303) ∨ (Odd 8303 ∧ 18680 ≤ 8303)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8303 = p + q + (8303 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8304 (_ : (Even 8304 ∧ 8070 ≤ 8304) ∨ (Odd 8304 ∧ 18680 ≤ 8304)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8304 = p + q + (8304 % 2) * q :=
  ⟨8297, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8305 (hc : (Even 8305 ∧ 8070 ≤ 8305) ∨ (Odd 8305 ∧ 18680 ≤ 8305)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8305 = p + q + (8305 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8306 (_ : (Even 8306 ∧ 8070 ≤ 8306) ∨ (Odd 8306 ∧ 18680 ≤ 8306)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8306 = p + q + (8306 % 2) * q :=
  ⟨7993, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8307 (hc : (Even 8307 ∧ 8070 ≤ 8307) ∨ (Odd 8307 ∧ 18680 ≤ 8307)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8307 = p + q + (8307 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8308 (_ : (Even 8308 ∧ 8070 ≤ 8308) ∨ (Odd 8308 ∧ 18680 ≤ 8308)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8308 = p + q + (8308 % 2) * q :=
  ⟨8291, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8309 (hc : (Even 8309 ∧ 8070 ≤ 8309) ∨ (Odd 8309 ∧ 18680 ≤ 8309)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8309 = p + q + (8309 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8310 (_ : (Even 8310 ∧ 8070 ≤ 8310) ∨ (Odd 8310 ∧ 18680 ≤ 8310)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8310 = p + q + (8310 % 2) * q :=
  ⟨8293, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8311 (hc : (Even 8311 ∧ 8070 ≤ 8311) ∨ (Odd 8311 ∧ 18680 ≤ 8311)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8311 = p + q + (8311 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8312 (_ : (Even 8312 ∧ 8070 ≤ 8312) ∨ (Odd 8312 ∧ 18680 ≤ 8312)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8312 = p + q + (8312 % 2) * q :=
  ⟨8209, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8313 (hc : (Even 8313 ∧ 8070 ≤ 8313) ∨ (Odd 8313 ∧ 18680 ≤ 8313)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8313 = p + q + (8313 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8314 (_ : (Even 8314 ∧ 8070 ≤ 8314) ∨ (Odd 8314 ∧ 18680 ≤ 8314)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8314 = p + q + (8314 % 2) * q :=
  ⟨8311, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8315 (hc : (Even 8315 ∧ 8070 ≤ 8315) ∨ (Odd 8315 ∧ 18680 ≤ 8315)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8315 = p + q + (8315 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8316 (_ : (Even 8316 ∧ 8070 ≤ 8316) ∨ (Odd 8316 ∧ 18680 ≤ 8316)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8316 = p + q + (8316 % 2) * q :=
  ⟨8311, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8317 (hc : (Even 8317 ∧ 8070 ≤ 8317) ∨ (Odd 8317 ∧ 18680 ≤ 8317)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8317 = p + q + (8317 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8318 (_ : (Even 8318 ∧ 8070 ≤ 8318) ∨ (Odd 8318 ∧ 18680 ≤ 8318)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8318 = p + q + (8318 % 2) * q :=
  ⟨8311, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8319 (hc : (Even 8319 ∧ 8070 ≤ 8319) ∨ (Odd 8319 ∧ 18680 ≤ 8319)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8319 = p + q + (8319 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8320 (_ : (Even 8320 ∧ 8070 ≤ 8320) ∨ (Odd 8320 ∧ 18680 ≤ 8320)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8320 = p + q + (8320 % 2) * q :=
  ⟨8317, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8321 (hc : (Even 8321 ∧ 8070 ≤ 8321) ∨ (Odd 8321 ∧ 18680 ≤ 8321)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8321 = p + q + (8321 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8322 (_ : (Even 8322 ∧ 8070 ≤ 8322) ∨ (Odd 8322 ∧ 18680 ≤ 8322)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8322 = p + q + (8322 % 2) * q :=
  ⟨8317, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8323 (hc : (Even 8323 ∧ 8070 ≤ 8323) ∨ (Odd 8323 ∧ 18680 ≤ 8323)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8323 = p + q + (8323 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8324 (_ : (Even 8324 ∧ 8070 ≤ 8324) ∨ (Odd 8324 ∧ 18680 ≤ 8324)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8324 = p + q + (8324 % 2) * q :=
  ⟨8317, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8325 (hc : (Even 8325 ∧ 8070 ≤ 8325) ∨ (Odd 8325 ∧ 18680 ≤ 8325)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8325 = p + q + (8325 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8326 (_ : (Even 8326 ∧ 8070 ≤ 8326) ∨ (Odd 8326 ∧ 18680 ≤ 8326)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8326 = p + q + (8326 % 2) * q :=
  ⟨8219, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8327 (hc : (Even 8327 ∧ 8070 ≤ 8327) ∨ (Odd 8327 ∧ 18680 ≤ 8327)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8327 = p + q + (8327 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8328 (_ : (Even 8328 ∧ 8070 ≤ 8328) ∨ (Odd 8328 ∧ 18680 ≤ 8328)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8328 = p + q + (8328 % 2) * q :=
  ⟨8311, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8329 (hc : (Even 8329 ∧ 8070 ≤ 8329) ∨ (Odd 8329 ∧ 18680 ≤ 8329)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8329 = p + q + (8329 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8330 (_ : (Even 8330 ∧ 8070 ≤ 8330) ∨ (Odd 8330 ∧ 18680 ≤ 8330)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8330 = p + q + (8330 % 2) * q :=
  ⟨8017, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8331 (hc : (Even 8331 ∧ 8070 ≤ 8331) ∨ (Odd 8331 ∧ 18680 ≤ 8331)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8331 = p + q + (8331 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8332 (_ : (Even 8332 ∧ 8070 ≤ 8332) ∨ (Odd 8332 ∧ 18680 ≤ 8332)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8332 = p + q + (8332 % 2) * q :=
  ⟨8329, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8333 (hc : (Even 8333 ∧ 8070 ≤ 8333) ∨ (Odd 8333 ∧ 18680 ≤ 8333)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8333 = p + q + (8333 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8334 (_ : (Even 8334 ∧ 8070 ≤ 8334) ∨ (Odd 8334 ∧ 18680 ≤ 8334)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8334 = p + q + (8334 % 2) * q :=
  ⟨8329, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8335 (hc : (Even 8335 ∧ 8070 ≤ 8335) ∨ (Odd 8335 ∧ 18680 ≤ 8335)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8335 = p + q + (8335 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8336 (_ : (Even 8336 ∧ 8070 ≤ 8336) ∨ (Odd 8336 ∧ 18680 ≤ 8336)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8336 = p + q + (8336 % 2) * q :=
  ⟨8329, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8337 (hc : (Even 8337 ∧ 8070 ≤ 8337) ∨ (Odd 8337 ∧ 18680 ≤ 8337)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8337 = p + q + (8337 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8338 (_ : (Even 8338 ∧ 8070 ≤ 8338) ∨ (Odd 8338 ∧ 18680 ≤ 8338)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8338 = p + q + (8338 % 2) * q :=
  ⟨8291, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8339 (hc : (Even 8339 ∧ 8070 ≤ 8339) ∨ (Odd 8339 ∧ 18680 ≤ 8339)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8339 = p + q + (8339 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8340 (_ : (Even 8340 ∧ 8070 ≤ 8340) ∨ (Odd 8340 ∧ 18680 ≤ 8340)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8340 = p + q + (8340 % 2) * q :=
  ⟨8317, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8341 (hc : (Even 8341 ∧ 8070 ≤ 8341) ∨ (Odd 8341 ∧ 18680 ≤ 8341)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8341 = p + q + (8341 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8342 (_ : (Even 8342 ∧ 8070 ≤ 8342) ∨ (Odd 8342 ∧ 18680 ≤ 8342)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8342 = p + q + (8342 % 2) * q :=
  ⟨8059, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8343 (hc : (Even 8343 ∧ 8070 ≤ 8343) ∨ (Odd 8343 ∧ 18680 ≤ 8343)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8343 = p + q + (8343 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8344 (_ : (Even 8344 ∧ 8070 ≤ 8344) ∨ (Odd 8344 ∧ 18680 ≤ 8344)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8344 = p + q + (8344 % 2) * q :=
  ⟨8297, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8345 (hc : (Even 8345 ∧ 8070 ≤ 8345) ∨ (Odd 8345 ∧ 18680 ≤ 8345)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8345 = p + q + (8345 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8346 (_ : (Even 8346 ∧ 8070 ≤ 8346) ∨ (Odd 8346 ∧ 18680 ≤ 8346)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8346 = p + q + (8346 % 2) * q :=
  ⟨8329, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8347 (hc : (Even 8347 ∧ 8070 ≤ 8347) ∨ (Odd 8347 ∧ 18680 ≤ 8347)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8347 = p + q + (8347 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8348 (_ : (Even 8348 ∧ 8070 ≤ 8348) ∨ (Odd 8348 ∧ 18680 ≤ 8348)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8348 = p + q + (8348 % 2) * q :=
  ⟨7951, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8349 (hc : (Even 8349 ∧ 8070 ≤ 8349) ∨ (Odd 8349 ∧ 18680 ≤ 8349)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8349 = p + q + (8349 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8350 (_ : (Even 8350 ∧ 8070 ≤ 8350) ∨ (Odd 8350 ∧ 18680 ≤ 8350)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8350 = p + q + (8350 % 2) * q :=
  ⟨8243, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8351 (hc : (Even 8351 ∧ 8070 ≤ 8351) ∨ (Odd 8351 ∧ 18680 ≤ 8351)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8351 = p + q + (8351 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8352 (_ : (Even 8352 ∧ 8070 ≤ 8352) ∨ (Odd 8352 ∧ 18680 ≤ 8352)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8352 = p + q + (8352 % 2) * q :=
  ⟨8329, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8353 (hc : (Even 8353 ∧ 8070 ≤ 8353) ∨ (Odd 8353 ∧ 18680 ≤ 8353)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8353 = p + q + (8353 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8354 (_ : (Even 8354 ∧ 8070 ≤ 8354) ∨ (Odd 8354 ∧ 18680 ≤ 8354)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8354 = p + q + (8354 % 2) * q :=
  ⟨7321, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8355 (hc : (Even 8355 ∧ 8070 ≤ 8355) ∨ (Odd 8355 ∧ 18680 ≤ 8355)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8355 = p + q + (8355 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8356 (_ : (Even 8356 ∧ 8070 ≤ 8356) ∨ (Odd 8356 ∧ 18680 ≤ 8356)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8356 = p + q + (8356 % 2) * q :=
  ⟨8353, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8357 (hc : (Even 8357 ∧ 8070 ≤ 8357) ∨ (Odd 8357 ∧ 18680 ≤ 8357)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8357 = p + q + (8357 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8358 (_ : (Even 8358 ∧ 8070 ≤ 8358) ∨ (Odd 8358 ∧ 18680 ≤ 8358)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8358 = p + q + (8358 % 2) * q :=
  ⟨8353, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8359 (hc : (Even 8359 ∧ 8070 ≤ 8359) ∨ (Odd 8359 ∧ 18680 ≤ 8359)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8359 = p + q + (8359 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8360 (_ : (Even 8360 ∧ 8070 ≤ 8360) ∨ (Odd 8360 ∧ 18680 ≤ 8360)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8360 = p + q + (8360 % 2) * q :=
  ⟨8353, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8361 (hc : (Even 8361 ∧ 8070 ≤ 8361) ∨ (Odd 8361 ∧ 18680 ≤ 8361)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8361 = p + q + (8361 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8362 (_ : (Even 8362 ∧ 8070 ≤ 8362) ∨ (Odd 8362 ∧ 18680 ≤ 8362)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8362 = p + q + (8362 % 2) * q :=
  ⟨7919, 443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8363 (hc : (Even 8363 ∧ 8070 ≤ 8363) ∨ (Odd 8363 ∧ 18680 ≤ 8363)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8363 = p + q + (8363 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8364 (_ : (Even 8364 ∧ 8070 ≤ 8364) ∨ (Odd 8364 ∧ 18680 ≤ 8364)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8364 = p + q + (8364 % 2) * q :=
  ⟨8317, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8365 (hc : (Even 8365 ∧ 8070 ≤ 8365) ∨ (Odd 8365 ∧ 18680 ≤ 8365)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8365 = p + q + (8365 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8366 (_ : (Even 8366 ∧ 8070 ≤ 8366) ∨ (Odd 8366 ∧ 18680 ≤ 8366)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8366 = p + q + (8366 % 2) * q :=
  ⟨8363, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8367 (hc : (Even 8367 ∧ 8070 ≤ 8367) ∨ (Odd 8367 ∧ 18680 ≤ 8367)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8367 = p + q + (8367 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8368 (_ : (Even 8368 ∧ 8070 ≤ 8368) ∨ (Odd 8368 ∧ 18680 ≤ 8368)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8368 = p + q + (8368 % 2) * q :=
  ⟨8363, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8369 (hc : (Even 8369 ∧ 8070 ≤ 8369) ∨ (Odd 8369 ∧ 18680 ≤ 8369)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8369 = p + q + (8369 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8370 (_ : (Even 8370 ∧ 8070 ≤ 8370) ∨ (Odd 8370 ∧ 18680 ≤ 8370)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8370 = p + q + (8370 % 2) * q :=
  ⟨8363, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8371 (hc : (Even 8371 ∧ 8070 ≤ 8371) ∨ (Odd 8371 ∧ 18680 ≤ 8371)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8371 = p + q + (8371 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8372 (_ : (Even 8372 ∧ 8070 ≤ 8372) ∨ (Odd 8372 ∧ 18680 ≤ 8372)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8372 = p + q + (8372 % 2) * q :=
  ⟨8369, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8373 (hc : (Even 8373 ∧ 8070 ≤ 8373) ∨ (Odd 8373 ∧ 18680 ≤ 8373)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8373 = p + q + (8373 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8374 (_ : (Even 8374 ∧ 8070 ≤ 8374) ∨ (Odd 8374 ∧ 18680 ≤ 8374)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8374 = p + q + (8374 % 2) * q :=
  ⟨8369, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8375 (hc : (Even 8375 ∧ 8070 ≤ 8375) ∨ (Odd 8375 ∧ 18680 ≤ 8375)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8375 = p + q + (8375 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8376 (_ : (Even 8376 ∧ 8070 ≤ 8376) ∨ (Odd 8376 ∧ 18680 ≤ 8376)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8376 = p + q + (8376 % 2) * q :=
  ⟨8369, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8377 (hc : (Even 8377 ∧ 8070 ≤ 8377) ∨ (Odd 8377 ∧ 18680 ≤ 8377)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8377 = p + q + (8377 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8378 (_ : (Even 8378 ∧ 8070 ≤ 8378) ∨ (Odd 8378 ∧ 18680 ≤ 8378)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8378 = p + q + (8378 % 2) * q :=
  ⟨7591, 787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8379 (hc : (Even 8379 ∧ 8070 ≤ 8379) ∨ (Odd 8379 ∧ 18680 ≤ 8379)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8379 = p + q + (8379 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8380 (_ : (Even 8380 ∧ 8070 ≤ 8380) ∨ (Odd 8380 ∧ 18680 ≤ 8380)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8380 = p + q + (8380 % 2) * q :=
  ⟨8377, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8381 (hc : (Even 8381 ∧ 8070 ≤ 8381) ∨ (Odd 8381 ∧ 18680 ≤ 8381)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8381 = p + q + (8381 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8382 (_ : (Even 8382 ∧ 8070 ≤ 8382) ∨ (Odd 8382 ∧ 18680 ≤ 8382)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8382 = p + q + (8382 % 2) * q :=
  ⟨8377, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8383 (hc : (Even 8383 ∧ 8070 ≤ 8383) ∨ (Odd 8383 ∧ 18680 ≤ 8383)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8383 = p + q + (8383 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8384 (_ : (Even 8384 ∧ 8070 ≤ 8384) ∨ (Odd 8384 ∧ 18680 ≤ 8384)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8384 = p + q + (8384 % 2) * q :=
  ⟨8377, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8385 (hc : (Even 8385 ∧ 8070 ≤ 8385) ∨ (Odd 8385 ∧ 18680 ≤ 8385)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8385 = p + q + (8385 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8386 (_ : (Even 8386 ∧ 8070 ≤ 8386) ∨ (Odd 8386 ∧ 18680 ≤ 8386)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8386 = p + q + (8386 % 2) * q :=
  ⟨8369, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8387 (hc : (Even 8387 ∧ 8070 ≤ 8387) ∨ (Odd 8387 ∧ 18680 ≤ 8387)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8387 = p + q + (8387 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8388 (_ : (Even 8388 ∧ 8070 ≤ 8388) ∨ (Odd 8388 ∧ 18680 ≤ 8388)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8388 = p + q + (8388 % 2) * q :=
  ⟨7481, 907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8389 (hc : (Even 8389 ∧ 8070 ≤ 8389) ∨ (Odd 8389 ∧ 18680 ≤ 8389)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8389 = p + q + (8389 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8390 (_ : (Even 8390 ∧ 8070 ≤ 8390) ∨ (Odd 8390 ∧ 18680 ≤ 8390)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8390 = p + q + (8390 % 2) * q :=
  ⟨8387, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8391 (hc : (Even 8391 ∧ 8070 ≤ 8391) ∨ (Odd 8391 ∧ 18680 ≤ 8391)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8391 = p + q + (8391 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8392 (_ : (Even 8392 ∧ 8070 ≤ 8392) ∨ (Odd 8392 ∧ 18680 ≤ 8392)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8392 = p + q + (8392 % 2) * q :=
  ⟨8389, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8393 (hc : (Even 8393 ∧ 8070 ≤ 8393) ∨ (Odd 8393 ∧ 18680 ≤ 8393)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8393 = p + q + (8393 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8394 (_ : (Even 8394 ∧ 8070 ≤ 8394) ∨ (Odd 8394 ∧ 18680 ≤ 8394)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8394 = p + q + (8394 % 2) * q :=
  ⟨8389, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8395 (hc : (Even 8395 ∧ 8070 ≤ 8395) ∨ (Odd 8395 ∧ 18680 ≤ 8395)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8395 = p + q + (8395 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8396 (_ : (Even 8396 ∧ 8070 ≤ 8396) ∨ (Odd 8396 ∧ 18680 ≤ 8396)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8396 = p + q + (8396 % 2) * q :=
  ⟨8389, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8397 (hc : (Even 8397 ∧ 8070 ≤ 8397) ∨ (Odd 8397 ∧ 18680 ≤ 8397)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8397 = p + q + (8397 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8398 (_ : (Even 8398 ∧ 8070 ≤ 8398) ∨ (Odd 8398 ∧ 18680 ≤ 8398)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8398 = p + q + (8398 % 2) * q :=
  ⟨8291, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8399 (hc : (Even 8399 ∧ 8070 ≤ 8399) ∨ (Odd 8399 ∧ 18680 ≤ 8399)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8399 = p + q + (8399 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8400 (_ : (Even 8400 ∧ 8070 ≤ 8400) ∨ (Odd 8400 ∧ 18680 ≤ 8400)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8400 = p + q + (8400 % 2) * q :=
  ⟨8377, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8401 (hc : (Even 8401 ∧ 8070 ≤ 8401) ∨ (Odd 8401 ∧ 18680 ≤ 8401)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8401 = p + q + (8401 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8402 (_ : (Even 8402 ∧ 8070 ≤ 8402) ∨ (Odd 8402 ∧ 18680 ≤ 8402)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8402 = p + q + (8402 % 2) * q :=
  ⟨8089, 313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8403 (hc : (Even 8403 ∧ 8070 ≤ 8403) ∨ (Odd 8403 ∧ 18680 ≤ 8403)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8403 = p + q + (8403 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8404 (_ : (Even 8404 ∧ 8070 ≤ 8404) ∨ (Odd 8404 ∧ 18680 ≤ 8404)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8404 = p + q + (8404 % 2) * q :=
  ⟨8387, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8405 (hc : (Even 8405 ∧ 8070 ≤ 8405) ∨ (Odd 8405 ∧ 18680 ≤ 8405)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8405 = p + q + (8405 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8406 (_ : (Even 8406 ∧ 8070 ≤ 8406) ∨ (Odd 8406 ∧ 18680 ≤ 8406)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8406 = p + q + (8406 % 2) * q :=
  ⟨8389, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8407 (hc : (Even 8407 ∧ 8070 ≤ 8407) ∨ (Odd 8407 ∧ 18680 ≤ 8407)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8407 = p + q + (8407 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8408 (_ : (Even 8408 ∧ 8070 ≤ 8408) ∨ (Odd 8408 ∧ 18680 ≤ 8408)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8408 = p + q + (8408 % 2) * q :=
  ⟨8011, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8409 (hc : (Even 8409 ∧ 8070 ≤ 8409) ∨ (Odd 8409 ∧ 18680 ≤ 8409)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8409 = p + q + (8409 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8410 (_ : (Even 8410 ∧ 8070 ≤ 8410) ∨ (Odd 8410 ∧ 18680 ≤ 8410)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8410 = p + q + (8410 % 2) * q :=
  ⟨8387, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8411 (hc : (Even 8411 ∧ 8070 ≤ 8411) ∨ (Odd 8411 ∧ 18680 ≤ 8411)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8411 = p + q + (8411 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8412 (_ : (Even 8412 ∧ 8070 ≤ 8412) ∨ (Odd 8412 ∧ 18680 ≤ 8412)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8412 = p + q + (8412 % 2) * q :=
  ⟨8389, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8413 (hc : (Even 8413 ∧ 8070 ≤ 8413) ∨ (Odd 8413 ∧ 18680 ≤ 8413)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8413 = p + q + (8413 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8414 (_ : (Even 8414 ∧ 8070 ≤ 8414) ∨ (Odd 8414 ∧ 18680 ≤ 8414)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8414 = p + q + (8414 % 2) * q :=
  ⟨8311, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8415 (hc : (Even 8415 ∧ 8070 ≤ 8415) ∨ (Odd 8415 ∧ 18680 ≤ 8415)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8415 = p + q + (8415 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8416 (_ : (Even 8416 ∧ 8070 ≤ 8416) ∨ (Odd 8416 ∧ 18680 ≤ 8416)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8416 = p + q + (8416 % 2) * q :=
  ⟨8369, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8417 (hc : (Even 8417 ∧ 8070 ≤ 8417) ∨ (Odd 8417 ∧ 18680 ≤ 8417)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8417 = p + q + (8417 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8418 (_ : (Even 8418 ∧ 8070 ≤ 8418) ∨ (Odd 8418 ∧ 18680 ≤ 8418)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8418 = p + q + (8418 % 2) * q :=
  ⟨8311, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8419 (hc : (Even 8419 ∧ 8070 ≤ 8419) ∨ (Odd 8419 ∧ 18680 ≤ 8419)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8419 = p + q + (8419 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8420 (_ : (Even 8420 ∧ 8070 ≤ 8420) ∨ (Odd 8420 ∧ 18680 ≤ 8420)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8420 = p + q + (8420 % 2) * q :=
  ⟨8317, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8421 (hc : (Even 8421 ∧ 8070 ≤ 8421) ∨ (Odd 8421 ∧ 18680 ≤ 8421)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8421 = p + q + (8421 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8422 (_ : (Even 8422 ∧ 8070 ≤ 8422) ∨ (Odd 8422 ∧ 18680 ≤ 8422)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8422 = p + q + (8422 % 2) * q :=
  ⟨8419, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8423 (hc : (Even 8423 ∧ 8070 ≤ 8423) ∨ (Odd 8423 ∧ 18680 ≤ 8423)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8423 = p + q + (8423 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8424 (_ : (Even 8424 ∧ 8070 ≤ 8424) ∨ (Odd 8424 ∧ 18680 ≤ 8424)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8424 = p + q + (8424 % 2) * q :=
  ⟨8419, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8425 (hc : (Even 8425 ∧ 8070 ≤ 8425) ∨ (Odd 8425 ∧ 18680 ≤ 8425)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8425 = p + q + (8425 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8426 (_ : (Even 8426 ∧ 8070 ≤ 8426) ∨ (Odd 8426 ∧ 18680 ≤ 8426)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8426 = p + q + (8426 % 2) * q :=
  ⟨8423, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8427 (hc : (Even 8427 ∧ 8070 ≤ 8427) ∨ (Odd 8427 ∧ 18680 ≤ 8427)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8427 = p + q + (8427 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8428 (_ : (Even 8428 ∧ 8070 ≤ 8428) ∨ (Odd 8428 ∧ 18680 ≤ 8428)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8428 = p + q + (8428 % 2) * q :=
  ⟨8423, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8429 (hc : (Even 8429 ∧ 8070 ≤ 8429) ∨ (Odd 8429 ∧ 18680 ≤ 8429)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8429 = p + q + (8429 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8430 (_ : (Even 8430 ∧ 8070 ≤ 8430) ∨ (Odd 8430 ∧ 18680 ≤ 8430)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8430 = p + q + (8430 % 2) * q :=
  ⟨8423, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8431 (hc : (Even 8431 ∧ 8070 ≤ 8431) ∨ (Odd 8431 ∧ 18680 ≤ 8431)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8431 = p + q + (8431 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8432 (_ : (Even 8432 ∧ 8070 ≤ 8432) ∨ (Odd 8432 ∧ 18680 ≤ 8432)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8432 = p + q + (8432 % 2) * q :=
  ⟨8429, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8433 (hc : (Even 8433 ∧ 8070 ≤ 8433) ∨ (Odd 8433 ∧ 18680 ≤ 8433)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8433 = p + q + (8433 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8434 (_ : (Even 8434 ∧ 8070 ≤ 8434) ∨ (Odd 8434 ∧ 18680 ≤ 8434)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8434 = p + q + (8434 % 2) * q :=
  ⟨8431, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8435 (hc : (Even 8435 ∧ 8070 ≤ 8435) ∨ (Odd 8435 ∧ 18680 ≤ 8435)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8435 = p + q + (8435 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8436 (_ : (Even 8436 ∧ 8070 ≤ 8436) ∨ (Odd 8436 ∧ 18680 ≤ 8436)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8436 = p + q + (8436 % 2) * q :=
  ⟨8431, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8437 (hc : (Even 8437 ∧ 8070 ≤ 8437) ∨ (Odd 8437 ∧ 18680 ≤ 8437)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8437 = p + q + (8437 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8438 (_ : (Even 8438 ∧ 8070 ≤ 8438) ∨ (Odd 8438 ∧ 18680 ≤ 8438)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8438 = p + q + (8438 % 2) * q :=
  ⟨8431, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8439 (hc : (Even 8439 ∧ 8070 ≤ 8439) ∨ (Odd 8439 ∧ 18680 ≤ 8439)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8439 = p + q + (8439 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8440 (_ : (Even 8440 ∧ 8070 ≤ 8440) ∨ (Odd 8440 ∧ 18680 ≤ 8440)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8440 = p + q + (8440 % 2) * q :=
  ⟨8423, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8441 (hc : (Even 8441 ∧ 8070 ≤ 8441) ∨ (Odd 8441 ∧ 18680 ≤ 8441)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8441 = p + q + (8441 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8442 (_ : (Even 8442 ∧ 8070 ≤ 8442) ∨ (Odd 8442 ∧ 18680 ≤ 8442)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8442 = p + q + (8442 % 2) * q :=
  ⟨8419, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8443 (hc : (Even 8443 ∧ 8070 ≤ 8443) ∨ (Odd 8443 ∧ 18680 ≤ 8443)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8443 = p + q + (8443 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8444 (_ : (Even 8444 ∧ 8070 ≤ 8444) ∨ (Odd 8444 ∧ 18680 ≤ 8444)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8444 = p + q + (8444 % 2) * q :=
  ⟨8161, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8445 (hc : (Even 8445 ∧ 8070 ≤ 8445) ∨ (Odd 8445 ∧ 18680 ≤ 8445)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8445 = p + q + (8445 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8446 (_ : (Even 8446 ∧ 8070 ≤ 8446) ∨ (Odd 8446 ∧ 18680 ≤ 8446)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8446 = p + q + (8446 % 2) * q :=
  ⟨8443, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8447 (hc : (Even 8447 ∧ 8070 ≤ 8447) ∨ (Odd 8447 ∧ 18680 ≤ 8447)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8447 = p + q + (8447 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8448 (_ : (Even 8448 ∧ 8070 ≤ 8448) ∨ (Odd 8448 ∧ 18680 ≤ 8448)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8448 = p + q + (8448 % 2) * q :=
  ⟨8443, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8449 (hc : (Even 8449 ∧ 8070 ≤ 8449) ∨ (Odd 8449 ∧ 18680 ≤ 8449)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8449 = p + q + (8449 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8450 (_ : (Even 8450 ∧ 8070 ≤ 8450) ∨ (Odd 8450 ∧ 18680 ≤ 8450)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8450 = p + q + (8450 % 2) * q :=
  ⟨8447, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8451 (hc : (Even 8451 ∧ 8070 ≤ 8451) ∨ (Odd 8451 ∧ 18680 ≤ 8451)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8451 = p + q + (8451 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8452 (_ : (Even 8452 ∧ 8070 ≤ 8452) ∨ (Odd 8452 ∧ 18680 ≤ 8452)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8452 = p + q + (8452 % 2) * q :=
  ⟨8447, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8453 (hc : (Even 8453 ∧ 8070 ≤ 8453) ∨ (Odd 8453 ∧ 18680 ≤ 8453)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8453 = p + q + (8453 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8454 (_ : (Even 8454 ∧ 8070 ≤ 8454) ∨ (Odd 8454 ∧ 18680 ≤ 8454)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8454 = p + q + (8454 % 2) * q :=
  ⟨8447, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8455 (hc : (Even 8455 ∧ 8070 ≤ 8455) ∨ (Odd 8455 ∧ 18680 ≤ 8455)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8455 = p + q + (8455 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8456 (_ : (Even 8456 ∧ 8070 ≤ 8456) ∨ (Odd 8456 ∧ 18680 ≤ 8456)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8456 = p + q + (8456 % 2) * q :=
  ⟨8353, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8457 (hc : (Even 8457 ∧ 8070 ≤ 8457) ∨ (Odd 8457 ∧ 18680 ≤ 8457)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8457 = p + q + (8457 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8458 (_ : (Even 8458 ∧ 8070 ≤ 8458) ∨ (Odd 8458 ∧ 18680 ≤ 8458)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8458 = p + q + (8458 % 2) * q :=
  ⟨8111, 347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8459 (hc : (Even 8459 ∧ 8070 ≤ 8459) ∨ (Odd 8459 ∧ 18680 ≤ 8459)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8459 = p + q + (8459 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8460 (_ : (Even 8460 ∧ 8070 ≤ 8460) ∨ (Odd 8460 ∧ 18680 ≤ 8460)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8460 = p + q + (8460 % 2) * q :=
  ⟨8443, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8461 (hc : (Even 8461 ∧ 8070 ≤ 8461) ∨ (Odd 8461 ∧ 18680 ≤ 8461)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8461 = p + q + (8461 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8462 (_ : (Even 8462 ∧ 8070 ≤ 8462) ∨ (Odd 8462 ∧ 18680 ≤ 8462)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8462 = p + q + (8462 % 2) * q :=
  ⟨8179, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8463 (hc : (Even 8463 ∧ 8070 ≤ 8463) ∨ (Odd 8463 ∧ 18680 ≤ 8463)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8463 = p + q + (8463 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8464 (_ : (Even 8464 ∧ 8070 ≤ 8464) ∨ (Odd 8464 ∧ 18680 ≤ 8464)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8464 = p + q + (8464 % 2) * q :=
  ⟨8461, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8465 (hc : (Even 8465 ∧ 8070 ≤ 8465) ∨ (Odd 8465 ∧ 18680 ≤ 8465)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8465 = p + q + (8465 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8466 (_ : (Even 8466 ∧ 8070 ≤ 8466) ∨ (Odd 8466 ∧ 18680 ≤ 8466)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8466 = p + q + (8466 % 2) * q :=
  ⟨8461, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8467 (hc : (Even 8467 ∧ 8070 ≤ 8467) ∨ (Odd 8467 ∧ 18680 ≤ 8467)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8467 = p + q + (8467 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8468 (_ : (Even 8468 ∧ 8070 ≤ 8468) ∨ (Odd 8468 ∧ 18680 ≤ 8468)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8468 = p + q + (8468 % 2) * q :=
  ⟨8461, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8469 (hc : (Even 8469 ∧ 8070 ≤ 8469) ∨ (Odd 8469 ∧ 18680 ≤ 8469)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8469 = p + q + (8469 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8470 (_ : (Even 8470 ∧ 8070 ≤ 8470) ∨ (Odd 8470 ∧ 18680 ≤ 8470)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8470 = p + q + (8470 % 2) * q :=
  ⟨8467, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8471 (hc : (Even 8471 ∧ 8070 ≤ 8471) ∨ (Odd 8471 ∧ 18680 ≤ 8471)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8471 = p + q + (8471 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8472 (_ : (Even 8472 ∧ 8070 ≤ 8472) ∨ (Odd 8472 ∧ 18680 ≤ 8472)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8472 = p + q + (8472 % 2) * q :=
  ⟨8467, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8473 (hc : (Even 8473 ∧ 8070 ≤ 8473) ∨ (Odd 8473 ∧ 18680 ≤ 8473)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8473 = p + q + (8473 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8474 (_ : (Even 8474 ∧ 8070 ≤ 8474) ∨ (Odd 8474 ∧ 18680 ≤ 8474)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8474 = p + q + (8474 % 2) * q :=
  ⟨8467, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8475 (hc : (Even 8475 ∧ 8070 ≤ 8475) ∨ (Odd 8475 ∧ 18680 ≤ 8475)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8475 = p + q + (8475 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8476 (_ : (Even 8476 ∧ 8070 ≤ 8476) ∨ (Odd 8476 ∧ 18680 ≤ 8476)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8476 = p + q + (8476 % 2) * q :=
  ⟨8429, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8477 (hc : (Even 8477 ∧ 8070 ≤ 8477) ∨ (Odd 8477 ∧ 18680 ≤ 8477)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8477 = p + q + (8477 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8478 (_ : (Even 8478 ∧ 8070 ≤ 8478) ∨ (Odd 8478 ∧ 18680 ≤ 8478)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8478 = p + q + (8478 % 2) * q :=
  ⟨8461, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8479 (hc : (Even 8479 ∧ 8070 ≤ 8479) ∨ (Odd 8479 ∧ 18680 ≤ 8479)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8479 = p + q + (8479 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8480 (_ : (Even 8480 ∧ 8070 ≤ 8480) ∨ (Odd 8480 ∧ 18680 ≤ 8480)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8480 = p + q + (8480 % 2) * q :=
  ⟨8377, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8481 (hc : (Even 8481 ∧ 8070 ≤ 8481) ∨ (Odd 8481 ∧ 18680 ≤ 8481)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8481 = p + q + (8481 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8482 (_ : (Even 8482 ∧ 8070 ≤ 8482) ∨ (Odd 8482 ∧ 18680 ≤ 8482)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8482 = p + q + (8482 % 2) * q :=
  ⟨8039, 443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8483 (hc : (Even 8483 ∧ 8070 ≤ 8483) ∨ (Odd 8483 ∧ 18680 ≤ 8483)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8483 = p + q + (8483 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8484 (_ : (Even 8484 ∧ 8070 ≤ 8484) ∨ (Odd 8484 ∧ 18680 ≤ 8484)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8484 = p + q + (8484 % 2) * q :=
  ⟨8467, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8485 (hc : (Even 8485 ∧ 8070 ≤ 8485) ∨ (Odd 8485 ∧ 18680 ≤ 8485)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8485 = p + q + (8485 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8486 (_ : (Even 8486 ∧ 8070 ≤ 8486) ∨ (Odd 8486 ∧ 18680 ≤ 8486)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8486 = p + q + (8486 % 2) * q :=
  ⟨8089, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8487 (hc : (Even 8487 ∧ 8070 ≤ 8487) ∨ (Odd 8487 ∧ 18680 ≤ 8487)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8487 = p + q + (8487 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8488 (_ : (Even 8488 ∧ 8070 ≤ 8488) ∨ (Odd 8488 ∧ 18680 ≤ 8488)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8488 = p + q + (8488 % 2) * q :=
  ⟨5231, 3257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8489 (hc : (Even 8489 ∧ 8070 ≤ 8489) ∨ (Odd 8489 ∧ 18680 ≤ 8489)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8489 = p + q + (8489 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8490 (_ : (Even 8490 ∧ 8070 ≤ 8490) ∨ (Odd 8490 ∧ 18680 ≤ 8490)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8490 = p + q + (8490 % 2) * q :=
  ⟨8467, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8491 (hc : (Even 8491 ∧ 8070 ≤ 8491) ∨ (Odd 8491 ∧ 18680 ≤ 8491)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8491 = p + q + (8491 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8492 (_ : (Even 8492 ∧ 8070 ≤ 8492) ∨ (Odd 8492 ∧ 18680 ≤ 8492)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8492 = p + q + (8492 % 2) * q :=
  ⟨8389, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8493 (hc : (Even 8493 ∧ 8070 ≤ 8493) ∨ (Odd 8493 ∧ 18680 ≤ 8493)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8493 = p + q + (8493 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8494 (_ : (Even 8494 ∧ 8070 ≤ 8494) ∨ (Odd 8494 ∧ 18680 ≤ 8494)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8494 = p + q + (8494 % 2) * q :=
  ⟨8447, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8495 (hc : (Even 8495 ∧ 8070 ≤ 8495) ∨ (Odd 8495 ∧ 18680 ≤ 8495)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8495 = p + q + (8495 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8496 (_ : (Even 8496 ∧ 8070 ≤ 8496) ∨ (Odd 8496 ∧ 18680 ≤ 8496)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8496 = p + q + (8496 % 2) * q :=
  ⟨8389, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8497 (hc : (Even 8497 ∧ 8070 ≤ 8497) ∨ (Odd 8497 ∧ 18680 ≤ 8497)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8497 = p + q + (8497 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8498 (_ : (Even 8498 ∧ 8070 ≤ 8498) ∨ (Odd 8498 ∧ 18680 ≤ 8498)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8498 = p + q + (8498 % 2) * q :=
  ⟨8101, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8499 (hc : (Even 8499 ∧ 8070 ≤ 8499) ∨ (Odd 8499 ∧ 18680 ≤ 8499)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8499 = p + q + (8499 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8500 (_ : (Even 8500 ∧ 8070 ≤ 8500) ∨ (Odd 8500 ∧ 18680 ≤ 8500)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8500 = p + q + (8500 % 2) * q :=
  ⟨8363, 137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8501 (hc : (Even 8501 ∧ 8070 ≤ 8501) ∨ (Odd 8501 ∧ 18680 ≤ 8501)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8501 = p + q + (8501 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8502 (_ : (Even 8502 ∧ 8070 ≤ 8502) ∨ (Odd 8502 ∧ 18680 ≤ 8502)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8502 = p + q + (8502 % 2) * q :=
  ⟨8219, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8503 (hc : (Even 8503 ∧ 8070 ≤ 8503) ∨ (Odd 8503 ∧ 18680 ≤ 8503)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8503 = p + q + (8503 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8504 (_ : (Even 8504 ∧ 8070 ≤ 8504) ∨ (Odd 8504 ∧ 18680 ≤ 8504)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8504 = p + q + (8504 % 2) * q :=
  ⟨8501, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8505 (hc : (Even 8505 ∧ 8070 ≤ 8505) ∨ (Odd 8505 ∧ 18680 ≤ 8505)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8505 = p + q + (8505 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8506 (_ : (Even 8506 ∧ 8070 ≤ 8506) ∨ (Odd 8506 ∧ 18680 ≤ 8506)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8506 = p + q + (8506 % 2) * q :=
  ⟨8501, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8507 (hc : (Even 8507 ∧ 8070 ≤ 8507) ∨ (Odd 8507 ∧ 18680 ≤ 8507)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8507 = p + q + (8507 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8508 (_ : (Even 8508 ∧ 8070 ≤ 8508) ∨ (Odd 8508 ∧ 18680 ≤ 8508)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8508 = p + q + (8508 % 2) * q :=
  ⟨8501, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8509 (hc : (Even 8509 ∧ 8070 ≤ 8509) ∨ (Odd 8509 ∧ 18680 ≤ 8509)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8509 = p + q + (8509 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8510 (_ : (Even 8510 ∧ 8070 ≤ 8510) ∨ (Odd 8510 ∧ 18680 ≤ 8510)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8510 = p + q + (8510 % 2) * q :=
  ⟨7933, 577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8511 (hc : (Even 8511 ∧ 8070 ≤ 8511) ∨ (Odd 8511 ∧ 18680 ≤ 8511)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8511 = p + q + (8511 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8512 (_ : (Even 8512 ∧ 8070 ≤ 8512) ∨ (Odd 8512 ∧ 18680 ≤ 8512)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8512 = p + q + (8512 % 2) * q :=
  ⟨8069, 443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8513 (hc : (Even 8513 ∧ 8070 ≤ 8513) ∨ (Odd 8513 ∧ 18680 ≤ 8513)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8513 = p + q + (8513 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8514 (_ : (Even 8514 ∧ 8070 ≤ 8514) ∨ (Odd 8514 ∧ 18680 ≤ 8514)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8514 = p + q + (8514 % 2) * q :=
  ⟨8467, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8515 (hc : (Even 8515 ∧ 8070 ≤ 8515) ∨ (Odd 8515 ∧ 18680 ≤ 8515)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8515 = p + q + (8515 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8516 (_ : (Even 8516 ∧ 8070 ≤ 8516) ∨ (Odd 8516 ∧ 18680 ≤ 8516)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8516 = p + q + (8516 % 2) * q :=
  ⟨8513, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8517 (hc : (Even 8517 ∧ 8070 ≤ 8517) ∨ (Odd 8517 ∧ 18680 ≤ 8517)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8517 = p + q + (8517 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8518 (_ : (Even 8518 ∧ 8070 ≤ 8518) ∨ (Odd 8518 ∧ 18680 ≤ 8518)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8518 = p + q + (8518 % 2) * q :=
  ⟨8513, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8519 (hc : (Even 8519 ∧ 8070 ≤ 8519) ∨ (Odd 8519 ∧ 18680 ≤ 8519)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8519 = p + q + (8519 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8520 (_ : (Even 8520 ∧ 8070 ≤ 8520) ∨ (Odd 8520 ∧ 18680 ≤ 8520)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8520 = p + q + (8520 % 2) * q :=
  ⟨8513, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8521 (hc : (Even 8521 ∧ 8070 ≤ 8521) ∨ (Odd 8521 ∧ 18680 ≤ 8521)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8521 = p + q + (8521 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8522 (_ : (Even 8522 ∧ 8070 ≤ 8522) ∨ (Odd 8522 ∧ 18680 ≤ 8522)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8522 = p + q + (8522 % 2) * q :=
  ⟨8419, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8523 (hc : (Even 8523 ∧ 8070 ≤ 8523) ∨ (Odd 8523 ∧ 18680 ≤ 8523)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8523 = p + q + (8523 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8524 (_ : (Even 8524 ∧ 8070 ≤ 8524) ∨ (Odd 8524 ∧ 18680 ≤ 8524)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8524 = p + q + (8524 % 2) * q :=
  ⟨8521, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8525 (hc : (Even 8525 ∧ 8070 ≤ 8525) ∨ (Odd 8525 ∧ 18680 ≤ 8525)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8525 = p + q + (8525 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8526 (_ : (Even 8526 ∧ 8070 ≤ 8526) ∨ (Odd 8526 ∧ 18680 ≤ 8526)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8526 = p + q + (8526 % 2) * q :=
  ⟨8521, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8527 (hc : (Even 8527 ∧ 8070 ≤ 8527) ∨ (Odd 8527 ∧ 18680 ≤ 8527)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8527 = p + q + (8527 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8528 (_ : (Even 8528 ∧ 8070 ≤ 8528) ∨ (Odd 8528 ∧ 18680 ≤ 8528)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8528 = p + q + (8528 % 2) * q :=
  ⟨8521, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8529 (hc : (Even 8529 ∧ 8070 ≤ 8529) ∨ (Odd 8529 ∧ 18680 ≤ 8529)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8529 = p + q + (8529 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8530 (_ : (Even 8530 ∧ 8070 ≤ 8530) ∨ (Odd 8530 ∧ 18680 ≤ 8530)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8530 = p + q + (8530 % 2) * q :=
  ⟨8527, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8531 (hc : (Even 8531 ∧ 8070 ≤ 8531) ∨ (Odd 8531 ∧ 18680 ≤ 8531)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8531 = p + q + (8531 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8532 (_ : (Even 8532 ∧ 8070 ≤ 8532) ∨ (Odd 8532 ∧ 18680 ≤ 8532)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8532 = p + q + (8532 % 2) * q :=
  ⟨8527, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8533 (hc : (Even 8533 ∧ 8070 ≤ 8533) ∨ (Odd 8533 ∧ 18680 ≤ 8533)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8533 = p + q + (8533 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8534 (_ : (Even 8534 ∧ 8070 ≤ 8534) ∨ (Odd 8534 ∧ 18680 ≤ 8534)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8534 = p + q + (8534 % 2) * q :=
  ⟨8527, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8535 (hc : (Even 8535 ∧ 8070 ≤ 8535) ∨ (Odd 8535 ∧ 18680 ≤ 8535)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8535 = p + q + (8535 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8536 (_ : (Even 8536 ∧ 8070 ≤ 8536) ∨ (Odd 8536 ∧ 18680 ≤ 8536)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8536 = p + q + (8536 % 2) * q :=
  ⟨8513, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8537 (hc : (Even 8537 ∧ 8070 ≤ 8537) ∨ (Odd 8537 ∧ 18680 ≤ 8537)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8537 = p + q + (8537 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8538 (_ : (Even 8538 ∧ 8070 ≤ 8538) ∨ (Odd 8538 ∧ 18680 ≤ 8538)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8538 = p + q + (8538 % 2) * q :=
  ⟨8521, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8539 (hc : (Even 8539 ∧ 8070 ≤ 8539) ∨ (Odd 8539 ∧ 18680 ≤ 8539)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8539 = p + q + (8539 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8540 (_ : (Even 8540 ∧ 8070 ≤ 8540) ∨ (Odd 8540 ∧ 18680 ≤ 8540)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8540 = p + q + (8540 % 2) * q :=
  ⟨8537, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8541 (hc : (Even 8541 ∧ 8070 ≤ 8541) ∨ (Odd 8541 ∧ 18680 ≤ 8541)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8541 = p + q + (8541 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8542 (_ : (Even 8542 ∧ 8070 ≤ 8542) ∨ (Odd 8542 ∧ 18680 ≤ 8542)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8542 = p + q + (8542 % 2) * q :=
  ⟨8539, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8543 (hc : (Even 8543 ∧ 8070 ≤ 8543) ∨ (Odd 8543 ∧ 18680 ≤ 8543)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8543 = p + q + (8543 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8544 (_ : (Even 8544 ∧ 8070 ≤ 8544) ∨ (Odd 8544 ∧ 18680 ≤ 8544)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8544 = p + q + (8544 % 2) * q :=
  ⟨8539, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8545 (hc : (Even 8545 ∧ 8070 ≤ 8545) ∨ (Odd 8545 ∧ 18680 ≤ 8545)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8545 = p + q + (8545 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8546 (_ : (Even 8546 ∧ 8070 ≤ 8546) ∨ (Odd 8546 ∧ 18680 ≤ 8546)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8546 = p + q + (8546 % 2) * q :=
  ⟨8543, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8547 (hc : (Even 8547 ∧ 8070 ≤ 8547) ∨ (Odd 8547 ∧ 18680 ≤ 8547)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8547 = p + q + (8547 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8548 (_ : (Even 8548 ∧ 8070 ≤ 8548) ∨ (Odd 8548 ∧ 18680 ≤ 8548)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8548 = p + q + (8548 % 2) * q :=
  ⟨8543, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8549 (hc : (Even 8549 ∧ 8070 ≤ 8549) ∨ (Odd 8549 ∧ 18680 ≤ 8549)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8549 = p + q + (8549 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8550 (_ : (Even 8550 ∧ 8070 ≤ 8550) ∨ (Odd 8550 ∧ 18680 ≤ 8550)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8550 = p + q + (8550 % 2) * q :=
  ⟨8543, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8551 (hc : (Even 8551 ∧ 8070 ≤ 8551) ∨ (Odd 8551 ∧ 18680 ≤ 8551)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8551 = p + q + (8551 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8552 (_ : (Even 8552 ∧ 8070 ≤ 8552) ∨ (Odd 8552 ∧ 18680 ≤ 8552)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8552 = p + q + (8552 % 2) * q :=
  ⟨8269, 283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8553 (hc : (Even 8553 ∧ 8070 ≤ 8553) ∨ (Odd 8553 ∧ 18680 ≤ 8553)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8553 = p + q + (8553 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8554 (_ : (Even 8554 ∧ 8070 ≤ 8554) ∨ (Odd 8554 ∧ 18680 ≤ 8554)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8554 = p + q + (8554 % 2) * q :=
  ⟨8537, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8555 (hc : (Even 8555 ∧ 8070 ≤ 8555) ∨ (Odd 8555 ∧ 18680 ≤ 8555)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8555 = p + q + (8555 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8556 (_ : (Even 8556 ∧ 8070 ≤ 8556) ∨ (Odd 8556 ∧ 18680 ≤ 8556)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8556 = p + q + (8556 % 2) * q :=
  ⟨8539, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8557 (hc : (Even 8557 ∧ 8070 ≤ 8557) ∨ (Odd 8557 ∧ 18680 ≤ 8557)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8557 = p + q + (8557 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8558 (_ : (Even 8558 ∧ 8070 ≤ 8558) ∨ (Odd 8558 ∧ 18680 ≤ 8558)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8558 = p + q + (8558 % 2) * q :=
  ⟨8161, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8559 (hc : (Even 8559 ∧ 8070 ≤ 8559) ∨ (Odd 8559 ∧ 18680 ≤ 8559)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8559 = p + q + (8559 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8560 (_ : (Even 8560 ∧ 8070 ≤ 8560) ∨ (Odd 8560 ∧ 18680 ≤ 8560)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8560 = p + q + (8560 % 2) * q :=
  ⟨8543, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8561 (hc : (Even 8561 ∧ 8070 ≤ 8561) ∨ (Odd 8561 ∧ 18680 ≤ 8561)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8561 = p + q + (8561 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8562 (_ : (Even 8562 ∧ 8070 ≤ 8562) ∨ (Odd 8562 ∧ 18680 ≤ 8562)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8562 = p + q + (8562 % 2) * q :=
  ⟨8539, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8563 (hc : (Even 8563 ∧ 8070 ≤ 8563) ∨ (Odd 8563 ∧ 18680 ≤ 8563)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8563 = p + q + (8563 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8564 (_ : (Even 8564 ∧ 8070 ≤ 8564) ∨ (Odd 8564 ∧ 18680 ≤ 8564)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8564 = p + q + (8564 % 2) * q :=
  ⟨8461, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8565 (hc : (Even 8565 ∧ 8070 ≤ 8565) ∨ (Odd 8565 ∧ 18680 ≤ 8565)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8565 = p + q + (8565 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8566 (_ : (Even 8566 ∧ 8070 ≤ 8566) ∨ (Odd 8566 ∧ 18680 ≤ 8566)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8566 = p + q + (8566 % 2) * q :=
  ⟨8563, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8567 (hc : (Even 8567 ∧ 8070 ≤ 8567) ∨ (Odd 8567 ∧ 18680 ≤ 8567)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8567 = p + q + (8567 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8568 (_ : (Even 8568 ∧ 8070 ≤ 8568) ∨ (Odd 8568 ∧ 18680 ≤ 8568)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8568 = p + q + (8568 % 2) * q :=
  ⟨8563, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_8569 (hc : (Even 8569 ∧ 8070 ≤ 8569) ∨ (Odd 8569 ∧ 18680 ≤ 8569)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8569 = p + q + (8569 % 2) * q := by
  rcases hc with ⟨he, _⟩ | ⟨_, hge⟩
  · exact absurd he (by decide)
  · omega
private theorem exists_8570 (_ : (Even 8570 ∧ 8070 ≤ 8570) ∨ (Odd 8570 ∧ 18680 ≤ 8570)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ 8570 = p + q + (8570 % 2) * q :=
  ⟨8563, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_8271_8290 (n : ℕ) (hlo : 8271 ≤ n) (hhi : n ≤ 8290) (hc : (Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ n = p + q + (n % 2) * q := by
  interval_cases n
  · exact exists_8271 hc
  · exact exists_8272 hc
  · exact exists_8273 hc
  · exact exists_8274 hc
  · exact exists_8275 hc
  · exact exists_8276 hc
  · exact exists_8277 hc
  · exact exists_8278 hc
  · exact exists_8279 hc
  · exact exists_8280 hc
  · exact exists_8281 hc
  · exact exists_8282 hc
  · exact exists_8283 hc
  · exact exists_8284 hc
  · exact exists_8285 hc
  · exact exists_8286 hc
  · exact exists_8287 hc
  · exact exists_8288 hc
  · exact exists_8289 hc
  · exact exists_8290 hc
private theorem exists_block_8291_8310 (n : ℕ) (hlo : 8291 ≤ n) (hhi : n ≤ 8310) (hc : (Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ n = p + q + (n % 2) * q := by
  interval_cases n
  · exact exists_8291 hc
  · exact exists_8292 hc
  · exact exists_8293 hc
  · exact exists_8294 hc
  · exact exists_8295 hc
  · exact exists_8296 hc
  · exact exists_8297 hc
  · exact exists_8298 hc
  · exact exists_8299 hc
  · exact exists_8300 hc
  · exact exists_8301 hc
  · exact exists_8302 hc
  · exact exists_8303 hc
  · exact exists_8304 hc
  · exact exists_8305 hc
  · exact exists_8306 hc
  · exact exists_8307 hc
  · exact exists_8308 hc
  · exact exists_8309 hc
  · exact exists_8310 hc
private theorem exists_block_8311_8330 (n : ℕ) (hlo : 8311 ≤ n) (hhi : n ≤ 8330) (hc : (Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ n = p + q + (n % 2) * q := by
  interval_cases n
  · exact exists_8311 hc
  · exact exists_8312 hc
  · exact exists_8313 hc
  · exact exists_8314 hc
  · exact exists_8315 hc
  · exact exists_8316 hc
  · exact exists_8317 hc
  · exact exists_8318 hc
  · exact exists_8319 hc
  · exact exists_8320 hc
  · exact exists_8321 hc
  · exact exists_8322 hc
  · exact exists_8323 hc
  · exact exists_8324 hc
  · exact exists_8325 hc
  · exact exists_8326 hc
  · exact exists_8327 hc
  · exact exists_8328 hc
  · exact exists_8329 hc
  · exact exists_8330 hc
private theorem exists_block_8331_8350 (n : ℕ) (hlo : 8331 ≤ n) (hhi : n ≤ 8350) (hc : (Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ n = p + q + (n % 2) * q := by
  interval_cases n
  · exact exists_8331 hc
  · exact exists_8332 hc
  · exact exists_8333 hc
  · exact exists_8334 hc
  · exact exists_8335 hc
  · exact exists_8336 hc
  · exact exists_8337 hc
  · exact exists_8338 hc
  · exact exists_8339 hc
  · exact exists_8340 hc
  · exact exists_8341 hc
  · exact exists_8342 hc
  · exact exists_8343 hc
  · exact exists_8344 hc
  · exact exists_8345 hc
  · exact exists_8346 hc
  · exact exists_8347 hc
  · exact exists_8348 hc
  · exact exists_8349 hc
  · exact exists_8350 hc
private theorem exists_block_8351_8370 (n : ℕ) (hlo : 8351 ≤ n) (hhi : n ≤ 8370) (hc : (Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ n = p + q + (n % 2) * q := by
  interval_cases n
  · exact exists_8351 hc
  · exact exists_8352 hc
  · exact exists_8353 hc
  · exact exists_8354 hc
  · exact exists_8355 hc
  · exact exists_8356 hc
  · exact exists_8357 hc
  · exact exists_8358 hc
  · exact exists_8359 hc
  · exact exists_8360 hc
  · exact exists_8361 hc
  · exact exists_8362 hc
  · exact exists_8363 hc
  · exact exists_8364 hc
  · exact exists_8365 hc
  · exact exists_8366 hc
  · exact exists_8367 hc
  · exact exists_8368 hc
  · exact exists_8369 hc
  · exact exists_8370 hc
private theorem exists_block_8371_8390 (n : ℕ) (hlo : 8371 ≤ n) (hhi : n ≤ 8390) (hc : (Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ n = p + q + (n % 2) * q := by
  interval_cases n
  · exact exists_8371 hc
  · exact exists_8372 hc
  · exact exists_8373 hc
  · exact exists_8374 hc
  · exact exists_8375 hc
  · exact exists_8376 hc
  · exact exists_8377 hc
  · exact exists_8378 hc
  · exact exists_8379 hc
  · exact exists_8380 hc
  · exact exists_8381 hc
  · exact exists_8382 hc
  · exact exists_8383 hc
  · exact exists_8384 hc
  · exact exists_8385 hc
  · exact exists_8386 hc
  · exact exists_8387 hc
  · exact exists_8388 hc
  · exact exists_8389 hc
  · exact exists_8390 hc
private theorem exists_block_8391_8410 (n : ℕ) (hlo : 8391 ≤ n) (hhi : n ≤ 8410) (hc : (Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ n = p + q + (n % 2) * q := by
  interval_cases n
  · exact exists_8391 hc
  · exact exists_8392 hc
  · exact exists_8393 hc
  · exact exists_8394 hc
  · exact exists_8395 hc
  · exact exists_8396 hc
  · exact exists_8397 hc
  · exact exists_8398 hc
  · exact exists_8399 hc
  · exact exists_8400 hc
  · exact exists_8401 hc
  · exact exists_8402 hc
  · exact exists_8403 hc
  · exact exists_8404 hc
  · exact exists_8405 hc
  · exact exists_8406 hc
  · exact exists_8407 hc
  · exact exists_8408 hc
  · exact exists_8409 hc
  · exact exists_8410 hc
private theorem exists_block_8411_8430 (n : ℕ) (hlo : 8411 ≤ n) (hhi : n ≤ 8430) (hc : (Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ n = p + q + (n % 2) * q := by
  interval_cases n
  · exact exists_8411 hc
  · exact exists_8412 hc
  · exact exists_8413 hc
  · exact exists_8414 hc
  · exact exists_8415 hc
  · exact exists_8416 hc
  · exact exists_8417 hc
  · exact exists_8418 hc
  · exact exists_8419 hc
  · exact exists_8420 hc
  · exact exists_8421 hc
  · exact exists_8422 hc
  · exact exists_8423 hc
  · exact exists_8424 hc
  · exact exists_8425 hc
  · exact exists_8426 hc
  · exact exists_8427 hc
  · exact exists_8428 hc
  · exact exists_8429 hc
  · exact exists_8430 hc
private theorem exists_block_8431_8450 (n : ℕ) (hlo : 8431 ≤ n) (hhi : n ≤ 8450) (hc : (Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ n = p + q + (n % 2) * q := by
  interval_cases n
  · exact exists_8431 hc
  · exact exists_8432 hc
  · exact exists_8433 hc
  · exact exists_8434 hc
  · exact exists_8435 hc
  · exact exists_8436 hc
  · exact exists_8437 hc
  · exact exists_8438 hc
  · exact exists_8439 hc
  · exact exists_8440 hc
  · exact exists_8441 hc
  · exact exists_8442 hc
  · exact exists_8443 hc
  · exact exists_8444 hc
  · exact exists_8445 hc
  · exact exists_8446 hc
  · exact exists_8447 hc
  · exact exists_8448 hc
  · exact exists_8449 hc
  · exact exists_8450 hc
private theorem exists_block_8451_8470 (n : ℕ) (hlo : 8451 ≤ n) (hhi : n ≤ 8470) (hc : (Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ n = p + q + (n % 2) * q := by
  interval_cases n
  · exact exists_8451 hc
  · exact exists_8452 hc
  · exact exists_8453 hc
  · exact exists_8454 hc
  · exact exists_8455 hc
  · exact exists_8456 hc
  · exact exists_8457 hc
  · exact exists_8458 hc
  · exact exists_8459 hc
  · exact exists_8460 hc
  · exact exists_8461 hc
  · exact exists_8462 hc
  · exact exists_8463 hc
  · exact exists_8464 hc
  · exact exists_8465 hc
  · exact exists_8466 hc
  · exact exists_8467 hc
  · exact exists_8468 hc
  · exact exists_8469 hc
  · exact exists_8470 hc
private theorem exists_block_8471_8490 (n : ℕ) (hlo : 8471 ≤ n) (hhi : n ≤ 8490) (hc : (Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ n = p + q + (n % 2) * q := by
  interval_cases n
  · exact exists_8471 hc
  · exact exists_8472 hc
  · exact exists_8473 hc
  · exact exists_8474 hc
  · exact exists_8475 hc
  · exact exists_8476 hc
  · exact exists_8477 hc
  · exact exists_8478 hc
  · exact exists_8479 hc
  · exact exists_8480 hc
  · exact exists_8481 hc
  · exact exists_8482 hc
  · exact exists_8483 hc
  · exact exists_8484 hc
  · exact exists_8485 hc
  · exact exists_8486 hc
  · exact exists_8487 hc
  · exact exists_8488 hc
  · exact exists_8489 hc
  · exact exists_8490 hc
private theorem exists_block_8491_8510 (n : ℕ) (hlo : 8491 ≤ n) (hhi : n ≤ 8510) (hc : (Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ n = p + q + (n % 2) * q := by
  interval_cases n
  · exact exists_8491 hc
  · exact exists_8492 hc
  · exact exists_8493 hc
  · exact exists_8494 hc
  · exact exists_8495 hc
  · exact exists_8496 hc
  · exact exists_8497 hc
  · exact exists_8498 hc
  · exact exists_8499 hc
  · exact exists_8500 hc
  · exact exists_8501 hc
  · exact exists_8502 hc
  · exact exists_8503 hc
  · exact exists_8504 hc
  · exact exists_8505 hc
  · exact exists_8506 hc
  · exact exists_8507 hc
  · exact exists_8508 hc
  · exact exists_8509 hc
  · exact exists_8510 hc
private theorem exists_block_8511_8530 (n : ℕ) (hlo : 8511 ≤ n) (hhi : n ≤ 8530) (hc : (Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ n = p + q + (n % 2) * q := by
  interval_cases n
  · exact exists_8511 hc
  · exact exists_8512 hc
  · exact exists_8513 hc
  · exact exists_8514 hc
  · exact exists_8515 hc
  · exact exists_8516 hc
  · exact exists_8517 hc
  · exact exists_8518 hc
  · exact exists_8519 hc
  · exact exists_8520 hc
  · exact exists_8521 hc
  · exact exists_8522 hc
  · exact exists_8523 hc
  · exact exists_8524 hc
  · exact exists_8525 hc
  · exact exists_8526 hc
  · exact exists_8527 hc
  · exact exists_8528 hc
  · exact exists_8529 hc
  · exact exists_8530 hc
private theorem exists_block_8531_8550 (n : ℕ) (hlo : 8531 ≤ n) (hhi : n ≤ 8550) (hc : (Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ n = p + q + (n % 2) * q := by
  interval_cases n
  · exact exists_8531 hc
  · exact exists_8532 hc
  · exact exists_8533 hc
  · exact exists_8534 hc
  · exact exists_8535 hc
  · exact exists_8536 hc
  · exact exists_8537 hc
  · exact exists_8538 hc
  · exact exists_8539 hc
  · exact exists_8540 hc
  · exact exists_8541 hc
  · exact exists_8542 hc
  · exact exists_8543 hc
  · exact exists_8544 hc
  · exact exists_8545 hc
  · exact exists_8546 hc
  · exact exists_8547 hc
  · exact exists_8548 hc
  · exact exists_8549 hc
  · exact exists_8550 hc
private theorem exists_block_8551_8570 (n : ℕ) (hlo : 8551 ≤ n) (hhi : n ≤ 8570) (hc : (Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ n = p + q + (n % 2) * q := by
  interval_cases n
  · exact exists_8551 hc
  · exact exists_8552 hc
  · exact exists_8553 hc
  · exact exists_8554 hc
  · exact exists_8555 hc
  · exact exists_8556 hc
  · exact exists_8557 hc
  · exact exists_8558 hc
  · exact exists_8559 hc
  · exact exists_8560 hc
  · exact exists_8561 hc
  · exact exists_8562 hc
  · exact exists_8563 hc
  · exact exists_8564 hc
  · exact exists_8565 hc
  · exact exists_8566 hc
  · exact exists_8567 hc
  · exact exists_8568 hc
  · exact exists_8569 hc
  · exact exists_8570 hc

private theorem exists_of_range (n : ℕ) (hn : 8270 < n) (hN : n ≤ 8570) (hc : (Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ n = p + q + (n % 2) * q := by
  rcases Nat.lt_or_ge n 8291 with h8291 | h8291
  · exact exists_block_8271_8290 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h8291) hc
  rcases Nat.lt_or_ge n 8311 with h8311 | h8311
  · exact exists_block_8291_8310 n h8291 (Nat.lt_succ_iff.mp h8311) hc
  rcases Nat.lt_or_ge n 8331 with h8331 | h8331
  · exact exists_block_8311_8330 n h8311 (Nat.lt_succ_iff.mp h8331) hc
  rcases Nat.lt_or_ge n 8351 with h8351 | h8351
  · exact exists_block_8331_8350 n h8331 (Nat.lt_succ_iff.mp h8351) hc
  rcases Nat.lt_or_ge n 8371 with h8371 | h8371
  · exact exists_block_8351_8370 n h8351 (Nat.lt_succ_iff.mp h8371) hc
  rcases Nat.lt_or_ge n 8391 with h8391 | h8391
  · exact exists_block_8371_8390 n h8371 (Nat.lt_succ_iff.mp h8391) hc
  rcases Nat.lt_or_ge n 8411 with h8411 | h8411
  · exact exists_block_8391_8410 n h8391 (Nat.lt_succ_iff.mp h8411) hc
  rcases Nat.lt_or_ge n 8431 with h8431 | h8431
  · exact exists_block_8411_8430 n h8411 (Nat.lt_succ_iff.mp h8431) hc
  rcases Nat.lt_or_ge n 8451 with h8451 | h8451
  · exact exists_block_8431_8450 n h8431 (Nat.lt_succ_iff.mp h8451) hc
  rcases Nat.lt_or_ge n 8471 with h8471 | h8471
  · exact exists_block_8451_8470 n h8451 (Nat.lt_succ_iff.mp h8471) hc
  rcases Nat.lt_or_ge n 8491 with h8491 | h8491
  · exact exists_block_8471_8490 n h8471 (Nat.lt_succ_iff.mp h8491) hc
  rcases Nat.lt_or_ge n 8511 with h8511 | h8511
  · exact exists_block_8491_8510 n h8491 (Nat.lt_succ_iff.mp h8511) hc
  rcases Nat.lt_or_ge n 8531 with h8531 | h8531
  · exact exists_block_8511_8530 n h8511 (Nat.lt_succ_iff.mp h8531) hc
  rcases Nat.lt_or_ge n 8551 with h8551 | h8551
  · exact exists_block_8531_8550 n h8531 (Nat.lt_succ_iff.mp h8551) hc
  exact exists_block_8551_8570 n h8551 hN hc

def H1 : Prop :=
  ∀ n : ℕ, 8270 < n → n ≤ 8570 → ((Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ n = p + q + (n % 2) * q

def H2 : Prop :=
  ∀ n : ℕ, 8570 < n → ((Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ n = p + q + (n % 2) * q

theorem H1_holds : H1 := by
  intro n hn hN hc
  exact exists_of_range n hn hN hc

theorem main : H1 → H2 → OMA.R_oeis_a220091_R1.H2 := by
  intro h1 h2 n hn hc
  rcases Nat.lt_or_ge 8570 n with h | h
  · exact h2 n h hc
  · exact h1 n hn h hc

end OMA.R_oeis_a220091_R1_H2_R1
