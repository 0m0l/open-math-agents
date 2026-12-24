import OMAReductions.R_oeis_a387385_R1
import Mathlib.NumberTheory.LucasPrimality

/-! The finite offset cover and primality witnesses were computed by QYshen-0521 with Codex. The Lucas checker is adapted from @teamwong111, A004277.R1.H2.R1.H1. -/
namespace TupleCover
/-- Binary modular exponentiation with a sufficient number of bit positions. -/
def powMod (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, a, e =>
    if e = 0 then 1 else
      (powMod p fuel (a * a % p) (e / 2) * (if e % 2 = 0 then 1 else a)) % p

theorem powMod_cast {p : ℕ} (fuel a e : ℕ) (h : e < 2 ^ fuel) :
    (powMod p fuel a e : ZMod p) = (a : ZMod p) ^ e := by
  induction fuel generalizing a e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this, powMod]
  | succ fuel ih =>
    by_cases he : e = 0
    · simp [he, powMod]
    have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ] at h; omega
    have hh := ih (a * a % p) (e / 2) hhalf
    simp only [powMod, if_neg he, ZMod.natCast_mod, Nat.cast_mul, hh]
    rw [← sq, ← pow_mul]
    split_ifs with hpar
    · have h' : 2 * (e / 2) = e := by omega
      simp [h']
    · have h' : 2 * (e / 2) + 1 = e := by omega
      rw [← pow_succ, h']

theorem powMod_lt {p : ℕ} (hp : 1 < p) (fuel a e : ℕ) : powMod p fuel a e < p := by
  cases fuel <;> simp only [powMod]
  · exact hp
  · split <;> first | exact hp | exact Nat.mod_lt _ (by omega)

theorem powTest {p : ℕ} (hp : 1 < p) (fuel a e : ℕ) (he : e < 2 ^ fuel) :
    powMod p fuel a e = 1 ↔ (a : ZMod p) ^ e = 1 := by
  rw [← powMod_cast fuel a e he]
  constructor
  · intro h
    rw [h, Nat.cast_one]
  · intro h
    have hz := congrArg ZMod.val h
    simpa [ZMod.val_natCast_of_lt (powMod_lt hp fuel a e), ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp] using hz

/-- Factor lists contain repeated primes so their ordinary product is exactly p−1. -/
structure Entry where
  p : ℕ
  a : ℕ
  factors : List ℕ

def Entry.good (known : List ℕ) (u : Entry) : Bool :=
  decide (1 < u.p) && decide (u.p < 2 ^ 72) && decide (u.factors.prod = u.p - 1) &&
  decide (powMod u.p 72 u.a (u.p - 1) = 1) &&
  u.factors.all fun q => known.contains q && decide (powMod u.p 72 u.a ((u.p - 1) / q) ≠ 1)

theorem Entry.sound {known : List ℕ} (hk : ∀ q ∈ known, Nat.Prime q) {u : Entry}
    (h : u.good known = true) : u.p.Prime := by
  simp only [Entry.good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨hp, hb⟩, hprod⟩, hpow⟩, hs⟩ := h
  apply lucas_primality u.p (u.a : ZMod u.p)
  · exact (powTest hp 72 _ _ (by omega)).mp hpow
  · intro q hq hd
    rw [← hprod] at hd
    have ex : ∀ (l : List ℕ), q ∣ l.prod → ∃ r ∈ l, q ∣ r := by
      intro l
      induction l with
      | nil => simp [hq.not_dvd_one]
      | cons a l ih =>
        intro ha
        rcases hq.dvd_mul.mp ha with ha | hl
        · exact ⟨a, List.mem_cons_self, ha⟩
        · obtain ⟨r,hr,hr'⟩ := ih hl
          exact ⟨r, List.mem_cons_of_mem _ hr, hr'⟩
    obtain ⟨r, hr, hdvd⟩ := ex _ hd
    have := (hs r hr).1
    have heq := (Nat.prime_dvd_prime_iff_eq hq (hk r this)).mp hdvd
    subst r
    exact ((powTest hp 72 _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))).not).mp
      (hs q hr).2

private theorem pr2 : Nat.Prime 2 := by decide
private theorem pr3 : Nat.Prime 3 := by decide
private theorem pr5 : Nat.Prime 5 := by decide
private theorem pr7 : Nat.Prime 7 := by decide
private theorem pr11 : Nat.Prime 11 := by decide
private theorem pr13 : Nat.Prime 13 := by decide
private theorem pr17 : Nat.Prime 17 := by decide
private theorem pr19 : Nat.Prime 19 := by decide
private theorem pr23 : Nat.Prime 23 := by decide
private theorem pr29 : Nat.Prime 29 := by decide
private theorem pr31 : Nat.Prime 31 := by decide
private theorem pr37 : Nat.Prime 37 := by decide
private theorem pr41 : Nat.Prime 41 := by decide
private theorem pr43 : Nat.Prime 43 := by decide
private theorem pr47 : Nat.Prime 47 := by decide
private theorem pr53 : Nat.Prime 53 := by decide
private theorem pr59 : Nat.Prime 59 := by decide
private theorem pr61 : Nat.Prime 61 := by decide
private theorem pr67 : Nat.Prime 67 := by decide
private theorem pr71 : Nat.Prime 71 := by decide
private theorem pr73 : Nat.Prime 73 := by decide
private theorem pr79 : Nat.Prime 79 := by decide
private theorem pr83 : Nat.Prime 83 := by decide
private theorem pr89 : Nat.Prime 89 := by decide
private theorem pr97 : Nat.Prime 97 := by decide
private theorem pr101 : Nat.Prime 101 :=
  Entry.sound (known := [2, 2, 5, 5]) (u := ⟨101, 2, [2, 2, 5, 5]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5]; simp)
    (by decide +kernel)

private theorem pr103 : Nat.Prime 103 :=
  Entry.sound (known := [2, 3, 17]) (u := ⟨103, 5, [2, 3, 17]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr17]; simp)
    (by decide +kernel)

private theorem pr107 : Nat.Prime 107 :=
  Entry.sound (known := [2, 53]) (u := ⟨107, 2, [2, 53]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr53]; simp)
    (by decide +kernel)

private theorem pr109 : Nat.Prime 109 :=
  Entry.sound (known := [2, 2, 3, 3, 3]) (u := ⟨109, 6, [2, 2, 3, 3, 3]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3]; simp)
    (by decide +kernel)

private theorem pr113 : Nat.Prime 113 :=
  Entry.sound (known := [2, 2, 2, 2, 7]) (u := ⟨113, 3, [2, 2, 2, 2, 7]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7]; simp)
    (by decide +kernel)

private theorem pr127 : Nat.Prime 127 :=
  Entry.sound (known := [2, 3, 3, 7]) (u := ⟨127, 3, [2, 3, 3, 7]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7]; simp)
    (by decide +kernel)

private theorem pr131 : Nat.Prime 131 :=
  Entry.sound (known := [2, 5, 13]) (u := ⟨131, 2, [2, 5, 13]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr13]; simp)
    (by decide +kernel)

private theorem pr137 : Nat.Prime 137 :=
  Entry.sound (known := [2, 2, 2, 17]) (u := ⟨137, 3, [2, 2, 2, 17]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr17]; simp)
    (by decide +kernel)

private theorem pr139 : Nat.Prime 139 :=
  Entry.sound (known := [2, 3, 23]) (u := ⟨139, 2, [2, 3, 23]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr23]; simp)
    (by decide +kernel)

private theorem pr149 : Nat.Prime 149 :=
  Entry.sound (known := [2, 2, 37]) (u := ⟨149, 2, [2, 2, 37]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr37]; simp)
    (by decide +kernel)

private theorem pr151 : Nat.Prime 151 :=
  Entry.sound (known := [2, 3, 5, 5]) (u := ⟨151, 6, [2, 3, 5, 5]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5]; simp)
    (by decide +kernel)

private theorem pr157 : Nat.Prime 157 :=
  Entry.sound (known := [2, 2, 3, 13]) (u := ⟨157, 5, [2, 2, 3, 13]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr13]; simp)
    (by decide +kernel)

private theorem pr163 : Nat.Prime 163 :=
  Entry.sound (known := [2, 3, 3, 3, 3]) (u := ⟨163, 2, [2, 3, 3, 3, 3]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3]; simp)
    (by decide +kernel)

private theorem pr167 : Nat.Prime 167 :=
  Entry.sound (known := [2, 83]) (u := ⟨167, 5, [2, 83]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr83]; simp)
    (by decide +kernel)

private theorem pr173 : Nat.Prime 173 :=
  Entry.sound (known := [2, 2, 43]) (u := ⟨173, 2, [2, 2, 43]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr43]; simp)
    (by decide +kernel)

private theorem pr179 : Nat.Prime 179 :=
  Entry.sound (known := [2, 89]) (u := ⟨179, 2, [2, 89]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr89]; simp)
    (by decide +kernel)

private theorem pr181 : Nat.Prime 181 :=
  Entry.sound (known := [2, 2, 3, 3, 5]) (u := ⟨181, 2, [2, 2, 3, 3, 5]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5]; simp)
    (by decide +kernel)

private theorem pr191 : Nat.Prime 191 :=
  Entry.sound (known := [2, 5, 19]) (u := ⟨191, 19, [2, 5, 19]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr19]; simp)
    (by decide +kernel)

private theorem pr193 : Nat.Prime 193 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 3]) (u := ⟨193, 5, [2, 2, 2, 2, 2, 2, 3]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3]; simp)
    (by decide +kernel)

private theorem pr197 : Nat.Prime 197 :=
  Entry.sound (known := [2, 2, 7, 7]) (u := ⟨197, 2, [2, 2, 7, 7]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7]; simp)
    (by decide +kernel)

private theorem pr199 : Nat.Prime 199 :=
  Entry.sound (known := [2, 3, 3, 11]) (u := ⟨199, 3, [2, 3, 3, 11]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr11]; simp)
    (by decide +kernel)

private theorem pr211 : Nat.Prime 211 :=
  Entry.sound (known := [2, 3, 5, 7]) (u := ⟨211, 2, [2, 3, 5, 7]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr7]; simp)
    (by decide +kernel)

private theorem pr223 : Nat.Prime 223 :=
  Entry.sound (known := [2, 3, 37]) (u := ⟨223, 3, [2, 3, 37]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr37]; simp)
    (by decide +kernel)

private theorem pr227 : Nat.Prime 227 :=
  Entry.sound (known := [2, 113]) (u := ⟨227, 2, [2, 113]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr113]; simp)
    (by decide +kernel)

private theorem pr229 : Nat.Prime 229 :=
  Entry.sound (known := [2, 2, 3, 19]) (u := ⟨229, 6, [2, 2, 3, 19]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr19]; simp)
    (by decide +kernel)

private theorem pr233 : Nat.Prime 233 :=
  Entry.sound (known := [2, 2, 2, 29]) (u := ⟨233, 3, [2, 2, 2, 29]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr29]; simp)
    (by decide +kernel)

private theorem pr239 : Nat.Prime 239 :=
  Entry.sound (known := [2, 7, 17]) (u := ⟨239, 7, [2, 7, 17]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr17]; simp)
    (by decide +kernel)

private theorem pr241 : Nat.Prime 241 :=
  Entry.sound (known := [2, 2, 2, 2, 3, 5]) (u := ⟨241, 7, [2, 2, 2, 2, 3, 5]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5]; simp)
    (by decide +kernel)

private theorem pr257 : Nat.Prime 257 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 2, 2]) (u := ⟨257, 3, [2, 2, 2, 2, 2, 2, 2, 2]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2]; simp)
    (by decide +kernel)

private theorem pr263 : Nat.Prime 263 :=
  Entry.sound (known := [2, 131]) (u := ⟨263, 5, [2, 131]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr131]; simp)
    (by decide +kernel)

private theorem pr269 : Nat.Prime 269 :=
  Entry.sound (known := [2, 2, 67]) (u := ⟨269, 2, [2, 2, 67]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr67]; simp)
    (by decide +kernel)

private theorem pr271 : Nat.Prime 271 :=
  Entry.sound (known := [2, 3, 3, 3, 5]) (u := ⟨271, 6, [2, 3, 3, 3, 5]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5]; simp)
    (by decide +kernel)

private theorem pr277 : Nat.Prime 277 :=
  Entry.sound (known := [2, 2, 3, 23]) (u := ⟨277, 5, [2, 2, 3, 23]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr23]; simp)
    (by decide +kernel)

private theorem pr281 : Nat.Prime 281 :=
  Entry.sound (known := [2, 2, 2, 5, 7]) (u := ⟨281, 3, [2, 2, 2, 5, 7]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr7]; simp)
    (by decide +kernel)

private theorem pr283 : Nat.Prime 283 :=
  Entry.sound (known := [2, 3, 47]) (u := ⟨283, 3, [2, 3, 47]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr47]; simp)
    (by decide +kernel)

private theorem pr293 : Nat.Prime 293 :=
  Entry.sound (known := [2, 2, 73]) (u := ⟨293, 2, [2, 2, 73]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr73]; simp)
    (by decide +kernel)

private theorem pr307 : Nat.Prime 307 :=
  Entry.sound (known := [2, 3, 3, 17]) (u := ⟨307, 5, [2, 3, 3, 17]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr17]; simp)
    (by decide +kernel)

private theorem pr311 : Nat.Prime 311 :=
  Entry.sound (known := [2, 5, 31]) (u := ⟨311, 17, [2, 5, 31]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr31]; simp)
    (by decide +kernel)

private theorem pr331 : Nat.Prime 331 :=
  Entry.sound (known := [2, 3, 5, 11]) (u := ⟨331, 3, [2, 3, 5, 11]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr11]; simp)
    (by decide +kernel)

private theorem pr347 : Nat.Prime 347 :=
  Entry.sound (known := [2, 173]) (u := ⟨347, 2, [2, 173]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr173]; simp)
    (by decide +kernel)

private theorem pr359 : Nat.Prime 359 :=
  Entry.sound (known := [2, 179]) (u := ⟨359, 7, [2, 179]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr179]; simp)
    (by decide +kernel)

private theorem pr367 : Nat.Prime 367 :=
  Entry.sound (known := [2, 3, 61]) (u := ⟨367, 6, [2, 3, 61]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr61]; simp)
    (by decide +kernel)

private theorem pr379 : Nat.Prime 379 :=
  Entry.sound (known := [2, 3, 3, 3, 7]) (u := ⟨379, 2, [2, 3, 3, 3, 7]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7]; simp)
    (by decide +kernel)

private theorem pr389 : Nat.Prime 389 :=
  Entry.sound (known := [2, 2, 97]) (u := ⟨389, 2, [2, 2, 97]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr97]; simp)
    (by decide +kernel)

private theorem pr397 : Nat.Prime 397 :=
  Entry.sound (known := [2, 2, 3, 3, 11]) (u := ⟨397, 5, [2, 2, 3, 3, 11]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr11]; simp)
    (by decide +kernel)

private theorem pr401 : Nat.Prime 401 :=
  Entry.sound (known := [2, 2, 2, 2, 5, 5]) (u := ⟨401, 3, [2, 2, 2, 2, 5, 5]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5]; simp)
    (by decide +kernel)

private theorem pr409 : Nat.Prime 409 :=
  Entry.sound (known := [2, 2, 2, 3, 17]) (u := ⟨409, 21, [2, 2, 2, 3, 17]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr17]; simp)
    (by decide +kernel)

private theorem pr419 : Nat.Prime 419 :=
  Entry.sound (known := [2, 11, 19]) (u := ⟨419, 2, [2, 11, 19]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr11,pr19]; simp)
    (by decide +kernel)

private theorem pr421 : Nat.Prime 421 :=
  Entry.sound (known := [2, 2, 3, 5, 7]) (u := ⟨421, 2, [2, 2, 3, 5, 7]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr7]; simp)
    (by decide +kernel)

private theorem pr433 : Nat.Prime 433 :=
  Entry.sound (known := [2, 2, 2, 2, 3, 3, 3]) (u := ⟨433, 5, [2, 2, 2, 2, 3, 3, 3]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3]; simp)
    (by decide +kernel)

private theorem pr439 : Nat.Prime 439 :=
  Entry.sound (known := [2, 3, 73]) (u := ⟨439, 15, [2, 3, 73]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr73]; simp)
    (by decide +kernel)

private theorem pr443 : Nat.Prime 443 :=
  Entry.sound (known := [2, 13, 17]) (u := ⟨443, 2, [2, 13, 17]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr13,pr17]; simp)
    (by decide +kernel)

private theorem pr449 : Nat.Prime 449 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 7]) (u := ⟨449, 3, [2, 2, 2, 2, 2, 2, 7]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7]; simp)
    (by decide +kernel)

private theorem pr461 : Nat.Prime 461 :=
  Entry.sound (known := [2, 2, 5, 23]) (u := ⟨461, 2, [2, 2, 5, 23]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr23]; simp)
    (by decide +kernel)

private theorem pr463 : Nat.Prime 463 :=
  Entry.sound (known := [2, 3, 7, 11]) (u := ⟨463, 3, [2, 3, 7, 11]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr11]; simp)
    (by decide +kernel)

private theorem pr467 : Nat.Prime 467 :=
  Entry.sound (known := [2, 233]) (u := ⟨467, 2, [2, 233]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr233]; simp)
    (by decide +kernel)

private theorem pr479 : Nat.Prime 479 :=
  Entry.sound (known := [2, 239]) (u := ⟨479, 13, [2, 239]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr239]; simp)
    (by decide +kernel)

private theorem pr487 : Nat.Prime 487 :=
  Entry.sound (known := [2, 3, 3, 3, 3, 3]) (u := ⟨487, 3, [2, 3, 3, 3, 3, 3]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3]; simp)
    (by decide +kernel)

private theorem pr491 : Nat.Prime 491 :=
  Entry.sound (known := [2, 5, 7, 7]) (u := ⟨491, 2, [2, 5, 7, 7]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr7]; simp)
    (by decide +kernel)

private theorem pr509 : Nat.Prime 509 :=
  Entry.sound (known := [2, 2, 127]) (u := ⟨509, 2, [2, 2, 127]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr127]; simp)
    (by decide +kernel)

private theorem pr523 : Nat.Prime 523 :=
  Entry.sound (known := [2, 3, 3, 29]) (u := ⟨523, 2, [2, 3, 3, 29]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr29]; simp)
    (by decide +kernel)

private theorem pr563 : Nat.Prime 563 :=
  Entry.sound (known := [2, 281]) (u := ⟨563, 2, [2, 281]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr281]; simp)
    (by decide +kernel)

private theorem pr571 : Nat.Prime 571 :=
  Entry.sound (known := [2, 3, 5, 19]) (u := ⟨571, 3, [2, 3, 5, 19]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr19]; simp)
    (by decide +kernel)

private theorem pr577 : Nat.Prime 577 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 3, 3]) (u := ⟨577, 5, [2, 2, 2, 2, 2, 2, 3, 3]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3]; simp)
    (by decide +kernel)

private theorem pr587 : Nat.Prime 587 :=
  Entry.sound (known := [2, 293]) (u := ⟨587, 2, [2, 293]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr293]; simp)
    (by decide +kernel)

private theorem pr593 : Nat.Prime 593 :=
  Entry.sound (known := [2, 2, 2, 2, 37]) (u := ⟨593, 3, [2, 2, 2, 2, 37]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr37]; simp)
    (by decide +kernel)

private theorem pr599 : Nat.Prime 599 :=
  Entry.sound (known := [2, 13, 23]) (u := ⟨599, 7, [2, 13, 23]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr13,pr23]; simp)
    (by decide +kernel)

private theorem pr607 : Nat.Prime 607 :=
  Entry.sound (known := [2, 3, 101]) (u := ⟨607, 3, [2, 3, 101]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr101]; simp)
    (by decide +kernel)

private theorem pr613 : Nat.Prime 613 :=
  Entry.sound (known := [2, 2, 3, 3, 17]) (u := ⟨613, 2, [2, 2, 3, 3, 17]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr17]; simp)
    (by decide +kernel)

private theorem pr617 : Nat.Prime 617 :=
  Entry.sound (known := [2, 2, 2, 7, 11]) (u := ⟨617, 3, [2, 2, 2, 7, 11]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr11]; simp)
    (by decide +kernel)

private theorem pr619 : Nat.Prime 619 :=
  Entry.sound (known := [2, 3, 103]) (u := ⟨619, 2, [2, 3, 103]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr103]; simp)
    (by decide +kernel)

private theorem pr631 : Nat.Prime 631 :=
  Entry.sound (known := [2, 3, 3, 5, 7]) (u := ⟨631, 3, [2, 3, 3, 5, 7]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr7]; simp)
    (by decide +kernel)

private theorem pr643 : Nat.Prime 643 :=
  Entry.sound (known := [2, 3, 107]) (u := ⟨643, 11, [2, 3, 107]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr107]; simp)
    (by decide +kernel)

private theorem pr653 : Nat.Prime 653 :=
  Entry.sound (known := [2, 2, 163]) (u := ⟨653, 2, [2, 2, 163]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr163]; simp)
    (by decide +kernel)

private theorem pr659 : Nat.Prime 659 :=
  Entry.sound (known := [2, 7, 47]) (u := ⟨659, 2, [2, 7, 47]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr47]; simp)
    (by decide +kernel)

private theorem pr673 : Nat.Prime 673 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 3, 7]) (u := ⟨673, 5, [2, 2, 2, 2, 2, 3, 7]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7]; simp)
    (by decide +kernel)

private theorem pr677 : Nat.Prime 677 :=
  Entry.sound (known := [2, 2, 13, 13]) (u := ⟨677, 2, [2, 2, 13, 13]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr13]; simp)
    (by decide +kernel)

private theorem pr691 : Nat.Prime 691 :=
  Entry.sound (known := [2, 3, 5, 23]) (u := ⟨691, 3, [2, 3, 5, 23]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr23]; simp)
    (by decide +kernel)

private theorem pr701 : Nat.Prime 701 :=
  Entry.sound (known := [2, 2, 5, 5, 7]) (u := ⟨701, 2, [2, 2, 5, 5, 7]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr7]; simp)
    (by decide +kernel)

private theorem pr719 : Nat.Prime 719 :=
  Entry.sound (known := [2, 359]) (u := ⟨719, 11, [2, 359]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr359]; simp)
    (by decide +kernel)

private theorem pr733 : Nat.Prime 733 :=
  Entry.sound (known := [2, 2, 3, 61]) (u := ⟨733, 6, [2, 2, 3, 61]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr61]; simp)
    (by decide +kernel)

private theorem pr739 : Nat.Prime 739 :=
  Entry.sound (known := [2, 3, 3, 41]) (u := ⟨739, 3, [2, 3, 3, 41]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr41]; simp)
    (by decide +kernel)

private theorem pr743 : Nat.Prime 743 :=
  Entry.sound (known := [2, 7, 53]) (u := ⟨743, 5, [2, 7, 53]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr53]; simp)
    (by decide +kernel)

private theorem pr757 : Nat.Prime 757 :=
  Entry.sound (known := [2, 2, 3, 3, 3, 7]) (u := ⟨757, 2, [2, 2, 3, 3, 3, 7]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7]; simp)
    (by decide +kernel)

private theorem pr761 : Nat.Prime 761 :=
  Entry.sound (known := [2, 2, 2, 5, 19]) (u := ⟨761, 6, [2, 2, 2, 5, 19]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr19]; simp)
    (by decide +kernel)

private theorem pr773 : Nat.Prime 773 :=
  Entry.sound (known := [2, 2, 193]) (u := ⟨773, 2, [2, 2, 193]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr193]; simp)
    (by decide +kernel)

private theorem pr787 : Nat.Prime 787 :=
  Entry.sound (known := [2, 3, 131]) (u := ⟨787, 2, [2, 3, 131]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr131]; simp)
    (by decide +kernel)

private theorem pr809 : Nat.Prime 809 :=
  Entry.sound (known := [2, 2, 2, 101]) (u := ⟨809, 3, [2, 2, 2, 101]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr101]; simp)
    (by decide +kernel)

private theorem pr811 : Nat.Prime 811 :=
  Entry.sound (known := [2, 3, 3, 3, 3, 5]) (u := ⟨811, 3, [2, 3, 3, 3, 3, 5]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5]; simp)
    (by decide +kernel)

private theorem pr821 : Nat.Prime 821 :=
  Entry.sound (known := [2, 2, 5, 41]) (u := ⟨821, 2, [2, 2, 5, 41]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr41]; simp)
    (by decide +kernel)

private theorem pr823 : Nat.Prime 823 :=
  Entry.sound (known := [2, 3, 137]) (u := ⟨823, 3, [2, 3, 137]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr137]; simp)
    (by decide +kernel)

private theorem pr827 : Nat.Prime 827 :=
  Entry.sound (known := [2, 7, 59]) (u := ⟨827, 2, [2, 7, 59]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr59]; simp)
    (by decide +kernel)

private theorem pr839 : Nat.Prime 839 :=
  Entry.sound (known := [2, 419]) (u := ⟨839, 11, [2, 419]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr419]; simp)
    (by decide +kernel)

private theorem pr853 : Nat.Prime 853 :=
  Entry.sound (known := [2, 2, 3, 71]) (u := ⟨853, 2, [2, 2, 3, 71]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr71]; simp)
    (by decide +kernel)

private theorem pr877 : Nat.Prime 877 :=
  Entry.sound (known := [2, 2, 3, 73]) (u := ⟨877, 2, [2, 2, 3, 73]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr73]; simp)
    (by decide +kernel)

private theorem pr887 : Nat.Prime 887 :=
  Entry.sound (known := [2, 443]) (u := ⟨887, 5, [2, 443]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr443]; simp)
    (by decide +kernel)

private theorem pr911 : Nat.Prime 911 :=
  Entry.sound (known := [2, 5, 7, 13]) (u := ⟨911, 17, [2, 5, 7, 13]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr7,pr13]; simp)
    (by decide +kernel)

private theorem pr919 : Nat.Prime 919 :=
  Entry.sound (known := [2, 3, 3, 3, 17]) (u := ⟨919, 7, [2, 3, 3, 3, 17]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr17]; simp)
    (by decide +kernel)

private theorem pr947 : Nat.Prime 947 :=
  Entry.sound (known := [2, 11, 43]) (u := ⟨947, 2, [2, 11, 43]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr11,pr43]; simp)
    (by decide +kernel)

private theorem pr953 : Nat.Prime 953 :=
  Entry.sound (known := [2, 2, 2, 7, 17]) (u := ⟨953, 3, [2, 2, 2, 7, 17]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr17]; simp)
    (by decide +kernel)

private theorem pr1019 : Nat.Prime 1019 :=
  Entry.sound (known := [2, 509]) (u := ⟨1019, 2, [2, 509]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr509]; simp)
    (by decide +kernel)

private theorem pr1021 : Nat.Prime 1021 :=
  Entry.sound (known := [2, 2, 3, 5, 17]) (u := ⟨1021, 10, [2, 2, 3, 5, 17]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr17]; simp)
    (by decide +kernel)

private theorem pr1033 : Nat.Prime 1033 :=
  Entry.sound (known := [2, 2, 2, 3, 43]) (u := ⟨1033, 5, [2, 2, 2, 3, 43]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr43]; simp)
    (by decide +kernel)

private theorem pr1087 : Nat.Prime 1087 :=
  Entry.sound (known := [2, 3, 181]) (u := ⟨1087, 3, [2, 3, 181]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr181]; simp)
    (by decide +kernel)

private theorem pr1093 : Nat.Prime 1093 :=
  Entry.sound (known := [2, 2, 3, 7, 13]) (u := ⟨1093, 5, [2, 2, 3, 7, 13]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr13]; simp)
    (by decide +kernel)

private theorem pr1097 : Nat.Prime 1097 :=
  Entry.sound (known := [2, 2, 2, 137]) (u := ⟨1097, 3, [2, 2, 2, 137]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr137]; simp)
    (by decide +kernel)

private theorem pr1103 : Nat.Prime 1103 :=
  Entry.sound (known := [2, 19, 29]) (u := ⟨1103, 5, [2, 19, 29]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr19,pr29]; simp)
    (by decide +kernel)

private theorem pr1151 : Nat.Prime 1151 :=
  Entry.sound (known := [2, 5, 5, 23]) (u := ⟨1151, 17, [2, 5, 5, 23]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr23]; simp)
    (by decide +kernel)

private theorem pr1163 : Nat.Prime 1163 :=
  Entry.sound (known := [2, 7, 83]) (u := ⟨1163, 5, [2, 7, 83]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr83]; simp)
    (by decide +kernel)

private theorem pr1171 : Nat.Prime 1171 :=
  Entry.sound (known := [2, 3, 3, 5, 13]) (u := ⟨1171, 2, [2, 3, 3, 5, 13]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr13]; simp)
    (by decide +kernel)

private theorem pr1181 : Nat.Prime 1181 :=
  Entry.sound (known := [2, 2, 5, 59]) (u := ⟨1181, 7, [2, 2, 5, 59]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr59]; simp)
    (by decide +kernel)

private theorem pr1193 : Nat.Prime 1193 :=
  Entry.sound (known := [2, 2, 2, 149]) (u := ⟨1193, 3, [2, 2, 2, 149]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr149]; simp)
    (by decide +kernel)

private theorem pr1201 : Nat.Prime 1201 :=
  Entry.sound (known := [2, 2, 2, 2, 3, 5, 5]) (u := ⟨1201, 11, [2, 2, 2, 2, 3, 5, 5]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5]; simp)
    (by decide +kernel)

private theorem pr1213 : Nat.Prime 1213 :=
  Entry.sound (known := [2, 2, 3, 101]) (u := ⟨1213, 2, [2, 2, 3, 101]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr101]; simp)
    (by decide +kernel)

private theorem pr1223 : Nat.Prime 1223 :=
  Entry.sound (known := [2, 13, 47]) (u := ⟨1223, 5, [2, 13, 47]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr13,pr47]; simp)
    (by decide +kernel)

private theorem pr1229 : Nat.Prime 1229 :=
  Entry.sound (known := [2, 2, 307]) (u := ⟨1229, 2, [2, 2, 307]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr307]; simp)
    (by decide +kernel)

private theorem pr1231 : Nat.Prime 1231 :=
  Entry.sound (known := [2, 3, 5, 41]) (u := ⟨1231, 3, [2, 3, 5, 41]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr41]; simp)
    (by decide +kernel)

private theorem pr1249 : Nat.Prime 1249 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 3, 13]) (u := ⟨1249, 7, [2, 2, 2, 2, 2, 3, 13]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr13]; simp)
    (by decide +kernel)

private theorem pr1259 : Nat.Prime 1259 :=
  Entry.sound (known := [2, 17, 37]) (u := ⟨1259, 2, [2, 17, 37]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr17,pr37]; simp)
    (by decide +kernel)

private theorem pr1289 : Nat.Prime 1289 :=
  Entry.sound (known := [2, 2, 2, 7, 23]) (u := ⟨1289, 6, [2, 2, 2, 7, 23]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr23]; simp)
    (by decide +kernel)

private theorem pr1291 : Nat.Prime 1291 :=
  Entry.sound (known := [2, 3, 5, 43]) (u := ⟨1291, 2, [2, 3, 5, 43]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr43]; simp)
    (by decide +kernel)

private theorem pr1301 : Nat.Prime 1301 :=
  Entry.sound (known := [2, 2, 5, 5, 13]) (u := ⟨1301, 2, [2, 2, 5, 5, 13]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr13]; simp)
    (by decide +kernel)

private theorem pr1303 : Nat.Prime 1303 :=
  Entry.sound (known := [2, 3, 7, 31]) (u := ⟨1303, 6, [2, 3, 7, 31]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr31]; simp)
    (by decide +kernel)

private theorem pr1307 : Nat.Prime 1307 :=
  Entry.sound (known := [2, 653]) (u := ⟨1307, 2, [2, 653]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr653]; simp)
    (by decide +kernel)

private theorem pr1321 : Nat.Prime 1321 :=
  Entry.sound (known := [2, 2, 2, 3, 5, 11]) (u := ⟨1321, 13, [2, 2, 2, 3, 5, 11]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr11]; simp)
    (by decide +kernel)

private theorem pr1373 : Nat.Prime 1373 :=
  Entry.sound (known := [2, 2, 7, 7, 7]) (u := ⟨1373, 2, [2, 2, 7, 7, 7]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7]; simp)
    (by decide +kernel)

private theorem pr1409 : Nat.Prime 1409 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 2, 11]) (u := ⟨1409, 3, [2, 2, 2, 2, 2, 2, 2, 11]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr11]; simp)
    (by decide +kernel)

private theorem pr1439 : Nat.Prime 1439 :=
  Entry.sound (known := [2, 719]) (u := ⟨1439, 7, [2, 719]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr719]; simp)
    (by decide +kernel)

private theorem pr1447 : Nat.Prime 1447 :=
  Entry.sound (known := [2, 3, 241]) (u := ⟨1447, 3, [2, 3, 241]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr241]; simp)
    (by decide +kernel)

private theorem pr1489 : Nat.Prime 1489 :=
  Entry.sound (known := [2, 2, 2, 2, 3, 31]) (u := ⟨1489, 14, [2, 2, 2, 2, 3, 31]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr31]; simp)
    (by decide +kernel)

private theorem pr1549 : Nat.Prime 1549 :=
  Entry.sound (known := [2, 2, 3, 3, 43]) (u := ⟨1549, 2, [2, 2, 3, 3, 43]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr43]; simp)
    (by decide +kernel)

private theorem pr1559 : Nat.Prime 1559 :=
  Entry.sound (known := [2, 19, 41]) (u := ⟨1559, 19, [2, 19, 41]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr19,pr41]; simp)
    (by decide +kernel)

private theorem pr1567 : Nat.Prime 1567 :=
  Entry.sound (known := [2, 3, 3, 3, 29]) (u := ⟨1567, 3, [2, 3, 3, 3, 29]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr29]; simp)
    (by decide +kernel)

private theorem pr1579 : Nat.Prime 1579 :=
  Entry.sound (known := [2, 3, 263]) (u := ⟨1579, 3, [2, 3, 263]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr263]; simp)
    (by decide +kernel)

private theorem pr1609 : Nat.Prime 1609 :=
  Entry.sound (known := [2, 2, 2, 3, 67]) (u := ⟨1609, 7, [2, 2, 2, 3, 67]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr67]; simp)
    (by decide +kernel)

private theorem pr1619 : Nat.Prime 1619 :=
  Entry.sound (known := [2, 809]) (u := ⟨1619, 2, [2, 809]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr809]; simp)
    (by decide +kernel)

private theorem pr1621 : Nat.Prime 1621 :=
  Entry.sound (known := [2, 2, 3, 3, 3, 3, 5]) (u := ⟨1621, 2, [2, 2, 3, 3, 3, 3, 5]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5]; simp)
    (by decide +kernel)

private theorem pr1667 : Nat.Prime 1667 :=
  Entry.sound (known := [2, 7, 7, 17]) (u := ⟨1667, 2, [2, 7, 7, 17]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr17]; simp)
    (by decide +kernel)

private theorem pr1721 : Nat.Prime 1721 :=
  Entry.sound (known := [2, 2, 2, 5, 43]) (u := ⟨1721, 3, [2, 2, 2, 5, 43]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr43]; simp)
    (by decide +kernel)

private theorem pr1747 : Nat.Prime 1747 :=
  Entry.sound (known := [2, 3, 3, 97]) (u := ⟨1747, 2, [2, 3, 3, 97]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr97]; simp)
    (by decide +kernel)

private theorem pr1801 : Nat.Prime 1801 :=
  Entry.sound (known := [2, 2, 2, 3, 3, 5, 5]) (u := ⟨1801, 11, [2, 2, 2, 3, 3, 5, 5]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5]; simp)
    (by decide +kernel)

private theorem pr1811 : Nat.Prime 1811 :=
  Entry.sound (known := [2, 5, 181]) (u := ⟨1811, 6, [2, 5, 181]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr181]; simp)
    (by decide +kernel)

private theorem pr1823 : Nat.Prime 1823 :=
  Entry.sound (known := [2, 911]) (u := ⟨1823, 5, [2, 911]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr911]; simp)
    (by decide +kernel)

private theorem pr1847 : Nat.Prime 1847 :=
  Entry.sound (known := [2, 13, 71]) (u := ⟨1847, 5, [2, 13, 71]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr13,pr71]; simp)
    (by decide +kernel)

private theorem pr1889 : Nat.Prime 1889 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 59]) (u := ⟨1889, 3, [2, 2, 2, 2, 2, 59]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr59]; simp)
    (by decide +kernel)

private theorem pr1907 : Nat.Prime 1907 :=
  Entry.sound (known := [2, 953]) (u := ⟨1907, 2, [2, 953]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr953]; simp)
    (by decide +kernel)

private theorem pr1913 : Nat.Prime 1913 :=
  Entry.sound (known := [2, 2, 2, 239]) (u := ⟨1913, 3, [2, 2, 2, 239]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr239]; simp)
    (by decide +kernel)

private theorem pr1931 : Nat.Prime 1931 :=
  Entry.sound (known := [2, 5, 193]) (u := ⟨1931, 2, [2, 5, 193]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr193]; simp)
    (by decide +kernel)

private theorem pr1951 : Nat.Prime 1951 :=
  Entry.sound (known := [2, 3, 5, 5, 13]) (u := ⟨1951, 3, [2, 3, 5, 5, 13]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr13]; simp)
    (by decide +kernel)

private theorem pr1973 : Nat.Prime 1973 :=
  Entry.sound (known := [2, 2, 17, 29]) (u := ⟨1973, 2, [2, 2, 17, 29]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr17,pr29]; simp)
    (by decide +kernel)

private theorem pr1999 : Nat.Prime 1999 :=
  Entry.sound (known := [2, 3, 3, 3, 37]) (u := ⟨1999, 3, [2, 3, 3, 3, 37]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr37]; simp)
    (by decide +kernel)

private theorem pr2003 : Nat.Prime 2003 :=
  Entry.sound (known := [2, 7, 11, 13]) (u := ⟨2003, 5, [2, 7, 11, 13]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr11,pr13]; simp)
    (by decide +kernel)

private theorem pr2039 : Nat.Prime 2039 :=
  Entry.sound (known := [2, 1019]) (u := ⟨2039, 7, [2, 1019]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr1019]; simp)
    (by decide +kernel)

private theorem pr2113 : Nat.Prime 2113 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 3, 11]) (u := ⟨2113, 5, [2, 2, 2, 2, 2, 2, 3, 11]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr11]; simp)
    (by decide +kernel)

private theorem pr2129 : Nat.Prime 2129 :=
  Entry.sound (known := [2, 2, 2, 2, 7, 19]) (u := ⟨2129, 3, [2, 2, 2, 2, 7, 19]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr19]; simp)
    (by decide +kernel)

private theorem pr2131 : Nat.Prime 2131 :=
  Entry.sound (known := [2, 3, 5, 71]) (u := ⟨2131, 2, [2, 3, 5, 71]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr71]; simp)
    (by decide +kernel)

private theorem pr2293 : Nat.Prime 2293 :=
  Entry.sound (known := [2, 2, 3, 191]) (u := ⟨2293, 2, [2, 2, 3, 191]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr191]; simp)
    (by decide +kernel)

private theorem pr2339 : Nat.Prime 2339 :=
  Entry.sound (known := [2, 7, 167]) (u := ⟨2339, 2, [2, 7, 167]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr167]; simp)
    (by decide +kernel)

private theorem pr2393 : Nat.Prime 2393 :=
  Entry.sound (known := [2, 2, 2, 13, 23]) (u := ⟨2393, 3, [2, 2, 2, 13, 23]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr13,pr23]; simp)
    (by decide +kernel)

private theorem pr2423 : Nat.Prime 2423 :=
  Entry.sound (known := [2, 7, 173]) (u := ⟨2423, 5, [2, 7, 173]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr173]; simp)
    (by decide +kernel)

private theorem pr2477 : Nat.Prime 2477 :=
  Entry.sound (known := [2, 2, 619]) (u := ⟨2477, 2, [2, 2, 619]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr619]; simp)
    (by decide +kernel)

private theorem pr2503 : Nat.Prime 2503 :=
  Entry.sound (known := [2, 3, 3, 139]) (u := ⟨2503, 3, [2, 3, 3, 139]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr139]; simp)
    (by decide +kernel)

private theorem pr2549 : Nat.Prime 2549 :=
  Entry.sound (known := [2, 2, 7, 7, 13]) (u := ⟨2549, 2, [2, 2, 7, 7, 13]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr13]; simp)
    (by decide +kernel)

private theorem pr2579 : Nat.Prime 2579 :=
  Entry.sound (known := [2, 1289]) (u := ⟨2579, 2, [2, 1289]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr1289]; simp)
    (by decide +kernel)

private theorem pr2609 : Nat.Prime 2609 :=
  Entry.sound (known := [2, 2, 2, 2, 163]) (u := ⟨2609, 3, [2, 2, 2, 2, 163]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr163]; simp)
    (by decide +kernel)

private theorem pr2693 : Nat.Prime 2693 :=
  Entry.sound (known := [2, 2, 673]) (u := ⟨2693, 2, [2, 2, 673]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr673]; simp)
    (by decide +kernel)

private theorem pr2699 : Nat.Prime 2699 :=
  Entry.sound (known := [2, 19, 71]) (u := ⟨2699, 2, [2, 19, 71]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr19,pr71]; simp)
    (by decide +kernel)

private theorem pr2719 : Nat.Prime 2719 :=
  Entry.sound (known := [2, 3, 3, 151]) (u := ⟨2719, 3, [2, 3, 3, 151]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr151]; simp)
    (by decide +kernel)

private theorem pr2767 : Nat.Prime 2767 :=
  Entry.sound (known := [2, 3, 461]) (u := ⟨2767, 3, [2, 3, 461]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr461]; simp)
    (by decide +kernel)

private theorem pr2791 : Nat.Prime 2791 :=
  Entry.sound (known := [2, 3, 3, 5, 31]) (u := ⟨2791, 6, [2, 3, 3, 5, 31]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr31]; simp)
    (by decide +kernel)

private theorem pr2819 : Nat.Prime 2819 :=
  Entry.sound (known := [2, 1409]) (u := ⟨2819, 2, [2, 1409]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr1409]; simp)
    (by decide +kernel)

private theorem pr2861 : Nat.Prime 2861 :=
  Entry.sound (known := [2, 2, 5, 11, 13]) (u := ⟨2861, 2, [2, 2, 5, 11, 13]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr11,pr13]; simp)
    (by decide +kernel)

private theorem pr2939 : Nat.Prime 2939 :=
  Entry.sound (known := [2, 13, 113]) (u := ⟨2939, 2, [2, 13, 113]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr13,pr113]; simp)
    (by decide +kernel)

private theorem pr2957 : Nat.Prime 2957 :=
  Entry.sound (known := [2, 2, 739]) (u := ⟨2957, 2, [2, 2, 739]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr739]; simp)
    (by decide +kernel)

private theorem pr2969 : Nat.Prime 2969 :=
  Entry.sound (known := [2, 2, 2, 7, 53]) (u := ⟨2969, 3, [2, 2, 2, 7, 53]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr53]; simp)
    (by decide +kernel)

private theorem pr3067 : Nat.Prime 3067 :=
  Entry.sound (known := [2, 3, 7, 73]) (u := ⟨3067, 2, [2, 3, 7, 73]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr73]; simp)
    (by decide +kernel)

private theorem pr3329 : Nat.Prime 3329 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 2, 2, 13]) (u := ⟨3329, 3, [2, 2, 2, 2, 2, 2, 2, 2, 13]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr13]; simp)
    (by decide +kernel)

private theorem pr3461 : Nat.Prime 3461 :=
  Entry.sound (known := [2, 2, 5, 173]) (u := ⟨3461, 2, [2, 2, 5, 173]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr173]; simp)
    (by decide +kernel)

private theorem pr3539 : Nat.Prime 3539 :=
  Entry.sound (known := [2, 29, 61]) (u := ⟨3539, 2, [2, 29, 61]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr29,pr61]; simp)
    (by decide +kernel)

private theorem pr3557 : Nat.Prime 3557 :=
  Entry.sound (known := [2, 2, 7, 127]) (u := ⟨3557, 2, [2, 2, 7, 127]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr127]; simp)
    (by decide +kernel)

private theorem pr3671 : Nat.Prime 3671 :=
  Entry.sound (known := [2, 5, 367]) (u := ⟨3671, 13, [2, 5, 367]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr367]; simp)
    (by decide +kernel)

private theorem pr3701 : Nat.Prime 3701 :=
  Entry.sound (known := [2, 2, 5, 5, 37]) (u := ⟨3701, 2, [2, 2, 5, 5, 37]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr37]; simp)
    (by decide +kernel)

private theorem pr3767 : Nat.Prime 3767 :=
  Entry.sound (known := [2, 7, 269]) (u := ⟨3767, 5, [2, 7, 269]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr269]; simp)
    (by decide +kernel)

private theorem pr3779 : Nat.Prime 3779 :=
  Entry.sound (known := [2, 1889]) (u := ⟨3779, 2, [2, 1889]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr1889]; simp)
    (by decide +kernel)

private theorem pr3863 : Nat.Prime 3863 :=
  Entry.sound (known := [2, 1931]) (u := ⟨3863, 5, [2, 1931]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr1931]; simp)
    (by decide +kernel)

private theorem pr3931 : Nat.Prime 3931 :=
  Entry.sound (known := [2, 3, 5, 131]) (u := ⟨3931, 2, [2, 3, 5, 131]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr131]; simp)
    (by decide +kernel)

private theorem pr3947 : Nat.Prime 3947 :=
  Entry.sound (known := [2, 1973]) (u := ⟨3947, 2, [2, 1973]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr1973]; simp)
    (by decide +kernel)

private theorem pr4049 : Nat.Prime 4049 :=
  Entry.sound (known := [2, 2, 2, 2, 11, 23]) (u := ⟨4049, 3, [2, 2, 2, 2, 11, 23]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr11,pr23]; simp)
    (by decide +kernel)

private theorem pr4079 : Nat.Prime 4079 :=
  Entry.sound (known := [2, 2039]) (u := ⟨4079, 11, [2, 2039]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr2039]; simp)
    (by decide +kernel)

private theorem pr4111 : Nat.Prime 4111 :=
  Entry.sound (known := [2, 3, 5, 137]) (u := ⟨4111, 12, [2, 3, 5, 137]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr137]; simp)
    (by decide +kernel)

private theorem pr4129 : Nat.Prime 4129 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 3, 43]) (u := ⟨4129, 13, [2, 2, 2, 2, 2, 3, 43]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr43]; simp)
    (by decide +kernel)

private theorem pr4261 : Nat.Prime 4261 :=
  Entry.sound (known := [2, 2, 3, 5, 71]) (u := ⟨4261, 2, [2, 2, 3, 5, 71]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr71]; simp)
    (by decide +kernel)

private theorem pr4523 : Nat.Prime 4523 :=
  Entry.sound (known := [2, 7, 17, 19]) (u := ⟨4523, 5, [2, 7, 17, 19]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr17,pr19]; simp)
    (by decide +kernel)

private theorem pr4657 : Nat.Prime 4657 :=
  Entry.sound (known := [2, 2, 2, 2, 3, 97]) (u := ⟨4657, 15, [2, 2, 2, 2, 3, 97]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr97]; simp)
    (by decide +kernel)

private theorem pr4673 : Nat.Prime 4673 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 73]) (u := ⟨4673, 3, [2, 2, 2, 2, 2, 2, 73]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr73]; simp)
    (by decide +kernel)

private theorem pr4679 : Nat.Prime 4679 :=
  Entry.sound (known := [2, 2339]) (u := ⟨4679, 11, [2, 2339]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr2339]; simp)
    (by decide +kernel)

private theorem pr4831 : Nat.Prime 4831 :=
  Entry.sound (known := [2, 3, 5, 7, 23]) (u := ⟨4831, 3, [2, 3, 5, 7, 23]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr7,pr23]; simp)
    (by decide +kernel)

private theorem pr4861 : Nat.Prime 4861 :=
  Entry.sound (known := [2, 2, 3, 3, 3, 3, 3, 5]) (u := ⟨4861, 11, [2, 2, 3, 3, 3, 3, 3, 5]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5]; simp)
    (by decide +kernel)

private theorem pr4993 : Nat.Prime 4993 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 2, 3, 13]) (u := ⟨4993, 5, [2, 2, 2, 2, 2, 2, 2, 3, 13]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr13]; simp)
    (by decide +kernel)

private theorem pr5003 : Nat.Prime 5003 :=
  Entry.sound (known := [2, 41, 61]) (u := ⟨5003, 2, [2, 41, 61]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr41,pr61]; simp)
    (by decide +kernel)

private theorem pr5099 : Nat.Prime 5099 :=
  Entry.sound (known := [2, 2549]) (u := ⟨5099, 2, [2, 2549]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr2549]; simp)
    (by decide +kernel)

private theorem pr5119 : Nat.Prime 5119 :=
  Entry.sound (known := [2, 3, 853]) (u := ⟨5119, 3, [2, 3, 853]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr853]; simp)
    (by decide +kernel)

private theorem pr5171 : Nat.Prime 5171 :=
  Entry.sound (known := [2, 5, 11, 47]) (u := ⟨5171, 2, [2, 5, 11, 47]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr11,pr47]; simp)
    (by decide +kernel)

private theorem pr5273 : Nat.Prime 5273 :=
  Entry.sound (known := [2, 2, 2, 659]) (u := ⟨5273, 3, [2, 2, 2, 659]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr659]; simp)
    (by decide +kernel)

private theorem pr5323 : Nat.Prime 5323 :=
  Entry.sound (known := [2, 3, 887]) (u := ⟨5323, 5, [2, 3, 887]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr887]; simp)
    (by decide +kernel)

private theorem pr5387 : Nat.Prime 5387 :=
  Entry.sound (known := [2, 2693]) (u := ⟨5387, 2, [2, 2693]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr2693]; simp)
    (by decide +kernel)

private theorem pr5399 : Nat.Prime 5399 :=
  Entry.sound (known := [2, 2699]) (u := ⟨5399, 7, [2, 2699]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr2699]; simp)
    (by decide +kernel)

private theorem pr5419 : Nat.Prime 5419 :=
  Entry.sound (known := [2, 3, 3, 7, 43]) (u := ⟨5419, 3, [2, 3, 3, 7, 43]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr43]; simp)
    (by decide +kernel)

private theorem pr5563 : Nat.Prime 5563 :=
  Entry.sound (known := [2, 3, 3, 3, 103]) (u := ⟨5563, 2, [2, 3, 3, 3, 103]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr103]; simp)
    (by decide +kernel)

private theorem pr5639 : Nat.Prime 5639 :=
  Entry.sound (known := [2, 2819]) (u := ⟨5639, 7, [2, 2819]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr2819]; simp)
    (by decide +kernel)

private theorem pr5653 : Nat.Prime 5653 :=
  Entry.sound (known := [2, 2, 3, 3, 157]) (u := ⟨5653, 5, [2, 2, 3, 3, 157]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr157]; simp)
    (by decide +kernel)

private theorem pr5821 : Nat.Prime 5821 :=
  Entry.sound (known := [2, 2, 3, 5, 97]) (u := ⟨5821, 6, [2, 2, 3, 5, 97]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr97]; simp)
    (by decide +kernel)

private theorem pr5857 : Nat.Prime 5857 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 3, 61]) (u := ⟨5857, 7, [2, 2, 2, 2, 2, 3, 61]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr61]; simp)
    (by decide +kernel)

private theorem pr5879 : Nat.Prime 5879 :=
  Entry.sound (known := [2, 2939]) (u := ⟨5879, 11, [2, 2939]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr2939]; simp)
    (by decide +kernel)

private theorem pr5939 : Nat.Prime 5939 :=
  Entry.sound (known := [2, 2969]) (u := ⟨5939, 2, [2, 2969]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr2969]; simp)
    (by decide +kernel)

private theorem pr6221 : Nat.Prime 6221 :=
  Entry.sound (known := [2, 2, 5, 311]) (u := ⟨6221, 3, [2, 2, 5, 311]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr311]; simp)
    (by decide +kernel)

private theorem pr6311 : Nat.Prime 6311 :=
  Entry.sound (known := [2, 5, 631]) (u := ⟨6311, 7, [2, 5, 631]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr631]; simp)
    (by decide +kernel)

private theorem pr6451 : Nat.Prime 6451 :=
  Entry.sound (known := [2, 3, 5, 5, 43]) (u := ⟨6451, 3, [2, 3, 5, 5, 43]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr43]; simp)
    (by decide +kernel)

private theorem pr6491 : Nat.Prime 6491 :=
  Entry.sound (known := [2, 5, 11, 59]) (u := ⟨6491, 2, [2, 5, 11, 59]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr11,pr59]; simp)
    (by decide +kernel)

private theorem pr6619 : Nat.Prime 6619 :=
  Entry.sound (known := [2, 3, 1103]) (u := ⟨6619, 2, [2, 3, 1103]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr1103]; simp)
    (by decide +kernel)

private theorem pr6701 : Nat.Prime 6701 :=
  Entry.sound (known := [2, 2, 5, 5, 67]) (u := ⟨6701, 2, [2, 2, 5, 5, 67]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr67]; simp)
    (by decide +kernel)

private theorem pr6793 : Nat.Prime 6793 :=
  Entry.sound (known := [2, 2, 2, 3, 283]) (u := ⟨6793, 10, [2, 2, 2, 3, 283]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr283]; simp)
    (by decide +kernel)

private theorem pr7079 : Nat.Prime 7079 :=
  Entry.sound (known := [2, 3539]) (u := ⟨7079, 7, [2, 3539]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3539]; simp)
    (by decide +kernel)

private theorem pr7121 : Nat.Prime 7121 :=
  Entry.sound (known := [2, 2, 2, 2, 5, 89]) (u := ⟨7121, 3, [2, 2, 2, 2, 5, 89]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr89]; simp)
    (by decide +kernel)

private theorem pr7129 : Nat.Prime 7129 :=
  Entry.sound (known := [2, 2, 2, 3, 3, 3, 3, 11]) (u := ⟨7129, 7, [2, 2, 2, 3, 3, 3, 3, 11]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr11]; simp)
    (by decide +kernel)

private theorem pr7211 : Nat.Prime 7211 :=
  Entry.sound (known := [2, 5, 7, 103]) (u := ⟨7211, 2, [2, 5, 7, 103]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr7,pr103]; simp)
    (by decide +kernel)

private theorem pr7253 : Nat.Prime 7253 :=
  Entry.sound (known := [2, 2, 7, 7, 37]) (u := ⟨7253, 2, [2, 2, 7, 7, 37]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr37]; simp)
    (by decide +kernel)

private theorem pr7321 : Nat.Prime 7321 :=
  Entry.sound (known := [2, 2, 2, 3, 5, 61]) (u := ⟨7321, 7, [2, 2, 2, 3, 5, 61]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr61]; simp)
    (by decide +kernel)

private theorem pr7393 : Nat.Prime 7393 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 3, 7, 11]) (u := ⟨7393, 5, [2, 2, 2, 2, 2, 3, 7, 11]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr11]; simp)
    (by decide +kernel)

private theorem pr7481 : Nat.Prime 7481 :=
  Entry.sound (known := [2, 2, 2, 5, 11, 17]) (u := ⟨7481, 6, [2, 2, 2, 5, 11, 17]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr11,pr17]; simp)
    (by decide +kernel)

private theorem pr7559 : Nat.Prime 7559 :=
  Entry.sound (known := [2, 3779]) (u := ⟨7559, 13, [2, 3779]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3779]; simp)
    (by decide +kernel)

private theorem pr7583 : Nat.Prime 7583 :=
  Entry.sound (known := [2, 17, 223]) (u := ⟨7583, 5, [2, 17, 223]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr17,pr223]; simp)
    (by decide +kernel)

private theorem pr7717 : Nat.Prime 7717 :=
  Entry.sound (known := [2, 2, 3, 643]) (u := ⟨7717, 2, [2, 2, 3, 643]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr643]; simp)
    (by decide +kernel)

private theorem pr7867 : Nat.Prime 7867 :=
  Entry.sound (known := [2, 3, 3, 19, 23]) (u := ⟨7867, 3, [2, 3, 3, 19, 23]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr19,pr23]; simp)
    (by decide +kernel)

private theorem pr7919 : Nat.Prime 7919 :=
  Entry.sound (known := [2, 37, 107]) (u := ⟨7919, 7, [2, 37, 107]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr37,pr107]; simp)
    (by decide +kernel)

private theorem pr8537 : Nat.Prime 8537 :=
  Entry.sound (known := [2, 2, 2, 11, 97]) (u := ⟨8537, 3, [2, 2, 2, 11, 97]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr11,pr97]; simp)
    (by decide +kernel)

private theorem pr9257 : Nat.Prime 9257 :=
  Entry.sound (known := [2, 2, 2, 13, 89]) (u := ⟨9257, 3, [2, 2, 2, 13, 89]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr13,pr89]; simp)
    (by decide +kernel)

private theorem pr9277 : Nat.Prime 9277 :=
  Entry.sound (known := [2, 2, 3, 773]) (u := ⟨9277, 5, [2, 2, 3, 773]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr773]; simp)
    (by decide +kernel)

private theorem pr9341 : Nat.Prime 9341 :=
  Entry.sound (known := [2, 2, 5, 467]) (u := ⟨9341, 2, [2, 2, 5, 467]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr467]; simp)
    (by decide +kernel)

private theorem pr10799 : Nat.Prime 10799 :=
  Entry.sound (known := [2, 5399]) (u := ⟨10799, 19, [2, 5399]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5399]; simp)
    (by decide +kernel)

private theorem pr10831 : Nat.Prime 10831 :=
  Entry.sound (known := [2, 3, 5, 19, 19]) (u := ⟨10831, 7, [2, 3, 5, 19, 19]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr19]; simp)
    (by decide +kernel)

private theorem pr11279 : Nat.Prime 11279 :=
  Entry.sound (known := [2, 5639]) (u := ⟨11279, 7, [2, 5639]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5639]; simp)
    (by decide +kernel)

private theorem pr11383 : Nat.Prime 11383 :=
  Entry.sound (known := [2, 3, 7, 271]) (u := ⟨11383, 5, [2, 3, 7, 271]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr271]; simp)
    (by decide +kernel)

private theorem pr11393 : Nat.Prime 11393 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 2, 89]) (u := ⟨11393, 3, [2, 2, 2, 2, 2, 2, 2, 89]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr89]; simp)
    (by decide +kernel)

private theorem pr11399 : Nat.Prime 11399 :=
  Entry.sound (known := [2, 41, 139]) (u := ⟨11399, 11, [2, 41, 139]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr41,pr139]; simp)
    (by decide +kernel)

private theorem pr11579 : Nat.Prime 11579 :=
  Entry.sound (known := [2, 7, 827]) (u := ⟨11579, 2, [2, 7, 827]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr827]; simp)
    (by decide +kernel)

private theorem pr11593 : Nat.Prime 11593 :=
  Entry.sound (known := [2, 2, 2, 3, 3, 7, 23]) (u := ⟨11593, 5, [2, 2, 2, 3, 3, 7, 23]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr23]; simp)
    (by decide +kernel)

private theorem pr11743 : Nat.Prime 11743 :=
  Entry.sound (known := [2, 3, 19, 103]) (u := ⟨11743, 3, [2, 3, 19, 103]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr19,pr103]; simp)
    (by decide +kernel)

private theorem pr11927 : Nat.Prime 11927 :=
  Entry.sound (known := [2, 67, 89]) (u := ⟨11927, 5, [2, 67, 89]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr67,pr89]; simp)
    (by decide +kernel)

private theorem pr12143 : Nat.Prime 12143 :=
  Entry.sound (known := [2, 13, 467]) (u := ⟨12143, 10, [2, 13, 467]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr13,pr467]; simp)
    (by decide +kernel)

private theorem pr12277 : Nat.Prime 12277 :=
  Entry.sound (known := [2, 2, 3, 3, 11, 31]) (u := ⟨12277, 2, [2, 2, 3, 3, 11, 31]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr11,pr31]; simp)
    (by decide +kernel)

private theorem pr12457 : Nat.Prime 12457 :=
  Entry.sound (known := [2, 2, 2, 3, 3, 173]) (u := ⟨12457, 10, [2, 2, 2, 3, 3, 173]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr173]; simp)
    (by decide +kernel)

private theorem pr12497 : Nat.Prime 12497 :=
  Entry.sound (known := [2, 2, 2, 2, 11, 71]) (u := ⟨12497, 3, [2, 2, 2, 2, 11, 71]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr11,pr71]; simp)
    (by decide +kernel)

private theorem pr12689 : Nat.Prime 12689 :=
  Entry.sound (known := [2, 2, 2, 2, 13, 61]) (u := ⟨12689, 3, [2, 2, 2, 2, 13, 61]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr13,pr61]; simp)
    (by decide +kernel)

private theorem pr12983 : Nat.Prime 12983 :=
  Entry.sound (known := [2, 6491]) (u := ⟨12983, 5, [2, 6491]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr6491]; simp)
    (by decide +kernel)

private theorem pr13241 : Nat.Prime 13241 :=
  Entry.sound (known := [2, 2, 2, 5, 331]) (u := ⟨13241, 3, [2, 2, 2, 5, 331]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr331]; simp)
    (by decide +kernel)

private theorem pr13553 : Nat.Prime 13553 :=
  Entry.sound (known := [2, 2, 2, 2, 7, 11, 11]) (u := ⟨13553, 3, [2, 2, 2, 2, 7, 11, 11]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr11]; simp)
    (by decide +kernel)

private theorem pr14009 : Nat.Prime 14009 :=
  Entry.sound (known := [2, 2, 2, 17, 103]) (u := ⟨14009, 3, [2, 2, 2, 17, 103]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr17,pr103]; simp)
    (by decide +kernel)

private theorem pr14071 : Nat.Prime 14071 :=
  Entry.sound (known := [2, 3, 5, 7, 67]) (u := ⟨14071, 7, [2, 3, 5, 7, 67]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr7,pr67]; simp)
    (by decide +kernel)

private theorem pr14159 : Nat.Prime 14159 :=
  Entry.sound (known := [2, 7079]) (u := ⟨14159, 13, [2, 7079]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7079]; simp)
    (by decide +kernel)

private theorem pr14173 : Nat.Prime 14173 :=
  Entry.sound (known := [2, 2, 3, 1181]) (u := ⟨14173, 2, [2, 2, 3, 1181]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr1181]; simp)
    (by decide +kernel)

private theorem pr14653 : Nat.Prime 14653 :=
  Entry.sound (known := [2, 2, 3, 3, 11, 37]) (u := ⟨14653, 2, [2, 2, 3, 3, 11, 37]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr11,pr37]; simp)
    (by decide +kernel)

private theorem pr14869 : Nat.Prime 14869 :=
  Entry.sound (known := [2, 2, 3, 3, 7, 59]) (u := ⟨14869, 2, [2, 2, 3, 3, 7, 59]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr59]; simp)
    (by decide +kernel)

private theorem pr15359 : Nat.Prime 15359 :=
  Entry.sound (known := [2, 7, 1097]) (u := ⟨15359, 11, [2, 7, 1097]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr1097]; simp)
    (by decide +kernel)

private theorem pr15443 : Nat.Prime 15443 :=
  Entry.sound (known := [2, 7, 1103]) (u := ⟨15443, 2, [2, 7, 1103]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr1103]; simp)
    (by decide +kernel)

private theorem pr16301 : Nat.Prime 16301 :=
  Entry.sound (known := [2, 2, 5, 5, 163]) (u := ⟨16301, 2, [2, 2, 5, 5, 163]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr163]; simp)
    (by decide +kernel)

private theorem pr16607 : Nat.Prime 16607 :=
  Entry.sound (known := [2, 19, 19, 23]) (u := ⟨16607, 5, [2, 19, 19, 23]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr19,pr23]; simp)
    (by decide +kernel)

private theorem pr16843 : Nat.Prime 16843 :=
  Entry.sound (known := [2, 3, 7, 401]) (u := ⟨16843, 2, [2, 3, 7, 401]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr401]; simp)
    (by decide +kernel)

private theorem pr17393 : Nat.Prime 17393 :=
  Entry.sound (known := [2, 2, 2, 2, 1087]) (u := ⟨17393, 3, [2, 2, 2, 2, 1087]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr1087]; simp)
    (by decide +kernel)

private theorem pr18973 : Nat.Prime 18973 :=
  Entry.sound (known := [2, 2, 3, 3, 17, 31]) (u := ⟨18973, 2, [2, 2, 3, 3, 17, 31]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr17,pr31]; simp)
    (by decide +kernel)

private theorem pr19249 : Nat.Prime 19249 :=
  Entry.sound (known := [2, 2, 2, 2, 3, 401]) (u := ⟨19249, 7, [2, 2, 2, 2, 3, 401]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr401]; simp)
    (by decide +kernel)

private theorem pr20147 : Nat.Prime 20147 :=
  Entry.sound (known := [2, 7, 1439]) (u := ⟨20147, 6, [2, 7, 1439]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr1439]; simp)
    (by decide +kernel)

private theorem pr20269 : Nat.Prime 20269 :=
  Entry.sound (known := [2, 2, 3, 3, 563]) (u := ⟨20269, 2, [2, 2, 3, 3, 563]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr563]; simp)
    (by decide +kernel)

private theorem pr22613 : Nat.Prime 22613 :=
  Entry.sound (known := [2, 2, 5653]) (u := ⟨22613, 2, [2, 2, 5653]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5653]; simp)
    (by decide +kernel)

private theorem pr23063 : Nat.Prime 23063 :=
  Entry.sound (known := [2, 13, 887]) (u := ⟨23063, 5, [2, 13, 887]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr13,pr887]; simp)
    (by decide +kernel)

private theorem pr24697 : Nat.Prime 24697 :=
  Entry.sound (known := [2, 2, 2, 3, 3, 7, 7, 7]) (u := ⟨24697, 5, [2, 2, 2, 3, 3, 7, 7, 7]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7]; simp)
    (by decide +kernel)

private theorem pr24923 : Nat.Prime 24923 :=
  Entry.sound (known := [2, 17, 733]) (u := ⟨24923, 2, [2, 17, 733]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr17,pr733]; simp)
    (by decide +kernel)

private theorem pr25031 : Nat.Prime 25031 :=
  Entry.sound (known := [2, 5, 2503]) (u := ⟨25031, 13, [2, 5, 2503]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr2503]; simp)
    (by decide +kernel)

private theorem pr25261 : Nat.Prime 25261 :=
  Entry.sound (known := [2, 2, 3, 5, 421]) (u := ⟨25261, 7, [2, 2, 3, 5, 421]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr421]; simp)
    (by decide +kernel)

private theorem pr25819 : Nat.Prime 25819 :=
  Entry.sound (known := [2, 3, 13, 331]) (u := ⟨25819, 3, [2, 3, 13, 331]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr13,pr331]; simp)
    (by decide +kernel)

private theorem pr27107 : Nat.Prime 27107 :=
  Entry.sound (known := [2, 13553]) (u := ⟨27107, 2, [2, 13553]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr13553]; simp)
    (by decide +kernel)

private theorem pr27809 : Nat.Prime 27809 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 11, 79]) (u := ⟨27809, 3, [2, 2, 2, 2, 2, 11, 79]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr11,pr79]; simp)
    (by decide +kernel)

private theorem pr28019 : Nat.Prime 28019 :=
  Entry.sound (known := [2, 14009]) (u := ⟨28019, 2, [2, 14009]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr14009]; simp)
    (by decide +kernel)

private theorem pr31151 : Nat.Prime 31151 :=
  Entry.sound (known := [2, 5, 5, 7, 89]) (u := ⟨31151, 7, [2, 5, 5, 7, 89]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr7,pr89]; simp)
    (by decide +kernel)

private theorem pr31247 : Nat.Prime 31247 :=
  Entry.sound (known := [2, 17, 919]) (u := ⟨31247, 5, [2, 17, 919]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr17,pr919]; simp)
    (by decide +kernel)

private theorem pr31469 : Nat.Prime 31469 :=
  Entry.sound (known := [2, 2, 7867]) (u := ⟨31469, 2, [2, 2, 7867]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7867]; simp)
    (by decide +kernel)

private theorem pr31799 : Nat.Prime 31799 :=
  Entry.sound (known := [2, 13, 1223]) (u := ⟨31799, 11, [2, 13, 1223]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr13,pr1223]; simp)
    (by decide +kernel)

private theorem pr32633 : Nat.Prime 32633 :=
  Entry.sound (known := [2, 2, 2, 4079]) (u := ⟨32633, 3, [2, 2, 2, 4079]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr4079]; simp)
    (by decide +kernel)

private theorem pr34487 : Nat.Prime 34487 :=
  Entry.sound (known := [2, 43, 401]) (u := ⟨34487, 5, [2, 43, 401]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr43,pr401]; simp)
    (by decide +kernel)

private theorem pr37337 : Nat.Prime 37337 :=
  Entry.sound (known := [2, 2, 2, 13, 359]) (u := ⟨37337, 3, [2, 2, 2, 13, 359]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr13,pr359]; simp)
    (by decide +kernel)

private theorem pr40343 : Nat.Prime 40343 :=
  Entry.sound (known := [2, 23, 877]) (u := ⟨40343, 5, [2, 23, 877]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr23,pr877]; simp)
    (by decide +kernel)

private theorem pr40759 : Nat.Prime 40759 :=
  Entry.sound (known := [2, 3, 6793]) (u := ⟨40759, 3, [2, 3, 6793]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr6793]; simp)
    (by decide +kernel)

private theorem pr41257 : Nat.Prime 41257 :=
  Entry.sound (known := [2, 2, 2, 3, 3, 3, 191]) (u := ⟨41257, 5, [2, 2, 2, 3, 3, 3, 191]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr191]; simp)
    (by decide +kernel)

private theorem pr41957 : Nat.Prime 41957 :=
  Entry.sound (known := [2, 2, 17, 617]) (u := ⟨41957, 2, [2, 2, 17, 617]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr17,pr617]; simp)
    (by decide +kernel)

private theorem pr43499 : Nat.Prime 43499 :=
  Entry.sound (known := [2, 7, 13, 239]) (u := ⟨43499, 2, [2, 7, 13, 239]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr13,pr239]; simp)
    (by decide +kernel)

private theorem pr43943 : Nat.Prime 43943 :=
  Entry.sound (known := [2, 127, 173]) (u := ⟨43943, 5, [2, 127, 173]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr127,pr173]; simp)
    (by decide +kernel)

private theorem pr45533 : Nat.Prime 45533 :=
  Entry.sound (known := [2, 2, 11383]) (u := ⟨45533, 2, [2, 2, 11383]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr11383]; simp)
    (by decide +kernel)

private theorem pr47297 : Nat.Prime 47297 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 739]) (u := ⟨47297, 3, [2, 2, 2, 2, 2, 2, 739]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr739]; simp)
    (by decide +kernel)

private theorem pr48611 : Nat.Prime 48611 :=
  Entry.sound (known := [2, 5, 4861]) (u := ⟨48611, 2, [2, 5, 4861]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr4861]; simp)
    (by decide +kernel)

private theorem pr49109 : Nat.Prime 49109 :=
  Entry.sound (known := [2, 2, 12277]) (u := ⟨49109, 2, [2, 2, 12277]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr12277]; simp)
    (by decide +kernel)

private theorem pr52903 : Nat.Prime 52903 :=
  Entry.sound (known := [2, 3, 3, 2939]) (u := ⟨52903, 3, [2, 3, 3, 2939]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr2939]; simp)
    (by decide +kernel)

private theorem pr55619 : Nat.Prime 55619 :=
  Entry.sound (known := [2, 27809]) (u := ⟨55619, 2, [2, 27809]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr27809]; simp)
    (by decide +kernel)

private theorem pr55663 : Nat.Prime 55663 :=
  Entry.sound (known := [2, 3, 9277]) (u := ⟨55663, 3, [2, 3, 9277]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr9277]; simp)
    (by decide +kernel)

private theorem pr56149 : Nat.Prime 56149 :=
  Entry.sound (known := [2, 2, 3, 4679]) (u := ⟨56149, 6, [2, 2, 3, 4679]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr4679]; simp)
    (by decide +kernel)

private theorem pr56911 : Nat.Prime 56911 :=
  Entry.sound (known := [2, 3, 5, 7, 271]) (u := ⟨56911, 3, [2, 3, 5, 7, 271]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr7,pr271]; simp)
    (by decide +kernel)

private theorem pr58661 : Nat.Prime 58661 :=
  Entry.sound (known := [2, 2, 5, 7, 419]) (u := ⟨58661, 2, [2, 2, 5, 7, 419]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr7,pr419]; simp)
    (by decide +kernel)

private theorem pr59617 : Nat.Prime 59617 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 3, 3, 3, 3, 23]) (u := ⟨59617, 7, [2, 2, 2, 2, 2, 3, 3, 3, 3, 23]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr23]; simp)
    (by decide +kernel)

private theorem pr62303 : Nat.Prime 62303 :=
  Entry.sound (known := [2, 31151]) (u := ⟨62303, 5, [2, 31151]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr31151]; simp)
    (by decide +kernel)

private theorem pr62939 : Nat.Prime 62939 :=
  Entry.sound (known := [2, 31469]) (u := ⟨62939, 2, [2, 31469]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr31469]; simp)
    (by decide +kernel)

private theorem pr63599 : Nat.Prime 63599 :=
  Entry.sound (known := [2, 31799]) (u := ⟨63599, 7, [2, 31799]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr31799]; simp)
    (by decide +kernel)

private theorem pr64853 : Nat.Prime 64853 :=
  Entry.sound (known := [2, 2, 31, 523]) (u := ⟨64853, 2, [2, 2, 31, 523]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr31,pr523]; simp)
    (by decide +kernel)

private theorem pr65447 : Nat.Prime 65447 :=
  Entry.sound (known := [2, 43, 761]) (u := ⟨65447, 5, [2, 43, 761]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr43,pr761]; simp)
    (by decide +kernel)

private theorem pr73751 : Nat.Prime 73751 :=
  Entry.sound (known := [2, 5, 5, 5, 5, 59]) (u := ⟨73751, 13, [2, 5, 5, 5, 5, 59]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr59]; simp)
    (by decide +kernel)

private theorem pr74311 : Nat.Prime 74311 :=
  Entry.sound (known := [2, 3, 5, 2477]) (u := ⟨74311, 12, [2, 3, 5, 2477]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr2477]; simp)
    (by decide +kernel)

private theorem pr79889 : Nat.Prime 79889 :=
  Entry.sound (known := [2, 2, 2, 2, 4993]) (u := ⟨79889, 3, [2, 2, 2, 2, 4993]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr4993]; simp)
    (by decide +kernel)

private theorem pr80317 : Nat.Prime 80317 :=
  Entry.sound (known := [2, 2, 3, 3, 23, 97]) (u := ⟨80317, 2, [2, 2, 3, 3, 23, 97]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr23,pr97]; simp)
    (by decide +kernel)

private theorem pr80687 : Nat.Prime 80687 :=
  Entry.sound (known := [2, 40343]) (u := ⟨80687, 5, [2, 40343]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr40343]; simp)
    (by decide +kernel)

private theorem pr81761 : Nat.Prime 81761 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 5, 7, 73]) (u := ⟨81761, 12, [2, 2, 2, 2, 2, 5, 7, 73]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr7,pr73]; simp)
    (by decide +kernel)

private theorem pr82241 : Nat.Prime 82241 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 5, 257]) (u := ⟨82241, 3, [2, 2, 2, 2, 2, 2, 5, 257]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr257]; simp)
    (by decide +kernel)

private theorem pr86269 : Nat.Prime 86269 :=
  Entry.sound (known := [2, 2, 3, 7, 13, 79]) (u := ⟨86269, 6, [2, 2, 3, 7, 13, 79]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr13,pr79]; simp)
    (by decide +kernel)

private theorem pr90971 : Nat.Prime 90971 :=
  Entry.sound (known := [2, 5, 11, 827]) (u := ⟨90971, 2, [2, 5, 11, 827]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr11,pr827]; simp)
    (by decide +kernel)

private theorem pr98561 : Nat.Prime 98561 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 11]) (u := ⟨98561, 3, [2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 11]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr7,pr11]; simp)
    (by decide +kernel)

private theorem pr101513 : Nat.Prime 101513 :=
  Entry.sound (known := [2, 2, 2, 12689]) (u := ⟨101513, 3, [2, 2, 2, 12689]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr12689]; simp)
    (by decide +kernel)

private theorem pr104561 : Nat.Prime 104561 :=
  Entry.sound (known := [2, 2, 2, 2, 5, 1307]) (u := ⟨104561, 6, [2, 2, 2, 2, 5, 1307]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr1307]; simp)
    (by decide +kernel)

private theorem pr106163 : Nat.Prime 106163 :=
  Entry.sound (known := [2, 7, 7583]) (u := ⟨106163, 2, [2, 7, 7583]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr7583]; simp)
    (by decide +kernel)

private theorem pr114193 : Nat.Prime 114193 :=
  Entry.sound (known := [2, 2, 2, 2, 3, 3, 13, 61]) (u := ⟨114193, 11, [2, 2, 2, 2, 3, 3, 13, 61]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr13,pr61]; simp)
    (by decide +kernel)

private theorem pr118897 : Nat.Prime 118897 :=
  Entry.sound (known := [2, 2, 2, 2, 3, 2477]) (u := ⟨118897, 15, [2, 2, 2, 2, 3, 2477]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr2477]; simp)
    (by decide +kernel)

private theorem pr124561 : Nat.Prime 124561 :=
  Entry.sound (known := [2, 2, 2, 2, 3, 3, 5, 173]) (u := ⟨124561, 13, [2, 2, 2, 2, 3, 3, 5, 173]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr173]; simp)
    (by decide +kernel)

private theorem pr126317 : Nat.Prime 126317 :=
  Entry.sound (known := [2, 2, 23, 1373]) (u := ⟨126317, 2, [2, 2, 23, 1373]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr23,pr1373]; simp)
    (by decide +kernel)

private theorem pr136481 : Nat.Prime 136481 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 5, 853]) (u := ⟨136481, 6, [2, 2, 2, 2, 2, 5, 853]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr853]; simp)
    (by decide +kernel)

private theorem pr142547 : Nat.Prime 142547 :=
  Entry.sound (known := [2, 263, 271]) (u := ⟨142547, 2, [2, 263, 271]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr263,pr271]; simp)
    (by decide +kernel)

private theorem pr144439 : Nat.Prime 144439 :=
  Entry.sound (known := [2, 3, 7, 19, 181]) (u := ⟨144439, 6, [2, 3, 7, 19, 181]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr19,pr181]; simp)
    (by decide +kernel)

private theorem pr144593 : Nat.Prime 144593 :=
  Entry.sound (known := [2, 2, 2, 2, 7, 1291]) (u := ⟨144593, 3, [2, 2, 2, 2, 7, 1291]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr1291]; simp)
    (by decide +kernel)

private theorem pr147503 : Nat.Prime 147503 :=
  Entry.sound (known := [2, 73751]) (u := ⟨147503, 5, [2, 73751]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr73751]; simp)
    (by decide +kernel)

private theorem pr153407 : Nat.Prime 153407 :=
  Entry.sound (known := [2, 11, 19, 367]) (u := ⟨153407, 5, [2, 11, 19, 367]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr11,pr19,pr367]; simp)
    (by decide +kernel)

private theorem pr158657 : Nat.Prime 158657 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 37, 67]) (u := ⟨158657, 3, [2, 2, 2, 2, 2, 2, 37, 67]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr37,pr67]; simp)
    (by decide +kernel)

private theorem pr159853 : Nat.Prime 159853 :=
  Entry.sound (known := [2, 2, 3, 7, 11, 173]) (u := ⟨159853, 22, [2, 2, 3, 7, 11, 173]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr11,pr173]; simp)
    (by decide +kernel)

private theorem pr166247 : Nat.Prime 166247 :=
  Entry.sound (known := [2, 101, 823]) (u := ⟨166247, 5, [2, 101, 823]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr101,pr823]; simp)
    (by decide +kernel)

private theorem pr173297 : Nat.Prime 173297 :=
  Entry.sound (known := [2, 2, 2, 2, 10831]) (u := ⟨173297, 3, [2, 2, 2, 2, 10831]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr10831]; simp)
    (by decide +kernel)

private theorem pr198571 : Nat.Prime 198571 :=
  Entry.sound (known := [2, 3, 5, 6619]) (u := ⟨198571, 2, [2, 3, 5, 6619]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr6619]; simp)
    (by decide +kernel)

private theorem pr200983 : Nat.Prime 200983 :=
  Entry.sound (known := [2, 3, 19, 41, 43]) (u := ⟨200983, 3, [2, 3, 19, 41, 43]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr19,pr41,pr43]; simp)
    (by decide +kernel)

private theorem pr206923 : Nat.Prime 206923 :=
  Entry.sound (known := [2, 3, 34487]) (u := ⟨206923, 3, [2, 3, 34487]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr34487]; simp)
    (by decide +kernel)

private theorem pr213139 : Nat.Prime 213139 :=
  Entry.sound (known := [2, 3, 3, 3, 3947]) (u := ⟨213139, 3, [2, 3, 3, 3, 3947]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr3947]; simp)
    (by decide +kernel)

private theorem pr226027 : Nat.Prime 226027 :=
  Entry.sound (known := [2, 3, 3, 29, 433]) (u := ⟨226027, 2, [2, 3, 3, 29, 433]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr29,pr433]; simp)
    (by decide +kernel)

private theorem pr232669 : Nat.Prime 232669 :=
  Entry.sound (known := [2, 2, 3, 3, 23, 281]) (u := ⟨232669, 6, [2, 2, 3, 3, 23, 281]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr23,pr281]; simp)
    (by decide +kernel)

private theorem pr244859 : Nat.Prime 244859 :=
  Entry.sound (known := [2, 23, 5323]) (u := ⟨244859, 2, [2, 23, 5323]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr23,pr5323]; simp)
    (by decide +kernel)

private theorem pr254959 : Nat.Prime 254959 :=
  Entry.sound (known := [2, 3, 11, 3863]) (u := ⟨254959, 3, [2, 3, 11, 3863]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr11,pr3863]; simp)
    (by decide +kernel)

private theorem pr255733 : Nat.Prime 255733 :=
  Entry.sound (known := [2, 2, 3, 101, 211]) (u := ⟨255733, 5, [2, 2, 3, 101, 211]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr101,pr211]; simp)
    (by decide +kernel)

private theorem pr258551 : Nat.Prime 258551 :=
  Entry.sound (known := [2, 5, 5, 5171]) (u := ⟨258551, 13, [2, 5, 5, 5171]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr5171]; simp)
    (by decide +kernel)

private theorem pr264961 : Nat.Prime 264961 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 23]) (u := ⟨264961, 39, [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 23]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr23]; simp)
    (by decide +kernel)

private theorem pr284633 : Nat.Prime 284633 :=
  Entry.sound (known := [2, 2, 2, 47, 757]) (u := ⟨284633, 3, [2, 2, 2, 47, 757]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr47,pr757]; simp)
    (by decide +kernel)

private theorem pr293651 : Nat.Prime 293651 :=
  Entry.sound (known := [2, 5, 5, 7, 839]) (u := ⟨293651, 6, [2, 5, 5, 7, 839]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr7,pr839]; simp)
    (by decide +kernel)

private theorem pr302513 : Nat.Prime 302513 :=
  Entry.sound (known := [2, 2, 2, 2, 7, 37, 73]) (u := ⟨302513, 3, [2, 2, 2, 2, 7, 37, 73]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr37,pr73]; simp)
    (by decide +kernel)

private theorem pr316583 : Nat.Prime 316583 :=
  Entry.sound (known := [2, 7, 22613]) (u := ⟨316583, 5, [2, 7, 22613]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr22613]; simp)
    (by decide +kernel)

private theorem pr409777 : Nat.Prime 409777 :=
  Entry.sound (known := [2, 2, 2, 2, 3, 8537]) (u := ⟨409777, 5, [2, 2, 2, 2, 3, 8537]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr8537]; simp)
    (by decide +kernel)

private theorem pr415717 : Nat.Prime 415717 :=
  Entry.sound (known := [2, 2, 3, 7, 7, 7, 101]) (u := ⟨415717, 14, [2, 2, 3, 7, 7, 7, 101]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr101]; simp)
    (by decide +kernel)

private theorem pr444547 : Nat.Prime 444547 :=
  Entry.sound (known := [2, 3, 3, 24697]) (u := ⟨444547, 3, [2, 3, 3, 24697]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr24697]; simp)
    (by decide +kernel)

private theorem pr450839 : Nat.Prime 450839 :=
  Entry.sound (known := [2, 173, 1303]) (u := ⟨450839, 7, [2, 173, 1303]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr173,pr1303]; simp)
    (by decide +kernel)

private theorem pr455401 : Nat.Prime 455401 :=
  Entry.sound (known := [2, 2, 2, 3, 3, 5, 5, 11, 23]) (u := ⟨455401, 13, [2, 2, 2, 3, 3, 5, 5, 11, 23]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr11,pr23]; simp)
    (by decide +kernel)

private theorem pr531359 : Nat.Prime 531359 :=
  Entry.sound (known := [2, 379, 701]) (u := ⟨531359, 11, [2, 379, 701]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr379,pr701]; simp)
    (by decide +kernel)

private theorem pr542713 : Nat.Prime 542713 :=
  Entry.sound (known := [2, 2, 2, 3, 22613]) (u := ⟨542713, 5, [2, 2, 2, 3, 22613]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr22613]; simp)
    (by decide +kernel)

private theorem pr560683 : Nat.Prime 560683 :=
  Entry.sound (known := [2, 3, 3, 3, 3, 3461]) (u := ⟨560683, 2, [2, 3, 3, 3, 3, 3461]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr3461]; simp)
    (by decide +kernel)

private theorem pr569267 : Nat.Prime 569267 :=
  Entry.sound (known := [2, 284633]) (u := ⟨569267, 2, [2, 284633]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr284633]; simp)
    (by decide +kernel)

private theorem pr573523 : Nat.Prime 573523 :=
  Entry.sound (known := [2, 3, 61, 1567]) (u := ⟨573523, 2, [2, 3, 61, 1567]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr61,pr1567]; simp)
    (by decide +kernel)

private theorem pr587303 : Nat.Prime 587303 :=
  Entry.sound (known := [2, 293651]) (u := ⟨587303, 5, [2, 293651]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr293651]; simp)
    (by decide +kernel)

private theorem pr725293 : Nat.Prime 725293 :=
  Entry.sound (known := [2, 2, 3, 3, 20147]) (u := ⟨725293, 2, [2, 2, 3, 3, 20147]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr20147]; simp)
    (by decide +kernel)

private theorem pr811511 : Nat.Prime 811511 :=
  Entry.sound (known := [2, 5, 7, 11593]) (u := ⟨811511, 7, [2, 5, 7, 11593]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr7,pr11593]; simp)
    (by decide +kernel)

private theorem pr849587 : Nat.Prime 849587 :=
  Entry.sound (known := [2, 31, 71, 193]) (u := ⟨849587, 2, [2, 31, 71, 193]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr31,pr71,pr193]; simp)
    (by decide +kernel)

private theorem pr859373 : Nat.Prime 859373 :=
  Entry.sound (known := [2, 2, 23, 9341]) (u := ⟨859373, 2, [2, 2, 23, 9341]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr23,pr9341]; simp)
    (by decide +kernel)

private theorem pr901679 : Nat.Prime 901679 :=
  Entry.sound (known := [2, 450839]) (u := ⟨901679, 7, [2, 450839]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr450839]; simp)
    (by decide +kernel)

private theorem pr920443 : Nat.Prime 920443 :=
  Entry.sound (known := [2, 3, 153407]) (u := ⟨920443, 2, [2, 3, 153407]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr153407]; simp)
    (by decide +kernel)

private theorem pr1014389 : Nat.Prime 1014389 :=
  Entry.sound (known := [2, 2, 367, 691]) (u := ⟨1014389, 2, [2, 2, 367, 691]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr367,pr691]; simp)
    (by decide +kernel)

private theorem pr1035599 : Nat.Prime 1035599 :=
  Entry.sound (known := [2, 23, 47, 479]) (u := ⟨1035599, 11, [2, 23, 47, 479]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr23,pr47,pr479]; simp)
    (by decide +kernel)

private theorem pr1056241 : Nat.Prime 1056241 :=
  Entry.sound (known := [2, 2, 2, 2, 3, 3, 3, 3, 5, 163]) (u := ⟨1056241, 17, [2, 2, 2, 2, 3, 3, 3, 3, 5, 163]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr163]; simp)
    (by decide +kernel)

private theorem pr1106527 : Nat.Prime 1106527 :=
  Entry.sound (known := [2, 3, 223, 827]) (u := ⟨1106527, 5, [2, 3, 223, 827]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr223,pr827]; simp)
    (by decide +kernel)

private theorem pr1108313 : Nat.Prime 1108313 :=
  Entry.sound (known := [2, 2, 2, 31, 41, 109]) (u := ⟨1108313, 3, [2, 2, 2, 31, 41, 109]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr31,pr41,pr109]; simp)
    (by decide +kernel)

private theorem pr1188973 : Nat.Prime 1188973 :=
  Entry.sound (known := [2, 2, 3, 3, 3, 101, 109]) (u := ⟨1188973, 2, [2, 2, 3, 3, 3, 101, 109]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr101,pr109]; simp)
    (by decide +kernel)

private theorem pr1205899 : Nat.Prime 1205899 :=
  Entry.sound (known := [2, 3, 200983]) (u := ⟨1205899, 2, [2, 3, 200983]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr200983]; simp)
    (by decide +kernel)

private theorem pr1218157 : Nat.Prime 1218157 :=
  Entry.sound (known := [2, 2, 3, 101513]) (u := ⟨1218157, 2, [2, 2, 3, 101513]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr101513]; simp)
    (by decide +kernel)

private theorem pr1246061 : Nat.Prime 1246061 :=
  Entry.sound (known := [2, 2, 5, 62303]) (u := ⟨1246061, 2, [2, 2, 5, 62303]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr62303]; simp)
    (by decide +kernel)

private theorem pr1275019 : Nat.Prime 1275019 :=
  Entry.sound (known := [2, 3, 41, 71, 73]) (u := ⟨1275019, 3, [2, 3, 41, 71, 73]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr41,pr71,pr73]; simp)
    (by decide +kernel)

private theorem pr1278217 : Nat.Prime 1278217 :=
  Entry.sound (known := [2, 2, 2, 3, 3, 41, 433]) (u := ⟨1278217, 11, [2, 2, 2, 3, 3, 41, 433]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr41,pr433]; simp)
    (by decide +kernel)

private theorem pr1307591 : Nat.Prime 1307591 :=
  Entry.sound (known := [2, 5, 229, 571]) (u := ⟨1307591, 19, [2, 5, 229, 571]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr229,pr571]; simp)
    (by decide +kernel)

private theorem pr1400141 : Nat.Prime 1400141 :=
  Entry.sound (known := [2, 2, 5, 7, 73, 137]) (u := ⟨1400141, 2, [2, 2, 5, 7, 73, 137]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr7,pr73,pr137]; simp)
    (by decide +kernel)

private theorem pr1425469 : Nat.Prime 1425469 :=
  Entry.sound (known := [2, 2, 3, 11, 10799]) (u := ⟨1425469, 6, [2, 2, 3, 11, 10799]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr11,pr10799]; simp)
    (by decide +kernel)

private theorem pr1571621 : Nat.Prime 1571621 :=
  Entry.sound (known := [2, 2, 5, 179, 439]) (u := ⟨1571621, 2, [2, 2, 5, 179, 439]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr179,pr439]; simp)
    (by decide +kernel)

private theorem pr1623023 : Nat.Prime 1623023 :=
  Entry.sound (known := [2, 811511]) (u := ⟨1623023, 5, [2, 811511]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr811511]; simp)
    (by decide +kernel)

private theorem pr1718747 : Nat.Prime 1718747 :=
  Entry.sound (known := [2, 859373]) (u := ⟨1718747, 2, [2, 859373]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr859373]; simp)
    (by decide +kernel)

private theorem pr1768439 : Nat.Prime 1768439 :=
  Entry.sound (known := [2, 7, 126317]) (u := ⟨1768439, 7, [2, 7, 126317]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr126317]; simp)
    (by decide +kernel)

private theorem pr1882099 : Nat.Prime 1882099 :=
  Entry.sound (known := [2, 3, 3, 104561]) (u := ⟨1882099, 2, [2, 3, 3, 104561]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr104561]; simp)
    (by decide +kernel)

private theorem pr1918237 : Nat.Prime 1918237 :=
  Entry.sound (known := [2, 2, 3, 159853]) (u := ⟨1918237, 2, [2, 2, 3, 159853]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr159853]; simp)
    (by decide +kernel)

private theorem pr2035001 : Nat.Prime 2035001 :=
  Entry.sound (known := [2, 2, 2, 5, 5, 5, 5, 11, 37]) (u := ⟨2035001, 6, [2, 2, 2, 5, 5, 5, 5, 11, 37]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr11,pr37]; simp)
    (by decide +kernel)

private theorem pr2044363 : Nat.Prime 2044363 :=
  Entry.sound (known := [2, 3, 19, 79, 227]) (u := ⟨2044363, 3, [2, 3, 19, 79, 227]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr19,pr79,pr227]; simp)
    (by decide +kernel)

private theorem pr2239561 : Nat.Prime 2239561 :=
  Entry.sound (known := [2, 2, 2, 3, 3, 5, 6221]) (u := ⟨2239561, 19, [2, 2, 2, 3, 3, 5, 6221]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr6221]; simp)
    (by decide +kernel)

private theorem pr2242733 : Nat.Prime 2242733 :=
  Entry.sound (known := [2, 2, 560683]) (u := ⟨2242733, 2, [2, 2, 560683]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr560683]; simp)
    (by decide +kernel)

private theorem pr2302219 : Nat.Prime 2302219 :=
  Entry.sound (known := [2, 3, 3, 79, 1619]) (u := ⟨2302219, 2, [2, 3, 3, 79, 1619]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr79,pr1619]; simp)
    (by decide +kernel)

private theorem pr2615183 : Nat.Prime 2615183 :=
  Entry.sound (known := [2, 1307591]) (u := ⟨2615183, 5, [2, 1307591]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr1307591]; simp)
    (by decide +kernel)

private theorem pr2783153 : Nat.Prime 2783153 :=
  Entry.sound (known := [2, 2, 2, 2, 47, 3701]) (u := ⟨2783153, 3, [2, 2, 2, 2, 47, 3701]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr47,pr3701]; simp)
    (by decide +kernel)

private theorem pr3030283 : Nat.Prime 3030283 :=
  Entry.sound (known := [2, 3, 3, 79, 2131]) (u := ⟨3030283, 2, [2, 3, 3, 79, 2131]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr79,pr2131]; simp)
    (by decide +kernel)

private theorem pr3071231 : Nat.Prime 3071231 :=
  Entry.sound (known := [2, 5, 197, 1559]) (u := ⟨3071231, 7, [2, 5, 197, 1559]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr197,pr1559]; simp)
    (by decide +kernel)

private theorem pr3143243 : Nat.Prime 3143243 :=
  Entry.sound (known := [2, 1571621]) (u := ⟨3143243, 2, [2, 1571621]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr1571621]; simp)
    (by decide +kernel)

private theorem pr3215587 : Nat.Prime 3215587 :=
  Entry.sound (known := [2, 3, 11, 83, 587]) (u := ⟨3215587, 3, [2, 3, 11, 83, 587]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr11,pr83,pr587]; simp)
    (by decide +kernel)

private theorem pr3385793 : Nat.Prime 3385793 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 52903]) (u := ⟨3385793, 3, [2, 2, 2, 2, 2, 2, 52903]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr52903]; simp)
    (by decide +kernel)

private theorem pr3487661 : Nat.Prime 3487661 :=
  Entry.sound (known := [2, 2, 5, 11, 83, 191]) (u := ⟨3487661, 10, [2, 2, 5, 11, 83, 191]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr11,pr83,pr191]; simp)
    (by decide +kernel)

private theorem pr3782813 : Nat.Prime 3782813 :=
  Entry.sound (known := [2, 2, 11, 149, 577]) (u := ⟨3782813, 2, [2, 2, 11, 149, 577]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr11,pr149,pr577]; simp)
    (by decide +kernel)

private theorem pr4075289 : Nat.Prime 4075289 :=
  Entry.sound (known := [2, 2, 2, 7, 61, 1193]) (u := ⟨4075289, 3, [2, 2, 2, 7, 61, 1193]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr61,pr1193]; simp)
    (by decide +kernel)

private theorem pr4188043 : Nat.Prime 4188043 :=
  Entry.sound (known := [2, 3, 3, 232669]) (u := ⟨4188043, 2, [2, 3, 3, 232669]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr232669]; simp)
    (by decide +kernel)

private theorem pr4531609 : Nat.Prime 4531609 :=
  Entry.sound (known := [2, 2, 2, 3, 3, 62939]) (u := ⟨4531609, 7, [2, 2, 2, 3, 3, 62939]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr62939]; simp)
    (by decide +kernel)

private theorem pr5552773 : Nat.Prime 5552773 :=
  Entry.sound (known := [2, 2, 3, 139, 3329]) (u := ⟨5552773, 2, [2, 2, 3, 139, 3329]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr139,pr3329]; simp)
    (by decide +kernel)

private theorem pr5600561 : Nat.Prime 5600561 :=
  Entry.sound (known := [2, 2, 2, 2, 5, 7, 73, 137]) (u := ⟨5600561, 3, [2, 2, 2, 2, 5, 7, 73, 137]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr7,pr73,pr137]; simp)
    (by decide +kernel)

private theorem pr5909737 : Nat.Prime 5909737 :=
  Entry.sound (known := [2, 2, 2, 3, 7, 29, 1213]) (u := ⟨5909737, 10, [2, 2, 2, 3, 7, 29, 1213]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr29,pr1213]; simp)
    (by decide +kernel)

private theorem pr6142463 : Nat.Prime 6142463 :=
  Entry.sound (known := [2, 3071231]) (u := ⟨6142463, 5, [2, 3071231]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3071231]; simp)
    (by decide +kernel)

private theorem pr6286487 : Nat.Prime 6286487 :=
  Entry.sound (known := [2, 3143243]) (u := ⟨6286487, 5, [2, 3143243]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3143243]; simp)
    (by decide +kernel)

private theorem pr6718319 : Nat.Prime 6718319 :=
  Entry.sound (known := [2, 79, 101, 421]) (u := ⟨6718319, 11, [2, 79, 101, 421]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr79,pr101,pr421]; simp)
    (by decide +kernel)

private theorem pr7133821 : Nat.Prime 7133821 :=
  Entry.sound (known := [2, 2, 3, 5, 118897]) (u := ⟨7133821, 6, [2, 2, 3, 5, 118897]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr118897]; simp)
    (by decide +kernel)

private theorem pr7133827 : Nat.Prime 7133827 :=
  Entry.sound (known := [2, 3, 7, 29, 5857]) (u := ⟨7133827, 2, [2, 3, 7, 29, 5857]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr29,pr5857]; simp)
    (by decide +kernel)

private theorem pr7133831 : Nat.Prime 7133831 :=
  Entry.sound (known := [2, 5, 11, 64853]) (u := ⟨7133831, 11, [2, 5, 11, 64853]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr11,pr64853]; simp)
    (by decide +kernel)

private theorem pr7133837 : Nat.Prime 7133837 :=
  Entry.sound (known := [2, 2, 41, 43499]) (u := ⟨7133837, 2, [2, 2, 41, 43499]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr41,pr43499]; simp)
    (by decide +kernel)

private theorem pr7133839 : Nat.Prime 7133839 :=
  Entry.sound (known := [2, 3, 1188973]) (u := ⟨7133839, 3, [2, 3, 1188973]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr1188973]; simp)
    (by decide +kernel)

private theorem pr7133843 : Nat.Prime 7133843 :=
  Entry.sound (known := [2, 1163, 3067]) (u := ⟨7133843, 2, [2, 1163, 3067]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr1163,pr3067]; simp)
    (by decide +kernel)

private theorem pr7133849 : Nat.Prime 7133849 :=
  Entry.sound (known := [2, 2, 2, 47, 18973]) (u := ⟨7133849, 3, [2, 2, 2, 47, 18973]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr47,pr18973]; simp)
    (by decide +kernel)

private theorem pr7133851 : Nat.Prime 7133851 :=
  Entry.sound (known := [2, 3, 3, 5, 5, 83, 191]) (u := ⟨7133851, 3, [2, 3, 3, 5, 5, 83, 191]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr83,pr191]; simp)
    (by decide +kernel)

private theorem pr7133857 : Nat.Prime 7133857 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 3, 74311]) (u := ⟨7133857, 5, [2, 2, 2, 2, 2, 3, 74311]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr74311]; simp)
    (by decide +kernel)

private theorem pr7852153 : Nat.Prime 7852153 :=
  Entry.sound (known := [2, 2, 2, 3, 7, 7, 11, 607]) (u := ⟨7852153, 5, [2, 2, 2, 3, 7, 7, 11, 607]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr11,pr607]; simp)
    (by decide +kernel)

private theorem pr8222243 : Nat.Prime 8222243 :=
  Entry.sound (known := [2, 7, 587303]) (u := ⟨8222243, 2, [2, 7, 587303]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr587303]; simp)
    (by decide +kernel)

private theorem pr8430757 : Nat.Prime 8430757 :=
  Entry.sound (known := [2, 2, 3, 19, 103, 359]) (u := ⟨8430757, 5, [2, 2, 3, 19, 103, 359]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr19,pr103,pr359]; simp)
    (by decide +kernel)

private theorem pr9176369 : Nat.Prime 9176369 :=
  Entry.sound (known := [2, 2, 2, 2, 573523]) (u := ⟨9176369, 3, [2, 2, 2, 2, 573523]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr573523]; simp)
    (by decide +kernel)

private theorem pr9555263 : Nat.Prime 9555263 :=
  Entry.sound (known := [2, 73, 65447]) (u := ⟨9555263, 5, [2, 73, 65447]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr73,pr65447]; simp)
    (by decide +kernel)

private theorem pr9801269 : Nat.Prime 9801269 :=
  Entry.sound (known := [2, 2, 97, 25261]) (u := ⟨9801269, 2, [2, 2, 97, 25261]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr97,pr25261]; simp)
    (by decide +kernel)

private theorem pr10705763 : Nat.Prime 10705763 :=
  Entry.sound (known := [2, 109, 49109]) (u := ⟨10705763, 2, [2, 109, 49109]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr109,pr49109]; simp)
    (by decide +kernel)

private theorem pr10903033 : Nat.Prime 10903033 :=
  Entry.sound (known := [2, 2, 2, 3, 3, 3, 7, 7211]) (u := ⟨10903033, 5, [2, 2, 2, 3, 3, 3, 7, 7211]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr7211]; simp)
    (by decide +kernel)

private theorem pr11201093 : Nat.Prime 11201093 :=
  Entry.sound (known := [2, 2, 7, 23, 17393]) (u := ⟨11201093, 2, [2, 2, 7, 23, 17393]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr23,pr17393]; simp)
    (by decide +kernel)

private theorem pr11201101 : Nat.Prime 11201101 :=
  Entry.sound (known := [2, 2, 3, 5, 5, 37337]) (u := ⟨11201101, 2, [2, 2, 3, 5, 5, 37337]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr37337]; simp)
    (by decide +kernel)

private theorem pr11201107 : Nat.Prime 11201107 :=
  Entry.sound (known := [2, 3, 7, 7, 31, 1229]) (u := ⟨11201107, 7, [2, 3, 7, 7, 31, 1229]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr31,pr1229]; simp)
    (by decide +kernel)

private theorem pr11201111 : Nat.Prime 11201111 :=
  Entry.sound (known := [2, 5, 691, 1621]) (u := ⟨11201111, 22, [2, 5, 691, 1621]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr691,pr1621]; simp)
    (by decide +kernel)

private theorem pr11201117 : Nat.Prime 11201117 :=
  Entry.sound (known := [2, 2, 947, 2957]) (u := ⟨11201117, 2, [2, 2, 947, 2957]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr947,pr2957]; simp)
    (by decide +kernel)

private theorem pr11201119 : Nat.Prime 11201119 :=
  Entry.sound (known := [2, 3, 41, 45533]) (u := ⟨11201119, 3, [2, 3, 41, 45533]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr41,pr45533]; simp)
    (by decide +kernel)

private theorem pr11201123 : Nat.Prime 11201123 :=
  Entry.sound (known := [2, 5600561]) (u := ⟨11201123, 2, [2, 5600561]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5600561]; simp)
    (by decide +kernel)

private theorem pr11201129 : Nat.Prime 11201129 :=
  Entry.sound (known := [2, 2, 2, 1400141]) (u := ⟨11201129, 3, [2, 2, 2, 1400141]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr1400141]; simp)
    (by decide +kernel)

private theorem pr11201131 : Nat.Prime 11201131 :=
  Entry.sound (known := [2, 3, 3, 5, 17, 7321]) (u := ⟨11201131, 2, [2, 3, 3, 5, 17, 7321]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr17,pr7321]; simp)
    (by decide +kernel)

private theorem pr11604689 : Nat.Prime 11604689 :=
  Entry.sound (known := [2, 2, 2, 2, 725293]) (u := ⟨11604689, 3, [2, 2, 2, 2, 725293]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr725293]; simp)
    (by decide +kernel)

private theorem pr12121133 : Nat.Prime 12121133 :=
  Entry.sound (known := [2, 2, 3030283]) (u := ⟨12121133, 2, [2, 2, 3030283]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3030283]; simp)
    (by decide +kernel)

private theorem pr13804451 : Nat.Prime 13804451 :=
  Entry.sound (known := [2, 5, 5, 11, 19, 1321]) (u := ⟨13804451, 2, [2, 5, 5, 11, 19, 1321]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr11,pr19,pr1321]; simp)
    (by decide +kernel)

private theorem pr15186043 : Nat.Prime 15186043 :=
  Entry.sound (known := [2, 3, 3, 3, 3, 3, 31247]) (u := ⟨15186043, 3, [2, 3, 3, 3, 3, 3, 31247]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr31247]; simp)
    (by decide +kernel)

private theorem pr15748489 : Nat.Prime 15748489 :=
  Entry.sound (known := [2, 2, 2, 3, 3, 7, 31247]) (u := ⟨15748489, 31, [2, 2, 2, 3, 3, 7, 31247]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr31247]; simp)
    (by decide +kernel)

private theorem pr16145411 : Nat.Prime 16145411 :=
  Entry.sound (known := [2, 5, 17, 73, 1301]) (u := ⟨16145411, 2, [2, 5, 17, 73, 1301]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr17,pr73,pr1301]; simp)
    (by decide +kernel)

private theorem pr16698883 : Nat.Prime 16698883 :=
  Entry.sound (known := [2, 3, 677, 4111]) (u := ⟨16698883, 2, [2, 3, 677, 4111]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr677,pr4111]; simp)
    (by decide +kernel)

private theorem pr16698887 : Nat.Prime 16698887 :=
  Entry.sound (known := [2, 199, 41957]) (u := ⟨16698887, 5, [2, 199, 41957]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr199,pr41957]; simp)
    (by decide +kernel)

private theorem pr16698889 : Nat.Prime 16698889 :=
  Entry.sound (known := [2, 2, 2, 3, 3, 59, 3931]) (u := ⟨16698889, 17, [2, 2, 2, 3, 3, 59, 3931]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr59,pr3931]; simp)
    (by decide +kernel)

private theorem pr16698893 : Nat.Prime 16698893 :=
  Entry.sound (known := [2, 2, 7, 89, 6701]) (u := ⟨16698893, 3, [2, 2, 7, 89, 6701]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr89,pr6701]; simp)
    (by decide +kernel)

private theorem pr16698901 : Nat.Prime 16698901 :=
  Entry.sound (known := [2, 2, 3, 5, 5, 55663]) (u := ⟨16698901, 2, [2, 2, 3, 5, 5, 55663]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr55663]; simp)
    (by decide +kernel)

private theorem pr16698907 : Nat.Prime 16698907 :=
  Entry.sound (known := [2, 3, 3, 3, 7, 7, 6311]) (u := ⟨16698907, 2, [2, 3, 3, 3, 7, 7, 6311]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr6311]; simp)
    (by decide +kernel)

private theorem pr16698911 : Nat.Prime 16698911 :=
  Entry.sound (known := [2, 5, 19, 179, 491]) (u := ⟨16698911, 19, [2, 5, 19, 179, 491]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr19,pr179,pr491]; simp)
    (by decide +kernel)

private theorem pr16698917 : Nat.Prime 16698917 :=
  Entry.sound (known := [2, 2, 13, 71, 4523]) (u := ⟨16698917, 2, [2, 2, 13, 71, 4523]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr13,pr71,pr4523]; simp)
    (by decide +kernel)

private theorem pr16698919 : Nat.Prime 16698919 :=
  Entry.sound (known := [2, 3, 2783153]) (u := ⟨16698919, 19, [2, 3, 2783153]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr2783153]; simp)
    (by decide +kernel)

private theorem pr16698923 : Nat.Prime 16698923 :=
  Entry.sound (known := [2, 53, 263, 599]) (u := ⟨16698923, 2, [2, 53, 263, 599]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr53,pr263,pr599]; simp)
    (by decide +kernel)

private theorem pr18452243 : Nat.Prime 18452243 :=
  Entry.sound (known := [2, 17, 542713]) (u := ⟨18452243, 2, [2, 17, 542713]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr17,pr542713]; simp)
    (by decide +kernel)

private theorem pr19454467 : Nat.Prime 19454467 :=
  Entry.sound (known := [2, 3, 229, 14159]) (u := ⟨19454467, 13, [2, 3, 229, 14159]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr229,pr14159]; simp)
    (by decide +kernel)

private theorem pr21411527 : Nat.Prime 21411527 :=
  Entry.sound (known := [2, 10705763]) (u := ⟨21411527, 5, [2, 10705763]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr10705763]; simp)
    (by decide +kernel)

private theorem pr23022191 : Nat.Prime 23022191 :=
  Entry.sound (known := [2, 5, 2302219]) (u := ⟨23022191, 19, [2, 5, 2302219]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr2302219]; simp)
    (by decide +kernel)

private theorem pr25658419 : Nat.Prime 25658419 :=
  Entry.sound (known := [2, 3, 811, 5273]) (u := ⟨25658419, 2, [2, 3, 811, 5273]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr811,pr5273]; simp)
    (by decide +kernel)

private theorem pr25658429 : Nat.Prime 25658429 :=
  Entry.sound (known := [2, 2, 47, 136481]) (u := ⟨25658429, 2, [2, 2, 47, 136481]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr47,pr136481]; simp)
    (by decide +kernel)

private theorem pr25658431 : Nat.Prime 25658431 :=
  Entry.sound (known := [2, 3, 5, 7, 61, 2003]) (u := ⟨25658431, 6, [2, 3, 5, 7, 61, 2003]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr7,pr61,pr2003]; simp)
    (by decide +kernel)

private theorem pr25658441 : Nat.Prime 25658441 :=
  Entry.sound (known := [2, 2, 2, 5, 17, 97, 389]) (u := ⟨25658441, 3, [2, 2, 2, 5, 17, 97, 389]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr17,pr97,pr389]; simp)
    (by decide +kernel)

private theorem pr25658443 : Nat.Prime 25658443 :=
  Entry.sound (known := [2, 3, 3, 1425469]) (u := ⟨25658443, 2, [2, 3, 3, 1425469]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr1425469]; simp)
    (by decide +kernel)

private theorem pr25658447 : Nat.Prime 25658447 :=
  Entry.sound (known := [2, 11, 29, 131, 307]) (u := ⟨25658447, 5, [2, 11, 29, 131, 307]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr11,pr29,pr131,pr307]; simp)
    (by decide +kernel)

private theorem pr25658449 : Nat.Prime 25658449 :=
  Entry.sound (known := [2, 2, 2, 2, 3, 359, 1489]) (u := ⟨25658449, 7, [2, 2, 2, 2, 3, 359, 1489]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr359,pr1489]; simp)
    (by decide +kernel)

private theorem pr25658453 : Nat.Prime 25658453 :=
  Entry.sound (known := [2, 2, 31, 206923]) (u := ⟨25658453, 2, [2, 2, 31, 206923]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr31,pr206923]; simp)
    (by decide +kernel)

private theorem pr25658459 : Nat.Prime 25658459 :=
  Entry.sound (known := [2, 7, 7, 7, 113, 331]) (u := ⟨25658459, 2, [2, 7, 7, 7, 113, 331]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr113,pr331]; simp)
    (by decide +kernel)

private theorem pr25658461 : Nat.Prime 25658461 :=
  Entry.sound (known := [2, 2, 3, 3, 5, 142547]) (u := ⟨25658461, 6, [2, 2, 3, 3, 5, 142547]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr142547]; simp)
    (by decide +kernel)

private theorem pr25658467 : Nat.Prime 25658467 :=
  Entry.sound (known := [2, 3, 53, 80687]) (u := ⟨25658467, 2, [2, 3, 53, 80687]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr53,pr80687]; simp)
    (by decide +kernel)

private theorem pr27399959 : Nat.Prime 27399959 :=
  Entry.sound (known := [2, 139, 98561]) (u := ⟨27399959, 11, [2, 139, 98561]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr139,pr98561]; simp)
    (by decide +kernel)

private theorem pr30677209 : Nat.Prime 30677209 :=
  Entry.sound (known := [2, 2, 2, 3, 1278217]) (u := ⟨30677209, 7, [2, 2, 2, 3, 1278217]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr1278217]; simp)
    (by decide +kernel)

private theorem pr32117287 : Nat.Prime 32117287 :=
  Entry.sound (known := [2, 3, 109, 49109]) (u := ⟨32117287, 3, [2, 3, 109, 49109]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr109,pr49109]; simp)
    (by decide +kernel)

private theorem pr32709101 : Nat.Prime 32709101 :=
  Entry.sound (known := [2, 2, 5, 5, 29, 11279]) (u := ⟨32709101, 2, [2, 2, 5, 5, 29, 11279]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr29,pr11279]; simp)
    (by decide +kernel)

private theorem pr33316639 : Nat.Prime 33316639 :=
  Entry.sound (known := [2, 3, 5552773]) (u := ⟨33316639, 11, [2, 3, 5552773]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5552773]; simp)
    (by decide +kernel)

private theorem pr33748229 : Nat.Prime 33748229 :=
  Entry.sound (known := [2, 2, 29, 107, 2719]) (u := ⟨33748229, 2, [2, 2, 29, 107, 2719]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr29,pr107,pr2719]; simp)
    (by decide +kernel)

private theorem pr34452487 : Nat.Prime 34452487 :=
  Entry.sound (known := [2, 3, 3, 3, 137, 4657]) (u := ⟨34452487, 3, [2, 3, 3, 3, 137, 4657]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr137,pr4657]; simp)
    (by decide +kernel)

private theorem pr37955663 : Nat.Prime 37955663 :=
  Entry.sound (known := [2, 17, 151, 7393]) (u := ⟨37955663, 5, [2, 17, 151, 7393]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr17,pr151,pr7393]; simp)
    (by decide +kernel)

private theorem pr41413871 : Nat.Prime 41413871 :=
  Entry.sound (known := [2, 5, 17, 59, 4129]) (u := ⟨41413871, 11, [2, 5, 17, 59, 4129]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr17,pr59,pr4129]; simp)
    (by decide +kernel)

private theorem pr53592757 : Nat.Prime 53592757 :=
  Entry.sound (known := [2, 2, 3, 7, 137, 4657]) (u := ⟨53592757, 5, [2, 2, 3, 7, 137, 4657]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr137,pr4657]; simp)
    (by decide +kernel)

private theorem pr54799919 : Nat.Prime 54799919 :=
  Entry.sound (known := [2, 27399959]) (u := ⟨54799919, 11, [2, 27399959]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr27399959]; simp)
    (by decide +kernel)

private theorem pr59097371 : Nat.Prime 59097371 :=
  Entry.sound (known := [2, 5, 5909737]) (u := ⟨59097371, 2, [2, 5, 5909737]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr5909737]; simp)
    (by decide +kernel)

private theorem pr64234589 : Nat.Prime 64234589 :=
  Entry.sound (known := [2, 2, 11, 271, 5387]) (u := ⟨64234589, 2, [2, 2, 11, 271, 5387]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr11,pr271,pr5387]; simp)
    (by decide +kernel)

private theorem pr67496419 : Nat.Prime 67496419 :=
  Entry.sound (known := [2, 3, 3, 11, 47, 7253]) (u := ⟨67496419, 2, [2, 3, 3, 11, 47, 7253]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr11,pr47,pr7253]; simp)
    (by decide +kernel)

private theorem pr67496423 : Nat.Prime 67496423 :=
  Entry.sound (known := [2, 7, 7, 199, 3461]) (u := ⟨67496423, 5, [2, 7, 7, 199, 3461]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr199,pr3461]; simp)
    (by decide +kernel)

private theorem pr67496431 : Nat.Prime 67496431 :=
  Entry.sound (known := [2, 3, 5, 83, 27107]) (u := ⟨67496431, 7, [2, 3, 5, 83, 27107]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr83,pr27107]; simp)
    (by decide +kernel)

private theorem pr67496437 : Nat.Prime 67496437 :=
  Entry.sound (known := [2, 2, 3, 3, 3, 7, 19, 37, 127]) (u := ⟨67496437, 11, [2, 2, 3, 3, 3, 7, 19, 37, 127]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr19,pr37,pr127]; simp)
    (by decide +kernel)

private theorem pr67496441 : Nat.Prime 67496441 :=
  Entry.sound (known := [2, 2, 2, 5, 11, 131, 1171]) (u := ⟨67496441, 3, [2, 2, 2, 5, 11, 131, 1171]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr11,pr131,pr1171]; simp)
    (by decide +kernel)

private theorem pr67496447 : Nat.Prime 67496447 :=
  Entry.sound (known := [2, 593, 56911]) (u := ⟨67496447, 5, [2, 593, 56911]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr593,pr56911]; simp)
    (by decide +kernel)

private theorem pr67496449 : Nat.Prime 67496449 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 43943]) (u := ⟨67496449, 7, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 43943]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr43943]; simp)
    (by decide +kernel)

private theorem pr67496453 : Nat.Prime 67496453 :=
  Entry.sound (known := [2, 2, 409, 41257]) (u := ⟨67496453, 2, [2, 2, 409, 41257]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr409,pr41257]; simp)
    (by decide +kernel)

private theorem pr67496459 : Nat.Prime 67496459 :=
  Entry.sound (known := [2, 33748229]) (u := ⟨67496459, 2, [2, 33748229]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr33748229]; simp)
    (by decide +kernel)

private theorem pr71662069 : Nat.Prime 71662069 :=
  Entry.sound (known := [2, 2, 3, 3, 61, 32633]) (u := ⟨71662069, 6, [2, 2, 3, 3, 61, 32633]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr61,pr32633]; simp)
    (by decide +kernel)

private theorem pr81151111 : Nat.Prime 81151111 :=
  Entry.sound (known := [2, 3, 3, 5, 901679]) (u := ⟨81151111, 3, [2, 3, 3, 5, 901679]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr901679]; simp)
    (by decide +kernel)

private theorem pr81151117 : Nat.Prime 81151117 :=
  Entry.sound (known := [2, 2, 3, 2423, 2791]) (u := ⟨81151117, 2, [2, 2, 3, 2423, 2791]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr2423,pr2791]; simp)
    (by decide +kernel)

private theorem pr81151121 : Nat.Prime 81151121 :=
  Entry.sound (known := [2, 2, 2, 2, 5, 1014389]) (u := ⟨81151121, 3, [2, 2, 2, 2, 5, 1014389]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr1014389]; simp)
    (by decide +kernel)

private theorem pr81151123 : Nat.Prime 81151123 :=
  Entry.sound (known := [2, 3, 13, 1019, 1021]) (u := ⟨81151123, 5, [2, 3, 13, 1019, 1021]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr13,pr1019,pr1021]; simp)
    (by decide +kernel)

private theorem pr81151127 : Nat.Prime 81151127 :=
  Entry.sound (known := [2, 7, 1579, 3671]) (u := ⟨81151127, 5, [2, 7, 1579, 3671]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr1579,pr3671]; simp)
    (by decide +kernel)

private theorem pr81151129 : Nat.Prime 81151129 :=
  Entry.sound (known := [2, 2, 2, 3, 3, 19, 137, 433]) (u := ⟨81151129, 13, [2, 2, 2, 3, 3, 19, 137, 433]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr19,pr137,pr433]; simp)
    (by decide +kernel)

private theorem pr81151139 : Nat.Prime 81151139 :=
  Entry.sound (known := [2, 37, 227, 4831]) (u := ⟨81151139, 2, [2, 37, 227, 4831]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr37,pr227,pr4831]; simp)
    (by decide +kernel)

private theorem pr81151141 : Nat.Prime 81151141 :=
  Entry.sound (known := [2, 2, 3, 5, 7, 47, 4111]) (u := ⟨81151141, 2, [2, 2, 3, 5, 7, 47, 4111]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr7,pr47,pr4111]; simp)
    (by decide +kernel)

private theorem pr81151151 : Nat.Prime 81151151 :=
  Entry.sound (known := [2, 5, 5, 1623023]) (u := ⟨81151151, 7, [2, 5, 5, 1623023]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr1623023]; simp)
    (by decide +kernel)

private theorem pr82827743 : Nat.Prime 82827743 :=
  Entry.sound (known := [2, 41413871]) (u := ⟨82827743, 5, [2, 41413871]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr41413871]; simp)
    (by decide +kernel)

private theorem pr105313697 : Nat.Prime 105313697 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 31, 106163]) (u := ⟨105313697, 3, [2, 2, 2, 2, 2, 31, 106163]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr31,pr106163]; simp)
    (by decide +kernel)

private theorem pr109599839 : Nat.Prime 109599839 :=
  Entry.sound (known := [2, 54799919]) (u := ⟨109599839, 13, [2, 54799919]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr54799919]; simp)
    (by decide +kernel)

private theorem pr118194743 : Nat.Prime 118194743 :=
  Entry.sound (known := [2, 59097371]) (u := ⟨118194743, 5, [2, 59097371]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr59097371]; simp)
    (by decide +kernel)

private theorem pr123299821 : Nat.Prime 123299821 :=
  Entry.sound (known := [2, 2, 3, 3, 3, 3, 5, 7, 83, 131]) (u := ⟨123299821, 2, [2, 2, 3, 3, 3, 3, 5, 7, 83, 131]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr7,pr83,pr131]; simp)
    (by decide +kernel)

private theorem pr128469149 : Nat.Prime 128469149 :=
  Entry.sound (known := [2, 2, 32117287]) (u := ⟨128469149, 2, [2, 2, 32117287]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr32117287]; simp)
    (by decide +kernel)

private theorem pr128469151 : Nat.Prime 128469151 :=
  Entry.sound (known := [2, 3, 3, 5, 5, 67, 4261]) (u := ⟨128469151, 3, [2, 3, 3, 5, 5, 67, 4261]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr67,pr4261]; simp)
    (by decide +kernel)

private theorem pr128469157 : Nat.Prime 128469157 :=
  Entry.sound (known := [2, 2, 3, 10705763]) (u := ⟨128469157, 2, [2, 2, 3, 10705763]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr10705763]; simp)
    (by decide +kernel)

private theorem pr128469161 : Nat.Prime 128469161 :=
  Entry.sound (known := [2, 2, 2, 5, 257, 12497]) (u := ⟨128469161, 3, [2, 2, 2, 5, 257, 12497]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr257,pr12497]; simp)
    (by decide +kernel)

private theorem pr128469163 : Nat.Prime 128469163 :=
  Entry.sound (known := [2, 3, 21411527]) (u := ⟨128469163, 2, [2, 3, 21411527]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr21411527]; simp)
    (by decide +kernel)

private theorem pr128469167 : Nat.Prime 128469167 :=
  Entry.sound (known := [2, 7, 9176369]) (u := ⟨128469167, 5, [2, 7, 9176369]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr9176369]; simp)
    (by decide +kernel)

private theorem pr128469169 : Nat.Prime 128469169 :=
  Entry.sound (known := [2, 2, 2, 2, 3, 3, 23, 79, 491]) (u := ⟨128469169, 7, [2, 2, 2, 2, 3, 3, 23, 79, 491]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr23,pr79,pr491]; simp)
    (by decide +kernel)

private theorem pr128469179 : Nat.Prime 128469179 :=
  Entry.sound (known := [2, 64234589]) (u := ⟨128469179, 2, [2, 64234589]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr64234589]; simp)
    (by decide +kernel)

private theorem pr128469181 : Nat.Prime 128469181 :=
  Entry.sound (known := [2, 2, 3, 5, 7, 7, 37, 1181]) (u := ⟨128469181, 10, [2, 2, 3, 5, 7, 7, 37, 1181]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr7,pr37,pr1181]; simp)
    (by decide +kernel)

private theorem pr180258121 : Nat.Prime 180258121 :=
  Entry.sound (known := [2, 2, 2, 3, 3, 5, 7, 233, 307]) (u := ⟨180258121, 22, [2, 2, 2, 3, 3, 5, 7, 233, 307]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr7,pr233,pr307]; simp)
    (by decide +kernel)

private theorem pr195117773 : Nat.Prime 195117773 :=
  Entry.sound (known := [2, 2, 17, 17, 61, 2767]) (u := ⟨195117773, 2, [2, 2, 17, 17, 61, 2767]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr17,pr61,pr2767]; simp)
    (by decide +kernel)

private theorem pr214986203 : Nat.Prime 214986203 :=
  Entry.sound (known := [2, 439, 244859]) (u := ⟨214986203, 2, [2, 439, 244859]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr439,pr244859]; simp)
    (by decide +kernel)

private theorem pr261672773 : Nat.Prime 261672773 :=
  Entry.sound (known := [2, 2, 17, 71, 83, 653]) (u := ⟨261672773, 2, [2, 2, 17, 71, 83, 653]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr17,pr71,pr83,pr653]; simp)
    (by decide +kernel)

private theorem pr261672779 : Nat.Prime 261672779 :=
  Entry.sound (known := [2, 787, 166247]) (u := ⟨261672779, 2, [2, 787, 166247]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr787,pr166247]; simp)
    (by decide +kernel)

private theorem pr261672781 : Nat.Prime 261672781 :=
  Entry.sound (known := [2, 2, 3, 5, 107, 40759]) (u := ⟨261672781, 6, [2, 2, 3, 5, 107, 40759]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr107,pr40759]; simp)
    (by decide +kernel)

private theorem pr261672787 : Nat.Prime 261672787 :=
  Entry.sound (known := [2, 3, 3, 181, 80317]) (u := ⟨261672787, 2, [2, 3, 3, 181, 80317]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr181,pr80317]; simp)
    (by decide +kernel)

private theorem pr261672791 : Nat.Prime 261672791 :=
  Entry.sound (known := [2, 5, 1291, 20269]) (u := ⟨261672791, 7, [2, 5, 1291, 20269]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr1291,pr20269]; simp)
    (by decide +kernel)

private theorem pr261672793 : Nat.Prime 261672793 :=
  Entry.sound (known := [2, 2, 2, 3, 10903033]) (u := ⟨261672793, 10, [2, 2, 2, 3, 10903033]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr10903033]; simp)
    (by decide +kernel)

private theorem pr261672797 : Nat.Prime 261672797 :=
  Entry.sound (known := [2, 2, 7, 11, 849587]) (u := ⟨261672797, 2, [2, 2, 7, 11, 849587]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr11,pr849587]; simp)
    (by decide +kernel)

private theorem pr261672799 : Nat.Prime 261672799 :=
  Entry.sound (known := [2, 3, 31, 61, 23063]) (u := ⟨261672799, 12, [2, 3, 31, 61, 23063]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr31,pr61,pr23063]; simp)
    (by decide +kernel)

private theorem pr261672809 : Nat.Prime 261672809 :=
  Entry.sound (known := [2, 2, 2, 32709101]) (u := ⟨261672809, 3, [2, 2, 2, 32709101]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr32709101]; simp)
    (by decide +kernel)

private theorem pr261672811 : Nat.Prime 261672811 :=
  Entry.sound (known := [2, 3, 5, 7, 1246061]) (u := ⟨261672811, 10, [2, 3, 5, 7, 1246061]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr7,pr1246061]; simp)
    (by decide +kernel)

private theorem pr268747319 : Nat.Prime 268747319 :=
  Entry.sound (known := [2, 7, 23, 67, 12457]) (u := ⟨268747319, 11, [2, 7, 23, 67, 12457]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr23,pr67,pr12457]; simp)
    (by decide +kernel)

private theorem pr275525231 : Nat.Prime 275525231 :=
  Entry.sound (known := [2, 5, 29, 127, 7481]) (u := ⟨275525231, 7, [2, 5, 29, 127, 7481]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr29,pr127,pr7481]; simp)
    (by decide +kernel)

private theorem pr380762609 : Nat.Prime 380762609 :=
  Entry.sound (known := [2, 2, 2, 2, 23, 67, 15443]) (u := ⟨380762609, 3, [2, 2, 2, 2, 23, 67, 15443]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr23,pr67,pr15443]; simp)
    (by decide +kernel)

private theorem pr397134337 : Nat.Prime 397134337 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 258551]) (u := ⟨397134337, 5, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 258551]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr258551]; simp)
    (by decide +kernel)

private theorem pr551050429 : Nat.Prime 551050429 :=
  Entry.sound (known := [2, 2, 3, 73, 107, 5879]) (u := ⟨551050429, 6, [2, 2, 3, 73, 107, 5879]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr73,pr107,pr5879]; simp)
    (by decide +kernel)

private theorem pr551050433 : Nat.Prime 551050433 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 1721, 5003]) (u := ⟨551050433, 3, [2, 2, 2, 2, 2, 2, 1721, 5003]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr1721,pr5003]; simp)
    (by decide +kernel)

private theorem pr551050439 : Nat.Prime 551050439 :=
  Entry.sound (known := [2, 79, 3487661]) (u := ⟨551050439, 7, [2, 79, 3487661]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr79,pr3487661]; simp)
    (by decide +kernel)

private theorem pr551050441 : Nat.Prime 551050441 :=
  Entry.sound (known := [2, 2, 2, 3, 5, 1291, 3557]) (u := ⟨551050441, 11, [2, 2, 2, 3, 5, 1291, 3557]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr1291,pr3557]; simp)
    (by decide +kernel)

private theorem pr551050447 : Nat.Prime 551050447 :=
  Entry.sound (known := [2, 3, 83, 1106527]) (u := ⟨551050447, 3, [2, 3, 83, 1106527]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr83,pr1106527]; simp)
    (by decide +kernel)

private theorem pr551050453 : Nat.Prime 551050453 :=
  Entry.sound (known := [2, 2, 3, 3, 3, 3, 131, 12983]) (u := ⟨551050453, 5, [2, 2, 3, 3, 3, 3, 131, 12983]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr131,pr12983]; simp)
    (by decide +kernel)

private theorem pr551050457 : Nat.Prime 551050457 :=
  Entry.sound (known := [2, 2, 2, 11, 11, 569267]) (u := ⟨551050457, 3, [2, 2, 2, 11, 11, 569267]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr11,pr569267]; simp)
    (by decide +kernel)

private theorem pr551050459 : Nat.Prime 551050459 :=
  Entry.sound (known := [2, 3, 7, 1151, 11399]) (u := ⟨551050459, 3, [2, 3, 7, 1151, 11399]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr1151,pr11399]; simp)
    (by decide +kernel)

private theorem pr551050463 : Nat.Prime 551050463 :=
  Entry.sound (known := [2, 275525231]) (u := ⟨551050463, 5, [2, 275525231]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr275525231]; simp)
    (by decide +kernel)

private theorem pr551050469 : Nat.Prime 551050469 :=
  Entry.sound (known := [2, 2, 23, 2393, 2503]) (u := ⟨551050469, 2, [2, 2, 23, 2393, 2503]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr23,pr2393,pr2503]; simp)
    (by decide +kernel)

private theorem pr571143913 : Nat.Prime 571143913 :=
  Entry.sound (known := [2, 2, 2, 3, 23, 67, 15443]) (u := ⟨571143913, 10, [2, 2, 2, 3, 23, 67, 15443]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr23,pr67,pr15443]; simp)
    (by decide +kernel)

private theorem pr644958623 : Nat.Prime 644958623 :=
  Entry.sound (known := [2, 7, 11, 4188043]) (u := ⟨644958623, 5, [2, 7, 11, 4188043]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr11,pr4188043]; simp)
    (by decide +kernel)

private theorem pr703821269 : Nat.Prime 703821269 :=
  Entry.sound (known := [2, 2, 151, 151, 7717]) (u := ⟨703821269, 2, [2, 2, 151, 151, 7717]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr151,pr7717]; simp)
    (by decide +kernel)

private theorem pr709168459 : Nat.Prime 709168459 :=
  Entry.sound (known := [2, 3, 118194743]) (u := ⟨709168459, 3, [2, 3, 118194743]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr118194743]; simp)
    (by decide +kernel)

private theorem pr910935901 : Nat.Prime 910935901 :=
  Entry.sound (known := [2, 2, 3, 3, 5, 5, 7, 144593]) (u := ⟨910935901, 11, [2, 2, 3, 3, 5, 5, 7, 144593]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr7,pr144593]; simp)
    (by decide +kernel)

private theorem pr910935911 : Nat.Prime 910935911 :=
  Entry.sound (known := [2, 5, 53, 1718747]) (u := ⟨910935911, 7, [2, 5, 53, 1718747]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr53,pr1718747]; simp)
    (by decide +kernel)

private theorem pr910935913 : Nat.Prime 910935913 :=
  Entry.sound (known := [2, 2, 2, 3, 37955663]) (u := ⟨910935913, 5, [2, 2, 2, 3, 37955663]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr37955663]; simp)
    (by decide +kernel)

private theorem pr910935917 : Nat.Prime 910935917 :=
  Entry.sound (known := [2, 2, 11, 11, 1882099]) (u := ⟨910935917, 2, [2, 2, 11, 11, 1882099]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr11,pr1882099]; simp)
    (by decide +kernel)

private theorem pr910935919 : Nat.Prime 910935919 :=
  Entry.sound (known := [2, 3, 3, 191, 264961]) (u := ⟨910935919, 3, [2, 3, 3, 191, 264961]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr191,pr264961]; simp)
    (by decide +kernel)

private theorem pr910935923 : Nat.Prime 910935923 :=
  Entry.sound (known := [2, 13, 17, 509, 4049]) (u := ⟨910935923, 2, [2, 13, 17, 509, 4049]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr13,pr17,pr509,pr4049]; simp)
    (by decide +kernel)

private theorem pr910935929 : Nat.Prime 910935929 :=
  Entry.sound (known := [2, 2, 2, 7, 59, 59, 4673]) (u := ⟨910935929, 3, [2, 2, 2, 7, 59, 59, 4673]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr59,pr4673]; simp)
    (by decide +kernel)

private theorem pr910935931 : Nat.Prime 910935931 :=
  Entry.sound (known := [2, 3, 5, 23, 31, 37, 1151]) (u := ⟨910935931, 2, [2, 3, 5, 23, 31, 37, 1151]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr23,pr31,pr37,pr1151]; simp)
    (by decide +kernel)

private theorem pr910935937 : Nat.Prime 910935937 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 29, 61, 149]) (u := ⟨910935937, 5, [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 29, 61, 149]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr29,pr61,pr149]; simp)
    (by decide +kernel)

private theorem pr910935941 : Nat.Prime 910935941 :=
  Entry.sound (known := [2, 2, 5, 107, 113, 3767]) (u := ⟨910935941, 2, [2, 2, 5, 107, 113, 3767]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr107,pr113,pr3767]; simp)
    (by decide +kernel)

private theorem pr964669609 : Nat.Prime 964669609 :=
  Entry.sound (known := [2, 2, 2, 3, 3, 3, 7, 137, 4657]) (u := ⟨964669609, 13, [2, 2, 2, 3, 3, 3, 7, 137, 4657]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr137,pr4657]; simp)
    (by decide +kernel)

private theorem pr964669613 : Nat.Prime 964669613 :=
  Entry.sound (known := [2, 2, 47297, 5099]) (u := ⟨964669613, 2, [2, 2, 47297, 5099]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5099,pr47297]; simp)
    (by decide +kernel)

private theorem pr964669619 : Nat.Prime 964669619 :=
  Entry.sound (known := [2, 11, 67, 359, 1823]) (u := ⟨964669619, 2, [2, 11, 67, 359, 1823]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr11,pr67,pr359,pr1823]; simp)
    (by decide +kernel)

private theorem pr964669621 : Nat.Prime 964669621 :=
  Entry.sound (known := [2, 2, 3, 5, 109, 147503]) (u := ⟨964669621, 6, [2, 2, 3, 5, 109, 147503]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr109,pr147503]; simp)
    (by decide +kernel)

private theorem pr964669627 : Nat.Prime 964669627 :=
  Entry.sound (known := [2, 3, 3, 53592757]) (u := ⟨964669627, 2, [2, 3, 3, 53592757]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr53592757]; simp)
    (by decide +kernel)

private theorem pr964669631 : Nat.Prime 964669631 :=
  Entry.sound (known := [2, 5, 29, 1801, 1847]) (u := ⟨964669631, 7, [2, 5, 29, 1801, 1847]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr29,pr1801,pr1847]; simp)
    (by decide +kernel)

private theorem pr964669633 : Nat.Prime 964669633 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 3, 79, 63599]) (u := ⟨964669633, 29, [2, 2, 2, 2, 2, 2, 3, 79, 63599]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr79,pr63599]; simp)
    (by decide +kernel)

private theorem pr964669637 : Nat.Prime 964669637 :=
  Entry.sound (known := [2, 2, 7, 34452487]) (u := ⟨964669637, 2, [2, 2, 7, 34452487]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr34452487]; simp)
    (by decide +kernel)

private theorem pr964669639 : Nat.Prime 964669639 :=
  Entry.sound (known := [2, 3, 6451, 24923]) (u := ⟨964669639, 3, [2, 3, 6451, 24923]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr6451,pr24923]; simp)
    (by decide +kernel)

private theorem pr964669649 : Nat.Prime 964669649 :=
  Entry.sound (known := [2, 2, 2, 2, 41, 127, 11579]) (u := ⟨964669649, 3, [2, 2, 2, 2, 41, 127, 11579]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr41,pr127,pr11579]; simp)
    (by decide +kernel)

private theorem pr986398571 : Nat.Prime 986398571 :=
  Entry.sound (known := [2, 5, 89, 1108313]) (u := ⟨986398571, 6, [2, 5, 89, 1108313]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr89,pr1108313]; simp)
    (by decide +kernel)

private theorem pr1130710033 : Nat.Prime 1130710033 :=
  Entry.sound (known := [2, 2, 2, 2, 3, 3, 7852153]) (u := ⟨1130710033, 5, [2, 2, 2, 2, 3, 3, 7852153]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7852153]; simp)
    (by decide +kernel)

private theorem pr1170706613 : Nat.Prime 1170706613 :=
  Entry.sound (known := [2, 2, 53, 463, 11927]) (u := ⟨1170706613, 2, [2, 2, 53, 463, 11927]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr53,pr463,pr11927]; simp)
    (by decide +kernel)

private theorem pr1170706619 : Nat.Prime 1170706619 :=
  Entry.sound (known := [2, 331, 1768439]) (u := ⟨1170706619, 2, [2, 331, 1768439]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr331,pr1768439]; simp)
    (by decide +kernel)

private theorem pr1170706627 : Nat.Prime 1170706627 :=
  Entry.sound (known := [2, 3, 3, 29, 2242733]) (u := ⟨1170706627, 2, [2, 3, 3, 29, 2242733]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr29,pr2242733]; simp)
    (by decide +kernel)

private theorem pr1170706631 : Nat.Prime 1170706631 :=
  Entry.sound (known := [2, 5, 31, 311, 12143]) (u := ⟨1170706631, 19, [2, 5, 31, 311, 12143]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr31,pr311,pr12143]; simp)
    (by decide +kernel)

private theorem pr1170706633 : Nat.Prime 1170706633 :=
  Entry.sound (known := [2, 2, 2, 3, 17, 17, 61, 2767]) (u := ⟨1170706633, 5, [2, 2, 2, 3, 17, 17, 61, 2767]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr17,pr61,pr2767]; simp)
    (by decide +kernel)

private theorem pr1170706637 : Nat.Prime 1170706637 :=
  Entry.sound (known := [2, 2, 11, 233, 114193]) (u := ⟨1170706637, 5, [2, 2, 11, 233, 114193]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr11,pr233,pr114193]; simp)
    (by decide +kernel)

private theorem pr1170706639 : Nat.Prime 1170706639 :=
  Entry.sound (known := [2, 3, 195117773]) (u := ⟨1170706639, 7, [2, 3, 195117773]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr195117773]; simp)
    (by decide +kernel)

private theorem pr1170706643 : Nat.Prime 1170706643 :=
  Entry.sound (known := [2, 7, 7121, 11743]) (u := ⟨1170706643, 2, [2, 7, 7121, 11743]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr7121,pr11743]; simp)
    (by decide +kernel)

private theorem pr1170706651 : Nat.Prime 1170706651 :=
  Entry.sound (known := [2, 3, 5, 5, 139, 56149]) (u := ⟨1170706651, 11, [2, 3, 5, 5, 139, 56149]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr139,pr56149]; simp)
    (by decide +kernel)

private theorem pr1275627607 : Nat.Prime 1275627607 :=
  Entry.sound (known := [2, 3, 11, 17, 67, 71, 239]) (u := ⟨1275627607, 3, [2, 3, 11, 17, 67, 71, 239]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr11,pr17,pr67,pr71,pr239]; simp)
    (by decide +kernel)

private theorem pr1289917217 : Nat.Prime 1289917217 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 7, 29, 198571]) (u := ⟨1289917217, 3, [2, 2, 2, 2, 2, 7, 29, 198571]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr29,pr198571]; simp)
    (by decide +kernel)

private theorem pr1289917219 : Nat.Prime 1289917219 :=
  Entry.sound (known := [2, 3, 214986203]) (u := ⟨1289917219, 3, [2, 3, 214986203]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr214986203]; simp)
    (by decide +kernel)

private theorem pr1289917229 : Nat.Prime 1289917229 :=
  Entry.sound (known := [2, 2, 17, 89, 213139]) (u := ⟨1289917229, 2, [2, 2, 17, 89, 213139]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr17,pr89,pr213139]; simp)
    (by decide +kernel)

private theorem pr1289917231 : Nat.Prime 1289917231 :=
  Entry.sound (known := [2, 3, 5, 7, 6142463]) (u := ⟨1289917231, 12, [2, 3, 5, 7, 6142463]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr7,pr6142463]; simp)
    (by decide +kernel)

private theorem pr1289917241 : Nat.Prime 1289917241 :=
  Entry.sound (known := [2, 2, 2, 5, 1249, 25819]) (u := ⟨1289917241, 6, [2, 2, 2, 5, 1249, 25819]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr1249,pr25819]; simp)
    (by decide +kernel)

private theorem pr1289917243 : Nat.Prime 1289917243 :=
  Entry.sound (known := [2, 3, 3, 71662069]) (u := ⟨1289917243, 2, [2, 3, 3, 71662069]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr71662069]; simp)
    (by decide +kernel)

private theorem pr1289917247 : Nat.Prime 1289917247 :=
  Entry.sound (known := [2, 644958623]) (u := ⟨1289917247, 5, [2, 644958623]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr644958623]; simp)
    (by decide +kernel)

private theorem pr1289917249 : Nat.Prime 1289917249 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 3, 6718319]) (u := ⟨1289917249, 7, [2, 2, 2, 2, 2, 2, 3, 6718319]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr6718319]; simp)
    (by decide +kernel)

private theorem pr1289917253 : Nat.Prime 1289917253 :=
  Entry.sound (known := [2, 2, 13, 97, 255733]) (u := ⟨1289917253, 3, [2, 2, 13, 97, 255733]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr13,pr97,pr255733]; simp)
    (by decide +kernel)

private theorem pr1523050433 : Nat.Prime 1523050433 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 23, 67, 15443]) (u := ⟨1523050433, 3, [2, 2, 2, 2, 2, 2, 23, 67, 15443]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr23,pr67,pr15443]; simp)
    (by decide +kernel)

private theorem pr1634175211 : Nat.Prime 1634175211 :=
  Entry.sound (known := [2, 3, 5, 241, 226027]) (u := ⟨1634175211, 2, [2, 3, 5, 241, 226027]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr241,pr226027]; simp)
    (by decide +kernel)

private theorem pr1634175217 : Nat.Prime 1634175217 :=
  Entry.sound (known := [2, 2, 2, 2, 3, 3, 3, 3782813]) (u := ⟨1634175217, 5, [2, 2, 2, 2, 3, 3, 3, 3782813]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr3782813]; simp)
    (by decide +kernel)

private theorem pr1634175223 : Nat.Prime 1634175223 :=
  Entry.sound (known := [2, 3, 263, 1035599]) (u := ⟨1634175223, 5, [2, 3, 263, 1035599]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr263,pr1035599]; simp)
    (by decide +kernel)

private theorem pr1634175227 : Nat.Prime 1634175227 :=
  Entry.sound (known := [2, 37, 73, 302513]) (u := ⟨1634175227, 2, [2, 37, 73, 302513]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr37,pr73,pr302513]; simp)
    (by decide +kernel)

private theorem pr1634175229 : Nat.Prime 1634175229 :=
  Entry.sound (known := [2, 2, 3, 7, 19454467]) (u := ⟨1634175229, 2, [2, 2, 3, 7, 19454467]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr19454467]; simp)
    (by decide +kernel)

private theorem pr1634175233 : Nat.Prime 1634175233 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 2, 2, 379, 16843]) (u := ⟨1634175233, 3, [2, 2, 2, 2, 2, 2, 2, 2, 379, 16843]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr379,pr16843]; simp)
    (by decide +kernel)

private theorem pr1634175239 : Nat.Prime 1634175239 :=
  Entry.sound (known := [2, 61, 1447, 9257]) (u := ⟨1634175239, 7, [2, 61, 1447, 9257]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr61,pr1447,pr9257]; simp)
    (by decide +kernel)

private theorem pr1634175241 : Nat.Prime 1634175241 :=
  Entry.sound (known := [2, 2, 2, 3, 5, 2293, 5939]) (u := ⟨1634175241, 7, [2, 2, 2, 3, 5, 2293, 5939]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr2293,pr5939]; simp)
    (by decide +kernel)

private theorem pr1634175247 : Nat.Prime 1634175247 :=
  Entry.sound (known := [2, 3, 11, 1747, 14173]) (u := ⟨1634175247, 3, [2, 3, 11, 1747, 14173]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr11,pr1747,pr14173]; simp)
    (by decide +kernel)

private theorem pr1634175251 : Nat.Prime 1634175251 :=
  Entry.sound (known := [2, 5, 5, 5, 401, 16301]) (u := ⟨1634175251, 2, [2, 5, 5, 5, 401, 16301]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr401,pr16301]; simp)
    (by decide +kernel)

private theorem pr1972797103 : Nat.Prime 1972797103 :=
  Entry.sound (known := [2, 3, 3, 109599839]) (u := ⟨1972797103, 3, [2, 3, 3, 109599839]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr109599839]; simp)
    (by decide +kernel)

private theorem pr1972797107 : Nat.Prime 1972797107 :=
  Entry.sound (known := [2, 7, 1549, 90971]) (u := ⟨1972797107, 2, [2, 7, 1549, 90971]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr1549,pr90971]; simp)
    (by decide +kernel)

private theorem pr1972797109 : Nat.Prime 1972797109 :=
  Entry.sound (known := [2, 2, 3, 1999, 82241]) (u := ⟨1972797109, 2, [2, 2, 3, 1999, 82241]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr1999,pr82241]; simp)
    (by decide +kernel)

private theorem pr1972797119 : Nat.Prime 1972797119 :=
  Entry.sound (known := [2, 7919, 124561]) (u := ⟨1972797119, 13, [2, 7919, 124561]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7919,pr124561]; simp)
    (by decide +kernel)

private theorem pr1972797121 : Nat.Prime 1972797121 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 7, 83, 131]) (u := ⟨1972797121, 23, [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 7, 83, 131]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr7,pr83,pr131]; simp)
    (by decide +kernel)

private theorem pr1972797131 : Nat.Prime 1972797131 :=
  Entry.sound (known := [2, 5, 17, 11604689]) (u := ⟨1972797131, 6, [2, 5, 17, 11604689]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr17,pr11604689]; simp)
    (by decide +kernel)

private theorem pr1972797133 : Nat.Prime 1972797133 :=
  Entry.sound (known := [2, 2, 3, 19, 19, 455401]) (u := ⟨1972797133, 2, [2, 2, 3, 19, 19, 455401]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr19,pr455401]; simp)
    (by decide +kernel)

private theorem pr1972797137 : Nat.Prime 1972797137 :=
  Entry.sound (known := [2, 2, 2, 2, 123299821]) (u := ⟨1972797137, 3, [2, 2, 2, 2, 123299821]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr123299821]; simp)
    (by decide +kernel)

private theorem pr1972797139 : Nat.Prime 1972797139 :=
  Entry.sound (known := [2, 3, 3, 13, 8430757]) (u := ⟨1972797139, 3, [2, 3, 3, 13, 8430757]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr13,pr8430757]; simp)
    (by decide +kernel)

private theorem pr1972797143 : Nat.Prime 1972797143 :=
  Entry.sound (known := [2, 986398571]) (u := ⟨1972797143, 5, [2, 986398571]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr986398571]; simp)
    (by decide +kernel)

private theorem pr2072968393 : Nat.Prime 2072968393 :=
  Entry.sound (known := [2, 2, 2, 3, 11, 7852153]) (u := ⟨2072968393, 5, [2, 2, 2, 3, 11, 7852153]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr11,pr7852153]; simp)
    (by decide +kernel)

private theorem pr2284575649 : Nat.Prime 2284575649 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 3, 23, 67, 15443]) (u := ⟨2284575649, 7, [2, 2, 2, 2, 2, 3, 23, 67, 15443]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr23,pr67,pr15443]; simp)
    (by decide +kernel)

private theorem pr2551255211 : Nat.Prime 2551255211 :=
  Entry.sound (known := [2, 5, 7, 19, 1918237]) (u := ⟨2551255211, 2, [2, 5, 7, 19, 1918237]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr7,pr19,pr1918237]; simp)
    (by decide +kernel)

private theorem pr2981798711 : Nat.Prime 2981798711 :=
  Entry.sound (known := [2, 5, 11, 127, 461, 463]) (u := ⟨2981798711, 11, [2, 5, 11, 127, 461, 463]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr11,pr127,pr461,pr463]; simp)
    (by decide +kernel)

private theorem pr2981798713 : Nat.Prime 2981798713 :=
  Entry.sound (known := [2, 2, 2, 3, 3, 41413871]) (u := ⟨2981798713, 5, [2, 2, 2, 3, 3, 41413871]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr41413871]; simp)
    (by decide +kernel)

private theorem pr2981798717 : Nat.Prime 2981798717 :=
  Entry.sound (known := [2, 2, 13, 397, 144439]) (u := ⟨2981798717, 2, [2, 2, 13, 397, 144439]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr13,pr397,pr144439]; simp)
    (by decide +kernel)

private theorem pr2981798719 : Nat.Prime 2981798719 :=
  Entry.sound (known := [2, 3, 41, 12121133]) (u := ⟨2981798719, 3, [2, 3, 41, 12121133]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr41,pr12121133]; simp)
    (by decide +kernel)

private theorem pr2981798723 : Nat.Prime 2981798723 :=
  Entry.sound (known := [2, 7, 47, 4531609]) (u := ⟨2981798723, 2, [2, 7, 47, 4531609]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr47,pr4531609]; simp)
    (by decide +kernel)

private theorem pr2981798731 : Nat.Prime 2981798731 :=
  Entry.sound (known := [2, 3, 3, 3, 3, 5, 487, 7559]) (u := ⟨2981798731, 2, [2, 3, 3, 3, 3, 5, 487, 7559]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr487,pr7559]; simp)
    (by decide +kernel)

private theorem pr2981798737 : Nat.Prime 2981798737 :=
  Entry.sound (known := [2, 2, 2, 2, 3, 7, 31, 467, 613]) (u := ⟨2981798737, 5, [2, 2, 2, 2, 3, 7, 31, 467, 613]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr31,pr467,pr613]; simp)
    (by decide +kernel)

private theorem pr2981798741 : Nat.Prime 2981798741 :=
  Entry.sound (known := [2, 2, 5, 3067, 48611]) (u := ⟨2981798741, 2, [2, 2, 5, 3067, 48611]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr3067,pr48611]; simp)
    (by decide +kernel)

private theorem pr2981798747 : Nat.Prime 2981798747 :=
  Entry.sound (known := [2, 107, 1223, 11393]) (u := ⟨2981798747, 2, [2, 107, 1223, 11393]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr107,pr1223,pr11393]; simp)
    (by decide +kernel)

private theorem pr2981798749 : Nat.Prime 2981798749 :=
  Entry.sound (known := [2, 2, 3, 3, 82827743]) (u := ⟨2981798749, 2, [2, 2, 3, 3, 82827743]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr82827743]; simp)
    (by decide +kernel)

private theorem pr5102510423 : Nat.Prime 5102510423 :=
  Entry.sound (known := [2, 2551255211]) (u := ⟨5102510423, 5, [2, 2551255211]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr2551255211]; simp)
    (by decide +kernel)

private theorem pr5102510429 : Nat.Prime 5102510429 :=
  Entry.sound (known := [2, 2, 1275627607]) (u := ⟨5102510429, 2, [2, 2, 1275627607]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr1275627607]; simp)
    (by decide +kernel)

private theorem pr5102510431 : Nat.Prime 5102510431 :=
  Entry.sound (known := [2, 3, 5, 2129, 79889]) (u := ⟨5102510431, 3, [2, 3, 5, 2129, 79889]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr2129,pr79889]; simp)
    (by decide +kernel)

private theorem pr5102510437 : Nat.Prime 5102510437 :=
  Entry.sound (known := [2, 2, 3, 3, 3, 3, 15748489]) (u := ⟨5102510437, 2, [2, 2, 3, 3, 3, 3, 15748489]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr15748489]; simp)
    (by decide +kernel)

private theorem pr5102510443 : Nat.Prime 5102510443 :=
  Entry.sound (known := [2, 3, 89, 9555263]) (u := ⟨5102510443, 2, [2, 3, 89, 9555263]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr89,pr9555263]; simp)
    (by decide +kernel)

private theorem pr5102510447 : Nat.Prime 5102510447 :=
  Entry.sound (known := [2, 11, 53, 311, 14071]) (u := ⟨5102510447, 10, [2, 11, 53, 311, 14071]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr11,pr53,pr311,pr14071]; simp)
    (by decide +kernel)

private theorem pr5102510449 : Nat.Prime 5102510449 :=
  Entry.sound (known := [2, 2, 2, 2, 3, 7, 15186043]) (u := ⟨5102510449, 38, [2, 2, 2, 2, 3, 7, 15186043]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr15186043]; simp)
    (by decide +kernel)

private theorem pr5102510453 : Nat.Prime 5102510453 :=
  Entry.sound (known := [2, 2, 13, 59, 1259, 1321]) (u := ⟨5102510453, 2, [2, 2, 13, 59, 1259, 1321]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr13,pr59,pr1259,pr1321]; simp)
    (by decide +kernel)

private theorem pr5102510459 : Nat.Prime 5102510459 :=
  Entry.sound (known := [2, 17, 19, 19, 415717]) (u := ⟨5102510459, 6, [2, 17, 19, 19, 415717]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr17,pr19,pr415717]; simp)
    (by decide +kernel)

private theorem pr5102510461 : Nat.Prime 5102510461 :=
  Entry.sound (known := [2, 2, 3, 5, 79, 151, 7129]) (u := ⟨5102510461, 17, [2, 2, 3, 5, 79, 151, 7129]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr79,pr151,pr7129]; simp)
    (by decide +kernel)

private theorem pr5102510467 : Nat.Prime 5102510467 :=
  Entry.sound (known := [2, 3, 1913, 444547]) (u := ⟨5102510467, 5, [2, 3, 1913, 444547]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr1913,pr444547]; simp)
    (by decide +kernel)

private theorem pr6332926333 : Nat.Prime 6332926333 :=
  Entry.sound (known := [2, 2, 3, 1667, 316583]) (u := ⟨6332926333, 2, [2, 2, 3, 1667, 316583]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr1667,pr316583]; simp)
    (by decide +kernel)

private theorem pr8599914209 : Nat.Prime 8599914209 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 268747319]) (u := ⟨8599914209, 3, [2, 2, 2, 2, 2, 268747319]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr268747319]; simp)
    (by decide +kernel)

private theorem pr8599914217 : Nat.Prime 8599914217 :=
  Entry.sound (known := [2, 2, 2, 3, 3, 19, 6286487]) (u := ⟨8599914217, 5, [2, 2, 2, 3, 3, 19, 6286487]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr19,pr6286487]; simp)
    (by decide +kernel)

private theorem pr8599914221 : Nat.Prime 8599914221 :=
  Entry.sound (known := [2, 2, 5, 127, 3385793]) (u := ⟨8599914221, 3, [2, 2, 5, 127, 3385793]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr127,pr3385793]; simp)
    (by decide +kernel)

private theorem pr8599914223 : Nat.Prime 8599914223 :=
  Entry.sound (known := [2, 3, 23, 59, 1056241]) (u := ⟨8599914223, 3, [2, 3, 23, 59, 1056241]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr23,pr59,pr1056241]; simp)
    (by decide +kernel)

private theorem pr8599914227 : Nat.Prime 8599914227 :=
  Entry.sound (known := [2, 2113, 2035001]) (u := ⟨8599914227, 2, [2, 2113, 2035001]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr2113,pr2035001]; simp)
    (by decide +kernel)

private theorem pr8599914229 : Nat.Prime 8599914229 :=
  Entry.sound (known := [2, 2, 3, 31, 1201, 19249]) (u := ⟨8599914229, 14, [2, 2, 3, 31, 1201, 19249]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr31,pr1201,pr19249]; simp)
    (by decide +kernel)

private theorem pr8599914233 : Nat.Prime 8599914233 :=
  Entry.sound (known := [2, 2, 2, 7, 13, 2861, 4129]) (u := ⟨8599914233, 5, [2, 2, 2, 7, 13, 2861, 4129]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr13,pr2861,pr4129]; simp)
    (by decide +kernel)

private theorem pr8599914241 : Nat.Prime 8599914241 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 2239561]) (u := ⟨8599914241, 11, [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 2239561]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr2239561]; simp)
    (by decide +kernel)

private theorem pr8599914247 : Nat.Prime 8599914247 :=
  Entry.sound (known := [2, 3, 7, 7, 11, 41, 79, 821]) (u := ⟨8599914247, 3, [2, 3, 7, 7, 11, 41, 79, 821]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr11,pr41,pr79,pr821]; simp)
    (by decide +kernel)

private theorem pr9138302597 : Nat.Prime 9138302597 :=
  Entry.sound (known := [2, 2, 2284575649]) (u := ⟨9138302597, 2, [2, 2, 2284575649]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr2284575649]; simp)
    (by decide +kernel)

private theorem pr9138302599 : Nat.Prime 9138302599 :=
  Entry.sound (known := [2, 3, 1523050433]) (u := ⟨9138302599, 6, [2, 3, 1523050433]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr1523050433]; simp)
    (by decide +kernel)

private theorem pr9138302603 : Nat.Prime 9138302603 :=
  Entry.sound (known := [2, 11, 11, 11, 13, 347, 761]) (u := ⟨9138302603, 2, [2, 11, 11, 11, 13, 347, 761]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr11,pr13,pr347,pr761]; simp)
    (by decide +kernel)

private theorem pr9138302609 : Nat.Prime 9138302609 :=
  Entry.sound (known := [2, 2, 2, 2, 571143913]) (u := ⟨9138302609, 3, [2, 2, 2, 2, 571143913]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr571143913]; simp)
    (by decide +kernel)

private theorem pr9138302611 : Nat.Prime 9138302611 :=
  Entry.sound (known := [2, 3, 5, 149, 2044363]) (u := ⟨9138302611, 7, [2, 3, 5, 149, 2044363]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr149,pr2044363]; simp)
    (by decide +kernel)

private theorem pr9138302617 : Nat.Prime 9138302617 :=
  Entry.sound (known := [2, 2, 2, 3, 380762609]) (u := ⟨9138302617, 13, [2, 2, 2, 3, 380762609]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr380762609]; simp)
    (by decide +kernel)

private theorem pr9138302623 : Nat.Prime 9138302623 :=
  Entry.sound (known := [2, 3, 3, 421, 1205899]) (u := ⟨9138302623, 3, [2, 3, 3, 421, 1205899]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr421,pr1205899]; simp)
    (by decide +kernel)

private theorem pr9138302627 : Nat.Prime 9138302627 :=
  Entry.sound (known := [2, 283, 16145411]) (u := ⟨9138302627, 2, [2, 283, 16145411]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr283,pr16145411]; simp)
    (by decide +kernel)

private theorem pr9138302629 : Nat.Prime 9138302629 :=
  Entry.sound (known := [2, 2, 3, 7, 7, 13, 743, 1609]) (u := ⟨9138302629, 6, [2, 2, 3, 7, 7, 13, 743, 1609]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr13,pr743,pr1609]; simp)
    (by decide +kernel)

private theorem pr9138302633 : Nat.Prime 9138302633 :=
  Entry.sound (known := [2, 2, 2, 13241, 86269]) (u := ⟨9138302633, 3, [2, 2, 2, 13241, 86269]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr13241,pr86269]; simp)
    (by decide +kernel)

private theorem pr9853497737 : Nat.Prime 9853497737 :=
  Entry.sound (known := [2, 2, 2, 19, 29, 47, 199, 239]) (u := ⟨9853497737, 3, [2, 2, 2, 19, 29, 47, 199, 239]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr19,pr29,pr47,pr199,pr239]; simp)
    (by decide +kernel)

private theorem pr9853497739 : Nat.Prime 9853497739 :=
  Entry.sound (known := [2, 3, 3, 7, 17, 277, 16607]) (u := ⟨9853497739, 2, [2, 3, 3, 7, 17, 277, 16607]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr17,pr277,pr16607]; simp)
    (by decide +kernel)

private theorem pr9853497743 : Nat.Prime 9853497743 :=
  Entry.sound (known := [2, 11, 1093, 409777]) (u := ⟨9853497743, 5, [2, 11, 1093, 409777]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr11,pr1093,pr409777]; simp)
    (by decide +kernel)

private theorem pr9853497749 : Nat.Prime 9853497749 :=
  Entry.sound (known := [2, 2, 107, 23022191]) (u := ⟨9853497749, 2, [2, 2, 107, 23022191]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr107,pr23022191]; simp)
    (by decide +kernel)

private theorem pr9853497751 : Nat.Prime 9853497751 :=
  Entry.sound (known := [2, 3, 5, 5, 5, 37, 61, 5821]) (u := ⟨9853497751, 3, [2, 3, 5, 5, 5, 37, 61, 5821]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr37,pr61,pr5821]; simp)
    (by decide +kernel)

private theorem pr9853497757 : Nat.Prime 9853497757 :=
  Entry.sound (known := [2, 2, 3, 3, 53, 953, 5419]) (u := ⟨9853497757, 5, [2, 2, 3, 3, 53, 953, 5419]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr53,pr953,pr5419]; simp)
    (by decide +kernel)

private theorem pr9853497761 : Nat.Prime 9853497761 :=
  Entry.sound (known := [2, 2, 2, 2, 2, 5, 1033, 59617]) (u := ⟨9853497761, 3, [2, 2, 2, 2, 2, 5, 1033, 59617]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr1033,pr59617]; simp)
    (by decide +kernel)

private theorem pr9853497763 : Nat.Prime 9853497763 :=
  Entry.sound (known := [2, 3, 89, 18452243]) (u := ⟨9853497763, 2, [2, 3, 89, 18452243]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr89,pr18452243]; simp)
    (by decide +kernel)

private theorem pr9853497767 : Nat.Prime 9853497767 :=
  Entry.sound (known := [2, 7, 703821269]) (u := ⟨9853497767, 5, [2, 7, 703821269]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr703821269]; simp)
    (by decide +kernel)

private theorem pr9853497769 : Nat.Prime 9853497769 :=
  Entry.sound (known := [2, 2, 2, 3, 14653, 28019]) (u := ⟨9853497769, 7, [2, 2, 2, 3, 14653, 28019]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr14653,pr28019]; simp)
    (by decide +kernel)

private theorem pr19856716853 : Nat.Prime 19856716853 :=
  Entry.sound (known := [2, 2, 7, 709168459]) (u := ⟨19856716853, 2, [2, 2, 7, 709168459]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr709168459]; simp)
    (by decide +kernel)

private theorem pr24875620691 : Nat.Prime 24875620691 :=
  Entry.sound (known := [2, 5, 1951, 1275019]) (u := ⟨24875620691, 2, [2, 5, 1951, 1275019]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr1951,pr1275019]; simp)
    (by decide +kernel)

private theorem pr24875620697 : Nat.Prime 24875620697 :=
  Entry.sound (known := [2, 2, 2, 29, 41, 2615183]) (u := ⟨24875620697, 3, [2, 2, 2, 29, 41, 2615183]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr29,pr41,pr2615183]; simp)
    (by decide +kernel)

private theorem pr24875620699 : Nat.Prime 24875620699 :=
  Entry.sound (known := [2, 3, 23, 180258121]) (u := ⟨24875620699, 2, [2, 3, 23, 180258121]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr23,pr180258121]; simp)
    (by decide +kernel)

private theorem pr24875620703 : Nat.Prime 24875620703 :=
  Entry.sound (known := [2, 17, 53, 13804451]) (u := ⟨24875620703, 5, [2, 17, 53, 13804451]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr17,pr53,pr13804451]; simp)
    (by decide +kernel)

private theorem pr24875620709 : Nat.Prime 24875620709 :=
  Entry.sound (known := [2, 2, 157, 2579, 15359]) (u := ⟨24875620709, 2, [2, 2, 157, 2579, 15359]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr157,pr2579,pr15359]; simp)
    (by decide +kernel)

private theorem pr24875620711 : Nat.Prime 24875620711 :=
  Entry.sound (known := [2, 3, 5, 59, 151, 163, 571]) (u := ⟨24875620711, 6, [2, 3, 5, 59, 151, 163, 571]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr59,pr151,pr163,pr571]; simp)
    (by decide +kernel)

private theorem pr24875620717 : Nat.Prime 24875620717 :=
  Entry.sound (known := [2, 2, 3, 2072968393]) (u := ⟨24875620717, 2, [2, 2, 3, 2072968393]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr2072968393]; simp)
    (by decide +kernel)

private theorem pr24875620723 : Nat.Prime 24875620723 :=
  Entry.sound (known := [2, 3, 3, 3, 47, 9801269]) (u := ⟨24875620723, 2, [2, 3, 3, 3, 47, 9801269]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr47,pr9801269]; simp)
    (by decide +kernel)

private theorem pr24875620727 : Nat.Prime 24875620727 :=
  Entry.sound (known := [2, 11, 1130710033]) (u := ⟨24875620727, 10, [2, 11, 1130710033]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr11,pr1130710033]; simp)
    (by decide +kernel)

private theorem pr24875620729 : Nat.Prime 24875620729 :=
  Entry.sound (known := [2, 2, 2, 3, 7, 1811, 81761]) (u := ⟨24875620729, 17, [2, 2, 2, 3, 7, 1811, 81761]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr1811,pr81761]; simp)
    (by decide +kernel)

private theorem pr39404874961 : Nat.Prime 39404874961 :=
  Entry.sound (known := [2, 2, 2, 2, 3, 3, 5, 11, 1907, 2609]) (u := ⟨39404874961, 38, [2, 2, 2, 2, 3, 3, 5, 11, 1907, 2609]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr11,pr1907,pr2609]; simp)
    (by decide +kernel)

private theorem pr39713433671 : Nat.Prime 39713433671 :=
  Entry.sound (known := [2, 5, 158657, 25031]) (u := ⟨39713433671, 7, [2, 5, 158657, 25031]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr25031,pr158657]; simp)
    (by decide +kernel)

private theorem pr39713433673 : Nat.Prime 39713433673 :=
  Entry.sound (known := [2, 2, 2, 3, 11, 67, 151, 14869]) (u := ⟨39713433673, 5, [2, 2, 2, 3, 11, 67, 151, 14869]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr11,pr67,pr151,pr14869]; simp)
    (by decide +kernel)

private theorem pr39713433677 : Nat.Prime 39713433677 :=
  Entry.sound (known := [2, 2, 7, 5563, 254959]) (u := ⟨39713433677, 2, [2, 2, 7, 5563, 254959]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr5563,pr254959]; simp)
    (by decide +kernel)

private theorem pr39713433679 : Nat.Prime 39713433679 :=
  Entry.sound (known := [2, 3, 3, 3, 17, 47, 920443]) (u := ⟨39713433679, 3, [2, 3, 3, 3, 17, 47, 920443]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr17,pr47,pr920443]; simp)
    (by decide +kernel)

private theorem pr39713433689 : Nat.Prime 39713433689 :=
  Entry.sound (known := [2, 2, 2, 149, 33316639]) (u := ⟨39713433689, 3, [2, 2, 2, 149, 33316639]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr149,pr33316639]; simp)
    (by decide +kernel)

private theorem pr39713433691 : Nat.Prime 39713433691 :=
  Entry.sound (known := [2, 3, 5, 7, 23, 8222243]) (u := ⟨39713433691, 3, [2, 3, 5, 7, 23, 8222243]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr7,pr23,pr8222243]; simp)
    (by decide +kernel)

private theorem pr39713433701 : Nat.Prime 39713433701 :=
  Entry.sound (known := [2, 2, 5, 5, 397134337]) (u := ⟨39713433701, 2, [2, 2, 5, 5, 397134337]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr397134337]; simp)
    (by decide +kernel)

private theorem pr39713433703 : Nat.Prime 39713433703 :=
  Entry.sound (known := [2, 3, 37, 107, 359, 4657]) (u := ⟨39713433703, 3, [2, 3, 37, 107, 359, 4657]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr37,pr107,pr359,pr4657]; simp)
    (by decide +kernel)

private theorem pr39713433707 : Nat.Prime 39713433707 :=
  Entry.sound (known := [2, 19856716853]) (u := ⟨39713433707, 2, [2, 19856716853]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr19856716853]; simp)
    (by decide +kernel)

private theorem pr39713433709 : Nat.Prime 39713433709 :=
  Entry.sound (known := [2, 2, 3, 13, 13, 113, 173297]) (u := ⟨39713433709, 2, [2, 2, 3, 13, 13, 113, 173297]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr13,pr113,pr173297]; simp)
    (by decide +kernel)

private theorem pr88660968661 : Nat.Prime 88660968661 :=
  Entry.sound (known := [2, 2, 3, 3, 3, 3, 5, 11, 1907, 2609]) (u := ⟨88660968661, 6, [2, 2, 3, 3, 3, 3, 5, 11, 1907, 2609]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr11,pr1907,pr2609]; simp)
    (by decide +kernel)

private theorem pr101326821329 : Nat.Prime 101326821329 :=
  Entry.sound (known := [2, 2, 2, 2, 6332926333]) (u := ⟨101326821329, 3, [2, 2, 2, 2, 6332926333]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr6332926333]; simp)
    (by decide +kernel)

private theorem pr236429249767 : Nat.Prime 236429249767 :=
  Entry.sound (known := [2, 3, 39404874961]) (u := ⟨236429249767, 5, [2, 3, 39404874961]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr39404874961]; simp)
    (by decide +kernel)

private theorem pr1418575498573 : Nat.Prime 1418575498573 :=
  Entry.sound (known := [2, 2, 3, 97, 379, 3215587]) (u := ⟨1418575498573, 2, [2, 2, 3, 97, 379, 3215587]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr97,pr379,pr3215587]; simp)
    (by decide +kernel)

private theorem pr1418575498577 : Nat.Prime 1418575498577 :=
  Entry.sound (known := [2, 2, 2, 2, 88660968661]) (u := ⟨1418575498577, 3, [2, 2, 2, 2, 88660968661]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr88660968661]; simp)
    (by decide +kernel)

private theorem pr1418575498579 : Nat.Prime 1418575498579 :=
  Entry.sound (known := [2, 3, 3, 7, 367, 30677209]) (u := ⟨1418575498579, 3, [2, 3, 3, 7, 367, 30677209]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr7,pr367,pr30677209]; simp)
    (by decide +kernel)

private theorem pr1418575498583 : Nat.Prime 1418575498583 :=
  Entry.sound (known := [2, 11, 43, 1231, 1218157]) (u := ⟨1418575498583, 5, [2, 11, 43, 1231, 1218157]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr11,pr43,pr1231,pr1218157]; simp)
    (by decide +kernel)

private theorem pr1418575498589 : Nat.Prime 1418575498589 :=
  Entry.sound (known := [2, 2, 17, 5119, 4075289]) (u := ⟨1418575498589, 2, [2, 2, 17, 5119, 4075289]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr17,pr5119,pr4075289]; simp)
    (by decide +kernel)

private theorem pr1418575498591 : Nat.Prime 1418575498591 :=
  Entry.sound (known := [2, 3, 5, 449, 105313697]) (u := ⟨1418575498591, 3, [2, 3, 5, 449, 105313697]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr5,pr449,pr105313697]; simp)
    (by decide +kernel)

private theorem pr1418575498597 : Nat.Prime 1418575498597 :=
  Entry.sound (known := [2, 2, 3, 3, 39404874961]) (u := ⟨1418575498597, 6, [2, 2, 3, 3, 39404874961]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr39404874961]; simp)
    (by decide +kernel)

private theorem pr1418575498601 : Nat.Prime 1418575498601 :=
  Entry.sound (known := [2, 2, 2, 5, 5, 13, 71, 131, 58661]) (u := ⟨1418575498601, 3, [2, 2, 2, 5, 5, 13, 71, 131, 58661]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr5,pr13,pr71,pr131,pr58661]; simp)
    (by decide +kernel)

private theorem pr1418575498603 : Nat.Prime 1418575498603 :=
  Entry.sound (known := [2, 3, 236429249767]) (u := ⟨1418575498603, 2, [2, 3, 236429249767]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr236429249767]; simp)
    (by decide +kernel)

private theorem pr1418575498607 : Nat.Prime 1418575498607 :=
  Entry.sound (known := [2, 7, 101326821329]) (u := ⟨1418575498607, 5, [2, 7, 101326821329]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr7,pr101326821329]; simp)
    (by decide +kernel)

private theorem pr1418575498609 : Nat.Prime 1418575498609 :=
  Entry.sound (known := [2, 2, 2, 2, 3, 531359, 55619]) (u := ⟨1418575498609, 7, [2, 2, 2, 2, 3, 531359, 55619]⟩)
    (by simp only [List.forall_mem_cons,true_and,pr2,pr3,pr55619,pr531359]; simp)
    (by decide +kernel)

/-- A list of allowed offsets covers every admissible sublist containing zero. -/
def Cover (allowed : List ℕ) : Prop :=
  ∀ s : List ℕ, 0 ∈ s → (∀ x ∈ s, x ∈ allowed) →
    (∀ q : ℕ, q.Prime → q ≤ 7 → ∃ r < q, ∀ x ∈ s, x % q ≠ r) →
    ∃ p : ℕ, p ≤ 1418575498573 ∧ p.Prime ∧ ∀ x ∈ s, (p+x).Prime

private theorem oneCover (t : List ℕ) (p : ℕ) (le : p ≤ 1418575498573) (prime : p.Prime)
    (h : ∀ x ∈ t, (p+x).Prime) : Cover t := by
  intro s _ sub _
  exact ⟨p,le,prime,fun x hx => h x (sub x hx)⟩

private theorem splitCover (t : List ℕ) (q : ℕ) (prime : q.Prime) (small : q ≤ 7)
    (next : ∀ r : ℕ, 0 < r → r < q → Cover (t.filter (fun x => x % q ≠ r))) : Cover t := by
  intro s zero sub adm
  obtain ⟨r,hr,no⟩ := adm q prime small
  have nz := no 0 zero
  simp only [Nat.zero_mod] at nz
  apply next r (by omega) hr s zero _ adm
  intro x hx
  exact List.mem_filter.mpr ⟨sub x hx, by simpa using no x hx⟩
private theorem c3 : Cover [0, 2, 12, 14, 18, 20, 24, 30, 32, 38] := by
  apply oneCover _ 25658429 (by decide) pr25658429
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr25658429
  · exact pr25658431
  · exact pr25658441
  · exact pr25658443
  · exact pr25658447
  · exact pr25658449
  · exact pr25658453
  · exact pr25658459
  · exact pr25658461
  · exact pr25658467

private theorem c4 : Cover [0, 8, 12, 14, 18, 20, 24, 32, 38] := by
  apply oneCover _ 8599914209 (by decide) pr8599914209
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr8599914209
  · exact pr8599914217
  · exact pr8599914221
  · exact pr8599914223
  · exact pr8599914227
  · exact pr8599914229
  · exact pr8599914233
  · exact pr8599914241
  · exact pr8599914247

private theorem c5 : Cover [0, 2, 8, 12, 14, 18, 20, 30, 32] := by
  apply oneCover _ 128469149 (by decide) pr128469149
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr128469149
  · exact pr128469151
  · exact pr128469157
  · exact pr128469161
  · exact pr128469163
  · exact pr128469167
  · exact pr128469169
  · exact pr128469179
  · exact pr128469181

private theorem c6 : Cover [0, 2, 8, 12, 14, 20, 24, 30, 38] := by
  apply oneCover _ 59 (by decide) pr59
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr59
  · exact pr61
  · exact pr67
  · exact pr71
  · exact pr73
  · exact pr79
  · exact pr83
  · exact pr89
  · exact pr97

private theorem c7 : Cover [0, 2, 8, 14, 18, 20, 24, 30, 32, 38] := by
  apply oneCover _ 5102510429 (by decide) pr5102510429
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr5102510429
  · exact pr5102510431
  · exact pr5102510437
  · exact pr5102510443
  · exact pr5102510447
  · exact pr5102510449
  · exact pr5102510453
  · exact pr5102510459
  · exact pr5102510461
  · exact pr5102510467

private theorem c8 : Cover [0, 2, 8, 12, 14, 18, 24, 30, 32, 38] := by
  apply oneCover _ 29 (by decide) pr29
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr29
  · exact pr31
  · exact pr37
  · exact pr41
  · exact pr43
  · exact pr47
  · exact pr53
  · exact pr59
  · exact pr61
  · exact pr67

private theorem c2 : Cover [0, 2, 8, 12, 14, 18, 20, 24, 30, 32, 38] := by
  apply splitCover _ 7 (by decide) (by decide)
  intro r pos lt
  interval_cases r
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8

private theorem c10 : Cover [0, 6, 14, 18, 20, 24, 26, 30, 38] := by
  apply oneCover _ 1170706613 (by decide) pr1170706613
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr1170706613
  · exact pr1170706619
  · exact pr1170706627
  · exact pr1170706631
  · exact pr1170706633
  · exact pr1170706637
  · exact pr1170706639
  · exact pr1170706643
  · exact pr1170706651

private theorem c11 : Cover [0, 6, 8, 14, 18, 20, 24, 26, 36, 38] := by
  apply oneCover _ 261672773 (by decide) pr261672773
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr261672773
  · exact pr261672779
  · exact pr261672781
  · exact pr261672787
  · exact pr261672791
  · exact pr261672793
  · exact pr261672797
  · exact pr261672799
  · exact pr261672809
  · exact pr261672811

private theorem c12 : Cover [0, 6, 8, 14, 18, 20, 26, 30, 36] := by
  apply oneCover _ 53 (by decide) pr53
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr53
  · exact pr59
  · exact pr61
  · exact pr67
  · exact pr71
  · exact pr73
  · exact pr79
  · exact pr83
  · exact pr89

private theorem c13 : Cover [0, 6, 8, 14, 20, 24, 26, 30, 36, 38] := by
  apply oneCover _ 5102510423 (by decide) pr5102510423
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr5102510423
  · exact pr5102510429
  · exact pr5102510431
  · exact pr5102510437
  · exact pr5102510443
  · exact pr5102510447
  · exact pr5102510449
  · exact pr5102510453
  · exact pr5102510459
  · exact pr5102510461

private theorem c14 : Cover [0, 6, 8, 14, 18, 20, 24, 30, 36, 38] := by
  apply oneCover _ 23 (by decide) pr23
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr23
  · exact pr29
  · exact pr31
  · exact pr37
  · exact pr41
  · exact pr43
  · exact pr47
  · exact pr53
  · exact pr59
  · exact pr61

private theorem c15 : Cover [0, 8, 14, 18, 24, 26, 30, 36, 38] := by
  apply oneCover _ 11201093 (by decide) pr11201093
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr11201093
  · exact pr11201101
  · exact pr11201107
  · exact pr11201111
  · exact pr11201117
  · exact pr11201119
  · exact pr11201123
  · exact pr11201129
  · exact pr11201131

private theorem c9 : Cover [0, 6, 8, 14, 18, 20, 24, 26, 30, 36, 38] := by
  apply splitCover _ 7 (by decide) (by decide)
  intro r pos lt
  interval_cases r
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15

private theorem c17 : Cover [0, 2, 6, 12, 14, 20, 24, 26, 30, 32] := by
  apply oneCover _ 9853497737 (by decide) pr9853497737
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr9853497737
  · exact pr9853497739
  · exact pr9853497743
  · exact pr9853497749
  · exact pr9853497751
  · exact pr9853497757
  · exact pr9853497761
  · exact pr9853497763
  · exact pr9853497767
  · exact pr9853497769

private theorem c18 : Cover [0, 6, 12, 14, 20, 24, 26, 32, 36] := by
  apply oneCover _ 47 (by decide) pr47
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr47
  · exact pr53
  · exact pr59
  · exact pr61
  · exact pr67
  · exact pr71
  · exact pr73
  · exact pr79
  · exact pr83

private theorem c19 : Cover [0, 2, 6, 12, 14, 20, 26, 30, 32, 36] := by
  apply oneCover _ 9138302597 (by decide) pr9138302597
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr9138302597
  · exact pr9138302599
  · exact pr9138302603
  · exact pr9138302609
  · exact pr9138302611
  · exact pr9138302617
  · exact pr9138302623
  · exact pr9138302627
  · exact pr9138302629
  · exact pr9138302633

private theorem c20 : Cover [0, 2, 6, 12, 14, 20, 24, 26, 30, 36] := by
  apply oneCover _ 17 (by decide) pr17
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr17
  · exact pr19
  · exact pr23
  · exact pr29
  · exact pr31
  · exact pr37
  · exact pr41
  · exact pr43
  · exact pr47
  · exact pr53

private theorem c21 : Cover [0, 2, 6, 14, 20, 24, 30, 32, 36] := by
  apply oneCover _ 16698887 (by decide) pr16698887
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr16698887
  · exact pr16698889
  · exact pr16698893
  · exact pr16698901
  · exact pr16698907
  · exact pr16698911
  · exact pr16698917
  · exact pr16698919
  · exact pr16698923

private theorem c22 : Cover [0, 2, 12, 14, 24, 26, 30, 32, 36] := by
  apply oneCover _ 1289917217 (by decide) pr1289917217
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr1289917217
  · exact pr1289917219
  · exact pr1289917229
  · exact pr1289917231
  · exact pr1289917241
  · exact pr1289917243
  · exact pr1289917247
  · exact pr1289917249
  · exact pr1289917253

private theorem c16 : Cover [0, 2, 6, 12, 14, 20, 24, 26, 30, 32, 36] := by
  apply splitCover _ 7 (by decide) (by decide)
  intro r pos lt
  interval_cases r
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22

private theorem c24 : Cover [0, 2, 6, 12, 18, 20, 26, 30, 32, 38] := by
  apply oneCover _ 41 (by decide) pr41
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr41
  · exact pr43
  · exact pr47
  · exact pr53
  · exact pr59
  · exact pr61
  · exact pr67
  · exact pr71
  · exact pr73
  · exact pr79

private theorem c25 : Cover [0, 6, 8, 12, 18, 20, 26, 32, 36, 38] := by
  apply oneCover _ 24875620691 (by decide) pr24875620691
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr24875620691
  · exact pr24875620697
  · exact pr24875620699
  · exact pr24875620703
  · exact pr24875620709
  · exact pr24875620711
  · exact pr24875620717
  · exact pr24875620723
  · exact pr24875620727
  · exact pr24875620729

private theorem c26 : Cover [0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36] := by
  apply oneCover _ 11 (by decide) pr11
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr11
  · exact pr13
  · exact pr17
  · exact pr19
  · exact pr23
  · exact pr29
  · exact pr31
  · exact pr37
  · exact pr41
  · exact pr43
  · exact pr47

private theorem c27 : Cover [0, 2, 6, 8, 12, 20, 26, 30, 36, 38] := by
  apply oneCover _ 2981798711 (by decide) pr2981798711
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr2981798711
  · exact pr2981798713
  · exact pr2981798717
  · exact pr2981798719
  · exact pr2981798723
  · exact pr2981798731
  · exact pr2981798737
  · exact pr2981798741
  · exact pr2981798747
  · exact pr2981798749

private theorem c28 : Cover [0, 2, 6, 8, 18, 20, 30, 32, 36, 38] := by
  apply oneCover _ 39713433671 (by decide) pr39713433671
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr39713433671
  · exact pr39713433673
  · exact pr39713433677
  · exact pr39713433679
  · exact pr39713433689
  · exact pr39713433691
  · exact pr39713433701
  · exact pr39713433703
  · exact pr39713433707
  · exact pr39713433709

private theorem c29 : Cover [0, 2, 8, 12, 18, 26, 30, 32, 36, 38] := by
  apply oneCover _ 71 (by decide) pr71
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr71
  · exact pr73
  · exact pr79
  · exact pr83
  · exact pr89
  · exact pr97
  · exact pr101
  · exact pr103
  · exact pr107
  · exact pr109

private theorem c23 : Cover [0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 38] := by
  apply splitCover _ 7 (by decide) (by decide)
  intro r pos lt
  interval_cases r
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29

private theorem c1 : Cover [0, 2, 6, 8, 12, 14, 18, 20, 24, 26, 30, 32, 36, 38] := by
  apply splitCover _ 5 (by decide) (by decide)
  intro r pos lt
  interval_cases r
  · exact c2
  · exact c9
  · exact c16
  · exact c23

private theorem c32 : Cover [0, 4, 10, 12, 18, 24, 28, 30, 34, 40] := by
  apply oneCover _ 551050429 (by decide) pr551050429
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr551050429
  · exact pr551050433
  · exact pr551050439
  · exact pr551050441
  · exact pr551050447
  · exact pr551050453
  · exact pr551050457
  · exact pr551050459
  · exact pr551050463
  · exact pr551050469

private theorem c33 : Cover [0, 4, 10, 12, 18, 22, 24, 28, 34, 40] := by
  apply oneCover _ 19 (by decide) pr19
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr19
  · exact pr23
  · exact pr29
  · exact pr31
  · exact pr37
  · exact pr41
  · exact pr43
  · exact pr47
  · exact pr53
  · exact pr59

private theorem c34 : Cover [0, 4, 12, 18, 22, 28, 30, 34, 40] := by
  apply oneCover _ 67496419 (by decide) pr67496419
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr67496419
  · exact pr67496423
  · exact pr67496431
  · exact pr67496437
  · exact pr67496441
  · exact pr67496447
  · exact pr67496449
  · exact pr67496453
  · exact pr67496459

private theorem c35 : Cover [0, 10, 12, 22, 24, 28, 30, 34, 40] := by
  apply oneCover _ 25658419 (by decide) pr25658419
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr25658419
  · exact pr25658429
  · exact pr25658431
  · exact pr25658441
  · exact pr25658443
  · exact pr25658447
  · exact pr25658449
  · exact pr25658453
  · exact pr25658459

private theorem c36 : Cover [0, 4, 10, 18, 22, 24, 28, 30, 34] := by
  apply oneCover _ 79 (by decide) pr79
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr79
  · exact pr83
  · exact pr89
  · exact pr97
  · exact pr101
  · exact pr103
  · exact pr107
  · exact pr109
  · exact pr113

private theorem c37 : Cover [0, 4, 10, 12, 18, 22, 24, 28, 30, 40] := by
  apply oneCover _ 964669609 (by decide) pr964669609
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr964669609
  · exact pr964669613
  · exact pr964669619
  · exact pr964669621
  · exact pr964669627
  · exact pr964669631
  · exact pr964669633
  · exact pr964669637
  · exact pr964669639
  · exact pr964669649

private theorem c31 : Cover [0, 4, 10, 12, 18, 22, 24, 28, 30, 34, 40] := by
  apply splitCover _ 7 (by decide) (by decide)
  intro r pos lt
  interval_cases r
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  · exact c37

private theorem c39 : Cover [0, 4, 6, 10, 16, 18, 24, 28, 30, 34, 40] := by
  apply oneCover _ 13 (by decide) pr13
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr13
  · exact pr17
  · exact pr19
  · exact pr23
  · exact pr29
  · exact pr31
  · exact pr37
  · exact pr41
  · exact pr43
  · exact pr47
  · exact pr53

private theorem c40 : Cover [0, 4, 6, 10, 18, 24, 28, 34, 36, 40] := by
  apply oneCover _ 16698883 (by decide) pr16698883
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr16698883
  · exact pr16698887
  · exact pr16698889
  · exact pr16698893
  · exact pr16698901
  · exact pr16698907
  · exact pr16698911
  · exact pr16698917
  · exact pr16698919
  · exact pr16698923

private theorem c41 : Cover [0, 4, 6, 16, 18, 28, 30, 34, 36, 40] := by
  apply oneCover _ 1972797103 (by decide) pr1972797103
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr1972797103
  · exact pr1972797107
  · exact pr1972797109
  · exact pr1972797119
  · exact pr1972797121
  · exact pr1972797131
  · exact pr1972797133
  · exact pr1972797137
  · exact pr1972797139
  · exact pr1972797143

private theorem c42 : Cover [0, 6, 10, 16, 24, 28, 30, 34, 36, 40] := by
  apply oneCover _ 73 (by decide) pr73
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr73
  · exact pr79
  · exact pr83
  · exact pr89
  · exact pr97
  · exact pr101
  · exact pr103
  · exact pr107
  · exact pr109
  · exact pr113

private theorem c43 : Cover [0, 4, 6, 10, 16, 18, 24, 28, 30, 34, 36] := by
  apply oneCover _ 1418575498573 (by decide) pr1418575498573
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr1418575498573
  · exact pr1418575498577
  · exact pr1418575498579
  · exact pr1418575498583
  · exact pr1418575498589
  · exact pr1418575498591
  · exact pr1418575498597
  · exact pr1418575498601
  · exact pr1418575498603
  · exact pr1418575498607
  · exact pr1418575498609

private theorem c44 : Cover [0, 4, 10, 16, 18, 24, 28, 30, 36, 40] := by
  apply oneCover _ 43 (by decide) pr43
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr43
  · exact pr47
  · exact pr53
  · exact pr59
  · exact pr61
  · exact pr67
  · exact pr71
  · exact pr73
  · exact pr79
  · exact pr83

private theorem c38 : Cover [0, 4, 6, 10, 16, 18, 24, 28, 30, 34, 36, 40] := by
  apply splitCover _ 7 (by decide) (by decide)
  intro r pos lt
  interval_cases r
  · exact c39
  · exact c40
  · exact c41
  · exact c42
  · exact c43
  · exact c44

private theorem c45 : Cover [0, 4, 6, 10, 12, 16, 22, 24, 30, 34, 36, 40] := by
  apply oneCover _ 7 (by decide) pr7
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr7
  · exact pr11
  · exact pr13
  · exact pr17
  · exact pr19
  · exact pr23
  · exact pr29
  · exact pr31
  · exact pr37
  · exact pr41
  · exact pr43
  · exact pr47

private theorem c47 : Cover [0, 6, 10, 12, 16, 18, 28, 30, 40] := by
  apply oneCover _ 81151111 (by decide) pr81151111
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr81151111
  · exact pr81151117
  · exact pr81151121
  · exact pr81151123
  · exact pr81151127
  · exact pr81151129
  · exact pr81151139
  · exact pr81151141
  · exact pr81151151

private theorem c48 : Cover [0, 6, 10, 12, 18, 22, 28, 36, 40] := by
  apply oneCover _ 61 (by decide) pr61
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr61
  · exact pr67
  · exact pr71
  · exact pr73
  · exact pr79
  · exact pr83
  · exact pr89
  · exact pr97
  · exact pr101

private theorem c49 : Cover [0, 6, 12, 16, 18, 22, 28, 30, 36, 40] := by
  apply oneCover _ 1634175211 (by decide) pr1634175211
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr1634175211
  · exact pr1634175217
  · exact pr1634175223
  · exact pr1634175227
  · exact pr1634175229
  · exact pr1634175233
  · exact pr1634175239
  · exact pr1634175241
  · exact pr1634175247
  · exact pr1634175251

private theorem c50 : Cover [0, 6, 10, 12, 16, 22, 28, 30, 36, 40] := by
  apply oneCover _ 31 (by decide) pr31
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr31
  · exact pr37
  · exact pr41
  · exact pr43
  · exact pr47
  · exact pr53
  · exact pr59
  · exact pr61
  · exact pr67
  · exact pr71

private theorem c51 : Cover [0, 6, 10, 16, 18, 22, 28, 30, 36] := by
  apply oneCover _ 7133821 (by decide) pr7133821
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr7133821
  · exact pr7133827
  · exact pr7133831
  · exact pr7133837
  · exact pr7133839
  · exact pr7133843
  · exact pr7133849
  · exact pr7133851
  · exact pr7133857

private theorem c52 : Cover [0, 10, 12, 16, 18, 22, 28, 30, 36, 40] := by
  apply oneCover _ 910935901 (by decide) pr910935901
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pr910935901
  · exact pr910935911
  · exact pr910935913
  · exact pr910935917
  · exact pr910935919
  · exact pr910935923
  · exact pr910935929
  · exact pr910935931
  · exact pr910935937
  · exact pr910935941

private theorem c46 : Cover [0, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40] := by
  apply splitCover _ 7 (by decide) (by decide)
  intro r pos lt
  interval_cases r
  · exact c47
  · exact c48
  · exact c49
  · exact c50
  · exact c51
  · exact c52

private theorem c30 : Cover [0, 4, 6, 10, 12, 16, 18, 22, 24, 28, 30, 34, 36, 40] := by
  apply splitCover _ 5 (by decide) (by decide)
  intro r pos lt
  interval_cases r
  · exact c31
  · exact c38
  · exact c45
  · exact c46

private theorem c0 : Cover [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40] := by
  apply splitCover _ 3 (by decide) (by decide)
  intro r pos lt
  interval_cases r
  · exact c1
  · exact c30
private theorem initial : Cover (List.range 41) := by
  apply splitCover _ 2 (by decide) (by decide)
  intro r pos lt
  have e : r=1 := by omega
  subst r
  exact c0

end TupleCover

theorem OMA.solution : OMA.R_oeis_a387385_R1.H1 := by
  intro s zero size adm
  apply TupleCover.initial s zero _ adm
  intro x hx
  apply List.mem_range.mpr
  have := size x hx
  omega
