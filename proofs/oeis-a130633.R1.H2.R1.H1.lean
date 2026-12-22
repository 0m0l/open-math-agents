import OMAReductions.R_oeis_a130633_R1_H2_R1

-- Credit: @AlanCostanza
-- Uses Air-crypto's negative Pell characterization from the parent reduction.
-- AI assistance: ChatGPT assisted with the modular sieve and Lean formalization.

namespace A130633Proof


def ds2 (x : ℕ) : ℕ :=
  x % 10 + x / 10 % 10

def ds4 (x : ℕ) : ℕ :=
  ds2 x + x / 100 % 10 + x / 1000 % 10

def ds5 (x : ℕ) : ℕ :=
  ds4 x + x / 10000 % 10

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cycle600 :
    Nat.fastFib 600 % 999900 = 0 ∧
    Nat.fastFib 601 % 999900 = 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem firstSieve : ∀ i : Fin 6, ∀ j : Fin 100,
    let n := 100 * i.val + j.val
    let f := Nat.fastFib n
    let s := ds4 (f % 9999)
    n % 2 = 1 → f % 100 % 4 ≠ 0 →
      (s = 4 ∨ s = 5) → ds2 (f % 100) < s →
      s = 5 ∧ (n = 101 ∨ n = 499) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem secondSieve : ∀ k : Fin 9,
    ds5 (Nat.fastFib (600 * k.val + 101) % 99999) ≠ 5 ∧
    ds5 (Nat.fastFib (600 * k.val + 499) % 99999) ≠ 5 := by
  decide +kernel

theorem fibModShift {m p : ℕ}
    (h0 : Nat.fib p % m = 0)
    (h1 : Nat.fib (p + 1) % m = 1 % m)
    (n : ℕ) : Nat.fib (p + n) % m = Nat.fib n % m := by
  have aux (k : ℕ) :
      Nat.fib (p + k) % m = Nat.fib k % m ∧
      Nat.fib (p + k + 1) % m = Nat.fib (k + 1) % m := by
    induction k with
    | zero =>
        simpa using And.intro h0 h1
    | succ k ih =>
        change Nat.fib (p + (k + 1)) % m = Nat.fib (k + 1) % m ∧
          Nat.fib (p + (k + 1) + 1) % m = Nat.fib (k + 1 + 1) % m
        constructor
        · simpa only [Nat.add_assoc] using ih.2
        · rw [show p + (k + 1) + 1 = (p + k) + 2 by omega,
              show k + 1 + 1 = k + 2 by omega,
              Nat.fib_add_two (n := p + k), Nat.fib_add_two (n := k)]
          simpa only [← Nat.add_mod] using
            (congrArg₂ (fun a b : ℕ => (a + b) % m) ih.1 ih.2)
  exact (aux n).1

theorem fibModReduce {m p : ℕ} (hp : 0 < p)
    (h0 : Nat.fib p % m = 0)
    (h1 : Nat.fib (p + 1) % m = 1 % m)
    (n : ℕ) : Nat.fib n % m = Nat.fib (n % p) % m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n < p
      · rw [Nat.mod_eq_of_lt hn]
      · have he : p + (n - p) = n := by omega
        have hr : (n - p) % p = n % p := by
          calc
            (n - p) % p = (p + (n - p)) % p := by
              rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
            _ = n % p := by rw [he]
        calc
          Nat.fib n % m = Nat.fib (p + (n - p)) % m := by rw [he]
          _ = Nat.fib (n - p) % m := fibModShift h0 h1 (n - p)
          _ = Nat.fib ((n - p) % p) % m := ih (n - p) (by omega)
          _ = Nat.fib (n % p) % m := by rw [hr]

def sparseSum : List ℕ → ℕ
  | [] => 0
  | k :: es => 10 ^ k + sparseSum es

theorem sparseSum_eq_map (es : List ℕ) :
    sparseSum es = (es.map (fun k => (10 : ℕ) ^ k)).sum := by
  induction es with
  | nil => rfl
  | cons k es ih => simp [sparseSum, ih]

-- Count terms at the units place and lower the positive exponents.
def peel : List ℕ → ℕ × List ℕ
  | [] => (0, [])
  | 0 :: es => ((peel es).1 + 1, (peel es).2)
  | (k + 1) :: es => ((peel es).1, k :: (peel es).2)

theorem peelLength (es : List ℕ) :
    (peel es).1 + (peel es).2.length = es.length := by
  induction es with
  | nil => rfl
  | cons k es ih =>
      cases k <;> simp only [peel, List.length_cons] <;> omega

theorem peelMember (es : List ℕ) {j : ℕ} (hj : j ∈ (peel es).2) :
    j + 1 ∈ es := by
  induction es with
  | nil => simpa [peel] using hj
  | cons k es ih =>
      cases k with
      | zero =>
          exact List.mem_cons_of_mem _ (ih hj)
      | succ k =>
          change j ∈ k :: (peel es).2 at hj
          rcases List.mem_cons.mp hj with hk | hk
          · subst j
            simp
          · exact List.mem_cons_of_mem _ (ih hk)

theorem peelValue (es : List ℕ) :
    sparseSum es = (peel es).1 + 10 * sparseSum (peel es).2 := by
  induction es with
  | nil => rfl
  | cons k es ih =>
      cases k <;> simp only [sparseSum, peel, pow_zero, pow_succ'] <;> omega

theorem peelDivMod (es : List ℕ) (hl : es.length ≤ 5) :
    sparseSum es % 10 = (peel es).1 ∧
    sparseSum es / 10 = sparseSum (peel es).2 := by
  have hlen := peelLength es
  have hval := peelValue es
  omega

def digitWidth : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w + 1, x => x % 10 + digitWidth w (x / 10)

theorem digitWidthBound (w : ℕ) (es : List ℕ) (hl : es.length ≤ 5) :
    digitWidth w (sparseSum es) ≤ es.length ∧
    (digitWidth w (sparseSum es) = es.length → sparseSum es < 10 ^ w) := by
  induction w generalizing es with
  | zero =>
      cases es <;> simp [digitWidth, sparseSum]
  | succ w ih =>
      have hlen := peelLength es
      have hval := peelValue es
      have hd := peelDivMod es hl
      have hi := ih (peel es).2 (by omega)
      change (sparseSum es % 10 + digitWidth w (sparseSum es / 10) ≤ es.length) ∧
        (sparseSum es % 10 + digitWidth w (sparseSum es / 10) = es.length →
          sparseSum es < 10 ^ (w + 1))
      rw [hd.1, hd.2]
      refine ⟨by omega, ?_⟩
      intro he
      have hb := hi.2 (by omega)
      rw [pow_succ]
      omega

theorem digitWidthExact (w : ℕ) (es : List ℕ) (hl : es.length ≤ 5)
    (hb : ∀ k ∈ es, k < w) : digitWidth w (sparseSum es) = es.length := by
  induction w generalizing es with
  | zero =>
      cases es with
      | nil => rfl
      | cons k es => exact (Nat.not_lt_zero k (hb k (by simp))).elim
  | succ w ih =>
      have hlen := peelLength es
      have hd := peelDivMod es hl
      have hi := ih (peel es).2 (by omega) (by
        intro j hj
        have hj' := hb (j + 1) (peelMember es hj)
        omega)
      change sparseSum es % 10 + digitWidth w (sparseSum es / 10) = es.length
      rw [hd.1, hd.2, hi]
      exact hlen

theorem sparseFoldMod (w m : ℕ) (hw : Nat.ModEq m (10 ^ w) 1)
    (es : List ℕ) :
    Nat.ModEq m (sparseSum es) (sparseSum (es.map (fun k => k % w))) := by
  induction es with
  | nil => rfl
  | cons k es ih =>
      have hp : Nat.ModEq m (10 ^ k) (10 ^ (k % w)) := by
        have he : (10 : ℕ) ^ k = 10 ^ (k % w) * (10 ^ w) ^ (k / w) := by
          rw [← pow_mul, ← pow_add, Nat.mod_add_div]
        rw [he]
        have hr : Nat.ModEq m (10 ^ (k % w)) (10 ^ (k % w)) := Nat.ModEq.refl _
        simpa only [one_pow, mul_one] using hr.mul (Nat.ModEq.pow (k / w) hw)
      exact hp.add ih

theorem digitFold (w : ℕ) (hw : 0 < w) (es : List ℕ) (hl : es.length ≤ 5)
    (hm : Nat.ModEq (10 ^ w - 1) (10 ^ w) 1)
    (hfull : 5 < digitWidth w (10 ^ w - 1)) :
    digitWidth w (sparseSum es % (10 ^ w - 1)) = es.length := by
  let folded := es.map (fun k => k % w)
  have hlen : folded.length = es.length := List.length_map ..
  have hb : ∀ k ∈ folded, k < w := by
    intro k hk
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hk
    exact Nat.mod_lt j hw
  have hd := digitWidthExact w folded (by omega) hb
  rw [hlen] at hd
  have hlt := (digitWidthBound w folded (by omega)).2 (hd.trans hlen.symm)
  have hlt' : sparseSum folded < 10 ^ w - 1 := by
    by_contra! hc
    have he : sparseSum folded = 10 ^ w - 1 := by omega
    rw [he] at hd
    omega
  have hmod := sparseFoldMod w (10 ^ w - 1) hm es
  change sparseSum es % (10 ^ w - 1) = sparseSum folded % (10 ^ w - 1) at hmod
  rw [Nat.mod_eq_of_lt hlt'] at hmod
  rw [hmod]
  exact hd

theorem twoDigitSuffix (x : ℕ) :
    (x % 100) % 10 + (x % 100) / 10 % 10 = digitWidth 2 x := by
  simp only [digitWidth, add_zero]
  omega

theorem fold4 (es : List ℕ) (hl : es.length ≤ 5) :
    digitWidth 4 (sparseSum es % 9999) = es.length :=
  digitFold 4 (by decide) es hl (by decide) (by decide)

theorem fold5 (es : List ℕ) (hl : es.length ≤ 5) :
    digitWidth 5 (sparseSum es % 99999) = es.length :=
  digitFold 5 (by decide) es hl (by decide) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem cycle5400 :
    Nat.fastFib 5400 % 9999900 = 0 ∧
    Nat.fastFib 5401 % 9999900 = 1 := by
  decide +kernel

theorem width4 (x : ℕ) : digitWidth 4 x = ds4 x := by
  norm_num [digitWidth, ds4, ds2, Nat.div_div_eq_div_mul] <;> omega

theorem width5 (x : ℕ) : digitWidth 5 x = ds5 x := by
  norm_num [digitWidth, ds5, ds4, ds2, Nat.div_div_eq_div_mul] <;> omega

theorem reduceMod {a b m d : ℕ} (hd : d ∣ m)
    (h : a % m = b % m) : a % d = b % d := by
  simpa only [Nat.mod_mod_of_dvd _ hd] using congrArg (fun x : ℕ => x % d) h

theorem suffixImpossible (n s : ℕ)
    (hn : n % 2 = 1) (h4 : Nat.fib n % 100 % 4 ≠ 0)
    (hs : s = 4 ∨ s = 5)
    (hd4 : ds4 (Nat.fib n % 9999) = s)
    (hd5 : ds5 (Nat.fib n % 99999) = s)
    (hlt : ds2 (Nat.fib n % 100) < s) : False := by
  let r := n % 600
  have hr : r < 600 := Nat.mod_lt n (by decide)
  have h600 : Nat.fib n % 999900 = Nat.fib r % 999900 :=
    fibModReduce (p := 600) (by decide)
      (by simpa only [Nat.fib_eq_fastFib] using cycle600.1)
      (by simpa only [Nat.fib_eq_fastFib] using cycle600.2) n
  have hm100 : Nat.fib n % 100 = Nat.fib r % 100 :=
    reduceMod (by decide : 100 ∣ 999900) h600
  have hm9999 : Nat.fib n % 9999 = Nat.fib r % 9999 :=
    reduceMod (by decide : 9999 ∣ 999900) h600
  have hrOdd : r % 2 = 1 := by
    change (n % 600) % 2 = 1
    rw [Nat.mod_mod_of_dvd n (by decide : 2 ∣ 600), hn]
  let i : Fin 6 := ⟨r / 100, by omega⟩
  let j : Fin 100 := ⟨r % 100, Nat.mod_lt r (by decide)⟩
  have hij : 100 * i.val + j.val = r := by
    change 100 * (r / 100) + r % 100 = r
    omega
  have hfirst := firstSieve i j
  dsimp only at hfirst
  rw [hij, ← Nat.fib_eq_fastFib, ← hm100, ← hm9999, hd4] at hfirst
  obtain ⟨hs5, hcases⟩ := hfirst hrOdd h4 hs hlt
  let t := n % 5400
  have ht : t < 5400 := Nat.mod_lt n (by decide)
  have ht600 : t % 600 = r := Nat.mod_mod_of_dvd n (by decide : 600 ∣ 5400)
  have h5400 : Nat.fib n % 9999900 = Nat.fib t % 9999900 :=
    fibModReduce (p := 5400) (by decide)
      (by simpa only [Nat.fib_eq_fastFib] using cycle5400.1)
      (by simpa only [Nat.fib_eq_fastFib] using cycle5400.2) n
  have hm99999 : Nat.fib n % 99999 = Nat.fib t % 99999 :=
    reduceMod (by decide : 99999 ∣ 9999900) h5400
  let k : Fin 9 := ⟨t / 600, by omega⟩
  have htform : 600 * k.val + r = t := by
    change 600 * (t / 600) + r = t
    omega
  rcases hcases with h101 | h499
  · have h := (secondSieve k).1
    have he : 600 * k.val + 101 = t := by rw [← h101, htform]
    rw [he, ← Nat.fib_eq_fastFib, ← hm99999, hd5, hs5] at h
    exact h rfl
  · have h := (secondSieve k).2
    have he : 600 * k.val + 499 = t := by rw [← h499, htform]
    rw [he, ← Nat.fib_eq_fastFib, ← hm99999, hd5, hs5] at h
    exact h rfl

end A130633Proof

open A130633Proof in
theorem OMA.solution : OMA.R_oeis_a130633_R1_H2_R1.H1 := by
  change ∀ es : List ℕ, es.length ∈ ([4, 5] : List ℕ) →
    let x := (es.map (fun k => (10 : ℕ) ^ k)).sum
    10 ^ 20 ≤ x → ¬ 4 ∣ x → (0 ∉ es → 61 ∣ x) →
      (∃ i ∈ es, ∃ j ∈ es, i ≠ j) →
      ∀ y : ℤ, y ^ 2 ≠ 5 * (x : ℤ) ^ 2 - 4
  intro es hmem
  dsimp only
  simp only [← sparseSum_eq_map]
  intro hbig hfour _ _ y he
  have hs : es.length = 4 ∨ es.length = 5 := by
    simpa using hmem
  have hlen : es.length ≤ 5 := by omega
  have hxpos : 0 < sparseSum es := by
    exact lt_of_lt_of_le (by decide : 0 < (10 : ℕ) ^ 20) hbig
  have hpell : |y| ^ 2 - 5 * (sparseSum es : ℤ) ^ 2 = -4 := by
    rw [sq_abs]
    linarith only [he]
  obtain ⟨n, hn, hxn, _⟩ :=
    OMA.R_oeis_a130633_R1_H2_R1.negative_pell_fib
      (sparseSum es) hxpos |y| (abs_nonneg y) hpell
  have hn' : n % 2 = 1 := Nat.odd_iff.mp hn
  have h4 : Nat.fib n % 100 % 4 ≠ 0 := by
    intro hz
    apply hfour
    apply Nat.dvd_of_mod_eq_zero
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 100), ← hxn] using hz
  have hd4 : ds4 (Nat.fib n % 9999) = es.length := by
    rw [← hxn, ← width4]
    exact fold4 es hlen
  have hd5 : ds5 (Nat.fib n % 99999) = es.length := by
    rw [← hxn, ← width5]
    exact fold5 es hlen
  have htail : ds2 (Nat.fib n % 100) = digitWidth 2 (sparseSum es) := by
    simpa only [ds2, hxn] using twoDigitSuffix (sparseSum es)
  have hbound := digitWidthBound 2 es hlen
  have hexact : ds2 (Nat.fib n % 100) = es.length := by
    by_contra hne
    have hlt : ds2 (Nat.fib n % 100) < es.length := by
      have hle := hbound.1
      omega
    exact suffixImpossible n es.length hn' h4 hs hd4 hd5 hlt
  have hsmall := hbound.2 (htail.symm.trans hexact)
  norm_num at hbig hsmall <;> omega
