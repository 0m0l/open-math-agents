import OMAReductions.R_OeisA110835_conjecture_R1_H2_R1_H1_R1_H2_R1

-- The gcd test rules out every possible small prime factor at once.
private def primeOK (b p : ℕ) : Bool :=
  decide (1 < p ∧ p ≤ b^2 ∧ Nat.gcd p (Nat.factorial b) = 1)

private theorem primeOK_sound {b p : ℕ} (h : primeOK b p = true) : p.Prime := by
  obtain ⟨hp, hb, hg⟩ := of_decide_eq_true h
  have hm : b < p.minFac := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hg
  by_contra hn
  have hf := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  nlinarith

private abbrev Row (n : ℕ) : Prop :=
  (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n * n) ∧ (∃ p : ℕ, p.Prime ∧ n * n < p ∧ p < n * (n + 1))

private def entry (n d : ℕ) : Bool :=
  decide (0 < d/1024 ∧ d/1024 < n ∧ 0 < d%1024 ∧ d%1024 < n) &&
    primeOK 501 (n^2-d/1024) && primeOK 501 (n^2+d%1024)

private theorem entry_sound (n d : ℕ) (h : entry n d = true) : Row n := by
  simp only [entry, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hu, hu', hv, hv'⟩, hp⟩, hq⟩ := h
  have he : n*(n-1) + n = n^2 := by rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (Nat.le_mul_self _), pow_two]
  unfold Row
  rw [← pow_two n]
  refine ⟨⟨_, primeOK_sound hp, by omega, by omega⟩, ⟨_, primeOK_sound hq, by omega, ?_⟩⟩
  nlinarith

private def checkRows : ℕ → List ℕ → Bool
  | _, [] => true
  | a, x :: xs => entry a x && checkRows (a + 1) xs

private theorem checked {n a : ℕ} (xs : List ℕ)
    (hs : checkRows a xs = true) (lo : a ≤ n) (hi : n < a + xs.length) : Row n := by
  induction xs generalizing a with
  | nil => simp at hi; omega
  | cons x xs ih =>
    rw [checkRows, Bool.and_eq_true] at hs
    rw [List.length_cons] at hi
    by_cases e : n = a
    · subst n
      exact entry_sound a x hs.1
    · exact ih hs.2 (by omega) (by omega)

private def data201 : List ℕ :=
  [14358,3081,6148,5121,2066,3073,8196,3079,12298,11265,2058,5129,8200,17429,6148,7175,2052,3075,10242,3079,18438,5133,
   2058,17409,26626,5153,8202,7175,8204,11265,2064,5127,2052,5131,6148,5121,2050,11279,2058,7169,8210,15363,20482,23555,
   8196,7173,2066,11267,10242,3073,12316,5137,2052,3109,14338,15361,2066,11269,2070,11265,8212,5135,6166,5121,2052,3085,
   2052,3085,8198,7169,8204,11279,2050,35843,6148,13343,12292,5127,2056,33793,20496,31751,12306,5121,2056,23555,8196,5139,
   24592,11285,8202,5153,2052,13317,12300,3079,32770,3075,2060,11265]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part201 (n : ℕ) (lo : 201 ≤ n) (hi : n ≤ 300) : Row n :=
  checked data201 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data301 : List ℕ :=
  [2064,5145,2050,3075,24598,7169,20484,15369,2050,3109,18442,17431,2052,23553,2056,17411,6148,5137,12298,3079,34818,3075,
   2066,5131,6168,3073,8200,3087,8198,7175,14342,3081,8202,17429,2060,19461,2070,15375,8212,3073,2060,5125,6154,39943,
   53250,15367,8196,23571,12330,3073,10242,17415,8216,5133,2054,3075,2052,5129,2070,7175,14352,3087,10242,5123,12304,7175,
   6154,15363,22530,3115,2060,11269,6148,5127,8194,5141,6166,11277,12298,17415,22544,21511,6156,5121,18436,5121,2050,11271,
   18448,7179,2064,15385,10250,5135,6160,17409,30738,11267,2056,21505]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part301 (n : ℕ) (lo : 301 ≤ n) (hi : n ≤ 400) : Row n :=
  checked data301 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

private def data401 : List ℕ :=
  [12294,5127,18436,5127,2062,5121,32772,7175,12316,11273,8208,11271,12298,13317,2066,3075,22530,3085,18444,11265,2064,15367,
   8194,27651,2052,17431,20484,17415,2050,21505,8198,5125,12306,5123,2052,3073,49162,7185,24592,3073,2050,5145,2070,13313,
   8198,15373,2050,5129,2058,7187,8208,3079,8194,33799,8196,5125,6172,21507,10268,3091,14372,37893,6148,17409,8200,35841,
   2066,5127,2058,3073,10248,5123,18450,7169,6148,5145,10242,5145,8210,7199,2054,17417,10244,17411,14342,29707,6148,3079,
   2064,11265,2060,5125,18456,3079,2052,5121,2070,5137,14352,11271]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem part401 (n : ℕ) (lo : 401 ≤ n) (hi : n ≤ 500) : Row n :=
  checked data401 (by decide +kernel) lo (hi.trans_lt (by decide +kernel))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem interval (n : ℕ) (lo : 201 ≤ n) (hi : n ≤ 500) : Row n := by
  by_cases h201 : n ≤ 300
  · exact part201 n (by omega) h201
  by_cases h301 : n ≤ 400
  · exact part301 n (by omega) h301
  exact part401 n (by omega) hi

theorem OMA.solution : OMA.R_OeisA110835_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hl hh
  exact interval n (by omega) hh
