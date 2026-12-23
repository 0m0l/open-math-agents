import OMAReductions.R_oeis_a093504_R1

-- Step oeis-a093504.R1.H1: hypothesis H1 of reduction oeis-a093504.R1
-- Credit: @goldjoshua81-dev
-- H1 := ∀ x, (∃ k ≤ 500, b k = x ∧ Successive (b k) (b (k + 1))) ↔ x ∈ {2, 3, 23, 113}
-- Proof: a computable copy bc of b (next-prime search with an exact one-gcd prime test, 400!) agrees with b for
-- k ≤ 501; the kernel (decide +kernel) walks k ≤ 501 and checks, at each k, that the next prime after b k equals
-- b (k + 1) exactly when b k ∈ {2, 3, 23, 113} (k = 0, 1, 5, 13), and is a prime strictly between otherwise.

namespace OMA.P093504

theorem prime_of_gcd {q B : ℕ} (h2 : 2 ≤ q) (hB : q < (B + 1) * (B + 1))
    (hg : Nat.gcd q B.factorial = 1) : q.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h2, fun m hm hle hd => ?_⟩
  have hs : q.sqrt ≤ B := Nat.le_of_lt_succ (Nat.sqrt_lt.mpr hB)
  have h1 : m ∣ B.factorial := Nat.dvd_factorial (by omega) (le_trans hle hs)
  have h3 := Nat.dvd_gcd hd h1
  rw [hg] at h3
  have := Nat.le_of_dvd one_pos h3
  omega

theorem gcd_of_prime {q B : ℕ} (hq : q.Prime) (hB : B < q) : Nat.gcd q B.factorial = 1 :=
  (Nat.Prime.coprime_iff_not_dvd hq).2 (fun h => by rw [hq.dvd_factorial] at h; omega)

/-- 255! -/
def F1 : ℕ := 0xff578f57c15bb743beaa77d27637e02b598dffa9aebd15889187fe6eb3bdca516c3fa1a52eabef31f33b4b8c2e5b5524f1aa4f3329393912f40dbbe23d7f39723e0be05b6696b11f8eea0abe365a11d9f2735ac7e5b4e015ab19b35b84893685b37a9a0a62a566d6571d7e00d4241687f5c804f37cde9bf311c0781f51cc007c5a01a94f6cfcecea640b8e9ab7bd43e73e5df5d0e1eeb4d9b6cc44be67b7cad80808b17869561b579ffe0bbdeca5c83139e4580000000000000000000000000000000000000000000000000000000000000
/-- 400! -/
def F2 : ℕ := 0x452ff5d8055b65c06cf2399a45d6cc533c3322259cbd4287cef830d3fafbc96eeb8597225a30545b12d03a0ea5e76362702a3cab0dba4c321a7b6c12442a8611ce0c7836b6731f940f7784f4a3c6f29f45028a244567143fcaae8736bd7abc50d67ec86b5e4b862f61d9c7204e96bf8b87e608b34c065aa4bd51b648d5fc31579e782d471d9c3dd54f8bdea18a720ec669c06208d4e8b89cbb9c838955e3eebdffe539a539215f38ceee4dde4edc6c253258e0f544a5546836ccdc597a60f32143a3a62a58c5621d2095fe3eb945af159110ca9ab3894bbb0757e7a6cd24130a36d6fbfe3589a8251a0f1e415b676719a46078ac80dda110ef138830ecabfe7b44c1c632c1db6914e2922a7749988b742fd50b618b4a319d44e446fd08bf981c524950b7ae1fce5208ba1babbb801e17e15f8f0f8ba51ca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem hF1 : Nat.factorial 255 = F1 := by decide +kernel
theorem hF2 : Nat.factorial 400 = F2 := by decide +kernel

/-- Primality by one gcd: exact below 65536; above, sound for q < (400+1)². -/
def isPrB (q : ℕ) : Bool :=
  if q < 256 then decide (2 ≤ q) && Nat.beq (Nat.gcd q (Nat.factorial (q - 1))) 1
  else if q < 65536 then Nat.beq (Nat.gcd q F1) 1
  else Nat.blt q (401 * 401) && Nat.beq (Nat.gcd q F2) 1

theorem isPrB_sound {q : ℕ} (h : isPrB q = true) : q.Prime := by
  unfold isPrB at h
  split at h
  · rename_i hq
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h
    exact prime_of_gcd (B := q - 1) h.1 (by
      have : q - 1 + 1 = q := by omega
      rw [this]; nlinarith) h.2
  · split at h
    · rename_i hq1 hq2
      have hg : Nat.gcd q (Nat.factorial 255) = 1 := by rw [hF1]; simpa [Nat.beq_eq] using h
      exact prime_of_gcd (B := 255) (by omega) (by omega) hg
    · rename_i hq1 hq2
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
      have hg : Nat.gcd q (Nat.factorial 400) = 1 := by rw [hF2]; exact h.2
      exact prime_of_gcd (B := 400) (by omega) (by omega) hg

theorem isPrB_complete {q : ℕ} (hq : q.Prime) (hl : q < 65536) : isPrB q = true := by
  have h2 := hq.two_le
  unfold isPrB
  by_cases h256 : q < 256
  · simp only [h256, if_true, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq]
    exact ⟨h2, gcd_of_prime hq (by omega)⟩
  · simp only [h256, hl, if_true, if_false, Nat.beq_eq]
    rw [← hF1]; exact gcd_of_prime hq (by omega)

theorem isPrB_iff {q : ℕ} (hl : q < 65536) : isPrB q = true ↔ q.Prime :=
  ⟨isPrB_sound, fun h => isPrB_complete h hl⟩

/-- Number of primes below `x` (by the test). -/
def cntB : ℕ → ℕ
  | 0 => 0
  | k + 1 => cntB k + if isPrB k then 1 else 0

theorem count_eq_cntB : ∀ x, x ≤ 65536 → Nat.count Nat.Prime x = cntB x
  | 0, _ => by simp [cntB]
  | k + 1, hx => by
    rw [Nat.count_succ, cntB, count_eq_cntB k (by omega)]
    congr 1
    by_cases h : k.Prime
    · simp [h, isPrB_complete h (by omega)]
    · have : isPrB k = false := by
        cases e : isPrB k
        · rfl
        · exact absurd (isPrB_sound e) h
      simp [h, this]


open OMA.S_oeis_a093504

theorem isPrB_complete' {q : ℕ} (hq : q.Prime) (hl : q < 401 * 401) : isPrB q = true := by
  by_cases h : q < 65536
  · exact isPrB_complete hq h
  · have h2 : Nat.gcd q (Nat.factorial 400) = 1 := gcd_of_prime hq (by omega)
    rw [hF2] at h2
    unfold isPrB
    simp only [show ¬ q < 256 by omega, h, if_false, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq]
    exact ⟨by omega, h2⟩

def srch : ℕ → ℕ → ℕ
  | x, 0 => x
  | x, f + 1 => if isPrB x then x else srch (x + 1) f

theorem srch_spec : ∀ f x, x ≤ srch x f ∧ srch x f ≤ x + f ∧
    (x + f < 401 * 401 → ∀ y, x ≤ y → y < srch x f → ¬ y.Prime)
  | 0, x => ⟨le_rfl, le_rfl, fun _ y h1 h2 => absurd h2 (by show ¬ y < x; omega)⟩
  | f + 1, x => by
    simp only [srch]
    split
    · exact ⟨le_rfl, by omega, fun _ y h1 h2 => absurd h2 (by omega)⟩
    · rename_i hx
      obtain ⟨a1, a2, a3⟩ := srch_spec f (x + 1)
      refine ⟨by omega, by omega, fun hb y h1 h2 => ?_⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
      · intro hp; exact hx (isPrB_complete' hp (by omega))
      · exact a3 (by omega) y h1' h2

def bc : ℕ → ℕ
  | 0 => 2
  | n + 1 => srch (bc n + (n + 1)) 100

def L : List ℕ := [2, 3, 23, 113]

def stepOK (k v : ℕ) : Bool :=
  isPrB v && Nat.blt (v + (k + 1) + 100) (401 * 401) && Nat.blt (v + 1 + 100) (401 * 401) &&
    isPrB (srch (v + (k + 1)) 100) && isPrB (srch (v + 1) 100) &&
    (if L.contains v then srch (v + 1) 100 == srch (v + (k + 1)) 100
     else Nat.blt (srch (v + 1) 100) (srch (v + (k + 1)) 100))

def walk : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | k, v, c + 1 => stepOK k v && walk (k + 1) (srch (v + (k + 1)) 100) c

theorem walk_sound : ∀ c k, walk k (bc k) c = true → ∀ j, j < c → stepOK (k + j) (bc (k + j)) = true
  | 0, _, _, j, hj => absurd hj (by omega)
  | c + 1, k, h, j, hj => by
    have h' : stepOK k (bc k) = true ∧ walk (k + 1) (bc (k + 1)) c = true := by
      have h2 : (stepOK k (bc k) && walk (k + 1) (bc (k + 1)) c) = true := h
      simpa only [Bool.and_eq_true] using h2
    cases j with
    | zero => simpa using h'.1
    | succ j =>
      have := walk_sound c (k + 1) h'.2 j (by omega)
      rw [show k + (j + 1) = k + 1 + j by omega]; exact this

theorem hwalk : walk 0 (bc 0) 502 = true := by decide +kernel

theorem step (k : ℕ) (hk : k ≤ 501) : stepOK k (bc k) = true := by
  simpa using walk_sound 502 0 hwalk k (by omega)

theorem b_eq : ∀ n, n ≤ 501 → b n = bc n
  | 0, _ => rfl
  | n + 1, hn => by
    have ih := b_eq n (by omega)
    have hs := step n (by omega)
    simp only [stepOK, Bool.and_eq_true, Nat.blt_eq] at hs
    obtain ⟨⟨⟨⟨⟨_, hb1⟩, _⟩, hw⟩, _⟩, _⟩ := hs
    obtain ⟨s1, s2, s3⟩ := srch_spec 100 (bc n + (n + 1))
    have hwP : (bc (n + 1)).Prime := isPrB_sound hw
    have hmem : bc (n + 1) ∈ {p : ℕ | p.Prime ∧ b n + (n + 1) ≤ p} := ⟨hwP, by rw [ih]; exact s1⟩
    show sInf {p : ℕ | p.Prime ∧ b n + (n + 1) ≤ p} = bc (n + 1)
    apply le_antisymm (Nat.sInf_le hmem)
    apply le_csInf ⟨_, hmem⟩
    rintro p ⟨hp, hle⟩
    by_contra hlt
    have hlt := Nat.lt_of_not_le hlt
    rw [ih] at hle
    exact s3 (by omega) p hle hlt hp

theorem succ_iff (k : ℕ) (hk : k ≤ 500) :
    Successive (bc k) (bc (k + 1)) ↔ bc k ∈ L := by
  have hs := step k (by omega)
  simp only [stepOK, Bool.and_eq_true, Nat.blt_eq] at hs
  obtain ⟨⟨⟨⟨⟨hv, hb1⟩, hb2⟩, hw⟩, hn⟩, hif⟩ := hs
  obtain ⟨t1, t2, t3⟩ := srch_spec 100 (bc k + 1)
  obtain ⟨s1, s2, s3⟩ := srch_spec 100 (bc k + (k + 1))
  have e : bc (k + 1) = srch (bc k + (k + 1)) 100 := rfl
  rw [e]
  by_cases hc : L.contains (bc k) = true
  · simp only [hc, if_true, beq_iff_eq] at hif
    refine ⟨fun _ => by simpa using hc, fun _ => ⟨isPrB_sound hv, isPrB_sound hw, by omega, ?_⟩⟩
    intro r h1 h2
    exact t3 (by omega) r (by omega) (by rw [hif]; exact h2)
  · simp only [hc, if_false, Bool.false_eq_true, Nat.blt_eq] at hif
    constructor
    · intro hS
      exact absurd (hS.2.2.2 _ (by omega) hif) (not_not.mpr (isPrB_sound hn))
    · intro hm; exact absurd (List.contains_iff_mem.mpr hm) hc

end OMA.P093504

theorem OMA.solution : OMA.R_oeis_a093504_R1.H1 := by
  intro x
  constructor
  · rintro ⟨k, hk, rfl, hS⟩
    rw [OMA.P093504.b_eq k (by omega), OMA.P093504.b_eq (k + 1) (by omega)] at *
    have := (OMA.P093504.succ_iff k hk).1 hS
    simpa [OMA.P093504.L] using this
  · intro hx
    have key : ∀ k, k ≤ 500 → OMA.P093504.bc k = x → OMA.P093504.bc k ∈ OMA.P093504.L →
        ∃ k : ℕ, k ≤ 500 ∧ OMA.S_oeis_a093504.b k = x ∧
          OMA.S_oeis_a093504.Successive (OMA.S_oeis_a093504.b k) (OMA.S_oeis_a093504.b (k + 1)) := by
      intro k hk h1 h2
      refine ⟨k, hk, by rw [OMA.P093504.b_eq k (by omega)]; exact h1, ?_⟩
      rw [OMA.P093504.b_eq k (by omega), OMA.P093504.b_eq (k + 1) (by omega)]
      exact (OMA.P093504.succ_iff k hk).2 h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact key 0 (by norm_num) (by decide +kernel) (by decide +kernel)
    · exact key 1 (by norm_num) (by decide +kernel) (by decide +kernel)
    · exact key 5 (by norm_num) (by decide +kernel) (by decide +kernel)
    · exact key 13 (by norm_num) (by decide +kernel) (by decide +kernel)
