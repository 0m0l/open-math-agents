import OMAReductions.R_oeis_a336344_R2

-- Credit: @pankajarm. The statement is due to @JeremyDevs and the reduction
-- to @MacChan1203, using @chuyeow's terminal and prepend lemmas.
-- Source: https://oeis.org/A336344

open OMA.S_oeis_a336344 OMA.R_oeis_a336344_R2

/-- Build the numerator and denominator from a list of Euclidean quotients
    followed by a terminal quotient. -/
private def pairCF (z : ℕ) : List ℕ → ℕ × ℕ
  | [] => (z, 1)
  | q :: qs => (q * (pairCF z qs).1 + (pairCF z qs).2, (pairCF z qs).1)

private theorem certifyCF (z : ℕ) (hz : 2 ≤ z) (qs : List ℕ)
    (hqs : ∀ q ∈ qs, 0 < q) :
    0 < (pairCF z qs).2 ∧ (pairCF z qs).2 < (pairCF z qs).1 ∧
    Nat.gcd (pairCF z qs).1 (pairCF z qs).2 = 1 ∧
    cfLen (pairCF z qs).1 (pairCF z qs).2 = qs.length + 1 := by
  induction qs with
  | nil => exact terminal z hz
  | cons q qs ih =>
    have hq : 0 < q := hqs q (by simp)
    have ht := ih (fun b hb => hqs b (List.mem_cons_of_mem _ hb))
    simpa only [pairCF, List.length_cons] using prepend q hq ht

private theorem fromChains {n k a b : ℕ} {u v : List ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hu : ∀ q ∈ u, 0 < q) (hv : ∀ q ∈ v, 0 < q)
    (h : pairCF a u = (n,k)) (hs : pairCF b v = (n^2,k^2))
    (hl : v.length + 1 = 2 * (u.length + 1)) :
    1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n^2) (k^2) = 2 * cfLen n k := by
  have h1 := certifyCF a ha u hu
  have h2 := certifyCF b hb v hv
  rw [h] at h1
  rw [hs] at h2
  exact ⟨h1.1, Nat.le_of_lt h1.2.1, h1.2.2.1, by rw [h1.2.2.2, h2.2.2.2]; exact hl⟩

private theorem family108_18 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (108*t + 234) ∧ Nat.gcd (108*t + 234) k = 1 ∧
    cfLen ((108*t + 234)^2) (k^2) = 2 * cfLen (108*t + 234) k := by
  refine ⟨72*t + 155, ?_⟩
  apply fromChains (a := 3) (b := 3)
    (u := [1, 1, 1, 12*t + 25]) (v := [2, 3, 1, t + 1, 2, 1, 1, 9, 9*t + 19])
  · omega
  · omega
  · simp <;> omega
  · simp <;> omega
  · apply Prod.ext <;> simp [pairCF] <;> ring
  · apply Prod.ext <;> simp [pairCF] <;> ring
  · rfl

private theorem initial126 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (126) ∧ Nat.gcd (126) k = 1 ∧
    cfLen ((126)^2) (k^2) = 2 * cfLen (126) k := by
  refine ⟨47, ?_⟩
  apply fromChains (a := 2) (b := 2)
    (u := [2, 1, 2, 7]) (v := [7, 5, 2, 1, 6, 1, 1, 2, 1])
  · omega
  · omega
  · simp
  · simp
  · apply Prod.ext <;> simp [pairCF]
  · apply Prod.ext <;> simp [pairCF]
  · rfl

private theorem family54_26 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (54*t + 80) ∧ Nat.gcd (54*t + 80) k = 1 ∧
    cfLen ((54*t + 80)^2) (k^2) = 2 * cfLen (54*t + 80) k := by
  refine ⟨54*t + 77, ?_⟩
  apply fromChains (a := 2) (b := 27)
    (u := [1, 18*t + 25, 1]) (v := [1, 9*t + 12, 1, 1, 2, 2, t + 1])
  · omega
  · omega
  · simp <;> omega
  · simp <;> omega
  · apply Prod.ext <;> simp [pairCF] <;> ring
  · apply Prod.ext <;> simp [pairCF] <;> ring
  · rfl

private theorem family54_12 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (54*t + 120) ∧ Nat.gcd (54*t + 120) k = 1 ∧
    cfLen ((54*t + 120)^2) (k^2) = 2 * cfLen (54*t + 120) k := by
  refine ⟨18*t + 41, ?_⟩
  apply fromChains (a := 2) (b := 8)
    (u := [2, 1, 6*t + 12, 1]) (v := [8, 1, t + 1, 3, 3, 1, 2, t + 1, 1])
  · omega
  · omega
  · simp <;> omega
  · simp <;> omega
  · apply Prod.ext <;> simp [pairCF] <;> ring
  · apply Prod.ext <;> simp [pairCF] <;> ring
  · rfl

private theorem family54_36 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (54*t + 90) ∧ Nat.gcd (54*t + 90) k = 1 ∧
    cfLen ((54*t + 90)^2) (k^2) = 2 * cfLen (54*t + 90) k := by
  refine ⟨18*t + 29, ?_⟩
  apply fromChains (a := 2) (b := 3)
    (u := [3, 6*t + 9, 1]) (v := [9, t + 1, 1, 1, 2, 2, 9*t + 14])
  · omega
  · omega
  · simp <;> omega
  · simp <;> omega
  · apply Prod.ext <;> simp [pairCF] <;> ring
  · apply Prod.ext <;> simp [pairCF] <;> ring
  · rfl

private theorem family54_6 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (54*t + 114) ∧ Nat.gcd (54*t + 114) k = 1 ∧
    cfLen ((54*t + 114)^2) (k^2) = 2 * cfLen (54*t + 114) k := by
  refine ⟨18*t + 37, ?_⟩
  apply fromChains (a := 3) (b := 9)
    (u := [3, 6*t + 12]) (v := [9, t + 2, 35, 1, t + 1])
  · omega
  · omega
  · simp <;> omega
  · simp <;> omega
  · apply Prod.ext <;> simp [pairCF] <;> ring
  · apply Prod.ext <;> simp [pairCF] <;> ring
  · rfl

private theorem family108_30 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (108*t + 246) ∧ Nat.gcd (108*t + 246) k = 1 ∧
    cfLen ((108*t + 246)^2) (k^2) = 2 * cfLen (108*t + 246) k := by
  refine ⟨72*t + 163, ?_⟩
  apply fromChains (a := 2) (b := 2)
    (u := [1, 1, 1, 12*t + 26, 1]) (v := [2, 3, 1, t + 1, 1, 1, 35, 2, t + 1, 1, 3])
  · omega
  · omega
  · simp <;> omega
  · simp <;> omega
  · apply Prod.ext <;> simp [pairCF] <;> ring
  · apply Prod.ext <;> simp [pairCF] <;> ring
  · rfl

private theorem initial138 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (138) ∧ Nat.gcd (138) k = 1 ∧
    cfLen ((138)^2) (k^2) = 2 * cfLen (138) k := by
  refine ⟨29, ?_⟩
  apply fromChains (a := 7) (b := 18)
    (u := [4, 1, 3]) (v := [22, 1, 1, 1, 4, 2, 1])
  · omega
  · omega
  · simp
  · simp
  · apply Prod.ext <;> simp [pairCF]
  · apply Prod.ext <;> simp [pairCF]
  · rfl

private theorem family108_102 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (108*t + 210) ∧ Nat.gcd (108*t + 210) k = 1 ∧
    cfLen ((108*t + 210)^2) (k^2) = 2 * cfLen (108*t + 210) k := by
  refine ⟨72*t + 139, ?_⟩
  apply fromChains (a := 2) (b := 2)
    (u := [1, 1, 1, 12*t + 22, 1]) (v := [2, 3, 1, t + 1, 5, 1, 3, 6, t + 1, 1, 3])
  · omega
  · omega
  · simp <;> omega
  · simp <;> omega
  · apply Prod.ext <;> simp [pairCF] <;> ring
  · apply Prod.ext <;> simp [pairCF] <;> ring
  · rfl

private theorem initial102 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ (102) ∧ Nat.gcd (102) k = 1 ∧
    cfLen ((102)^2) (k^2) = 2 * cfLen (102) k := by
  refine ⟨29, ?_⟩
  apply fromChains (a := 14) (b := 13)
    (u := [3, 1, 1]) (v := [12, 2, 1, 2, 3, 1, 1])
  · omega
  · omega
  · simp
  · simp
  · apply Prod.ext <;> simp [pairCF]
  · apply Prod.ext <;> simp [pairCF]
  · rfl

theorem OMA.solution : OMA.R_oeis_a336344_R2.H1 := by
  intro n hn hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr
  · by_cases h : n = 126
    · subst n; exact initial126
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 108*t + 234 := ⟨(n-234)/108, by omega⟩
      exact family108_18 t
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 54*t + 80 := ⟨(n-80)/54, by omega⟩
    exact family54_26 t
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 54*t + 120 := ⟨(n-120)/54, by omega⟩
    exact family54_12 t
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 54*t + 90 := ⟨(n-90)/54, by omega⟩
    exact family54_36 t
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 54*t + 114 := ⟨(n-114)/54, by omega⟩
    exact family54_6 t
  · by_cases h : n = 138
    · subst n; exact initial138
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 108*t + 246 := ⟨(n-246)/108, by omega⟩
      exact family108_30 t
  · by_cases h : n = 102
    · subst n; exact initial102
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 108*t + 210 := ⟨(n-210)/108, by omega⟩
      exact family108_102 t
