import OMAReductions.R_oeis_a385194_R1

-- Reduction oeis-a385194.R1.H1.R1 of step oeis-a385194.R1.H1.
-- Credit: @kimihiro64
-- Source: https://oeis.org/A385194
namespace OMA.R_oeis_a385194_R1_H1_R1

open OMA.S_oeis_a385194 OMA.R_oeis_a385194_R1 Relation

private def trace (a : ℕ) : List ℕ → ℕ
  | [] => a
  | k :: ks => trace (reverse (2^k*a)) ks

private lemma traceWalk (a : ℕ) (ks : List ℕ) :
    ReflTransGen (fun u v : ℕ => ∃ j : ℕ, v = reverse (2^j*u)) a (trace a ks) := by
  induction ks generalizing a with
  | nil => exact .refl
  | cons k ks ih =>
    exact (ReflTransGen.single ⟨k,rfl⟩).trans (ih (reverse (2^k*a)))

-- Forward search from 1 with vertex cap 2000000, then run-length encode
-- doubling edges. Lean checks the walks and coverage, not the search.
private def rows : List (ℕ × List ℕ) := [
  (5, [9, 5, 5, 1, 1, 2, 3, 3]),
  (7, [9, 5, 1, 1, 2, 1, 3]),
  (101, [4, 5, 1, 1, 1, 8, 1, 3, 3, 4]),
  (131, [9, 3, 1, 11, 3, 2, 1, 1, 4]),
  (151, [9, 5, 1, 1, 5, 3, 3, 1]),
  (161, [9, 8, 1, 1, 3, 3, 2]),
  (181, [12, 3, 3, 1, 1, 3, 1]),
  (191, [17, 1, 1, 2, 3, 4, 3, 3, 1, 1, 1]),
  (313, [9, 12, 2, 1, 1, 2, 2, 1, 1, 1, 2]),
  (323, [17, 1, 1, 2, 3, 3]),
  (343, [17, 1, 1, 3, 1, 2, 1, 1, 6, 3]),
  (353, [12, 3, 2, 2, 3, 3]),
  (373, [4, 4, 3, 1, 2, 3, 3]),
  (383, [9, 8, 1, 6, 4, 1, 3, 1, 1, 5, 1, 1]),
  (505, [4, 5, 1, 1, 1, 8, 1, 3, 3, 3]),
  (515, [7, 6, 4, 1, 3, 2, 1, 1, 5, 1]),
  (535, [9, 2, 3, 4, 5, 5, 1, 1, 2]),
  (545, [9, 5, 3, 3, 3, 1, 0, 2, 3]),
  (565, [8, 3, 6, 1, 1, 1, 1, 1]),
  (575, [8, 3, 5, 3, 3, 1, 6, 1, 1, 2]),
  (595, [12, 3, 3, 1, 1, 3, 6, 1]),
  (707, [4, 7, 3, 1, 1, 1, 3, 3]),
  (727, [17, 1, 1, 4, 0, 2, 5, 1, 2, 4, 1, 1, 1]),
  (757, [17, 1, 1, 1, 1, 1, 2, 3, 1, 3, 1, 2, 1, 1]),
  (767, [12, 3, 1, 1, 6, 2, 3, 1, 1, 7, 3, 1, 1, 1]),
  (787, [13, 1, 3, 6, 3, 1, 5, 2, 1, 3, 1, 2, 1, 1, 1]),
  (797, [12, 3, 2, 3, 1, 3, 1, 1, 3]),
  (919, [8, 3, 7, 4, 1, 1]),
  (929, [7, 2, 1, 3, 1, 4, 1]),
  (949, [9, 8, 1, 7, 1, 2, 2, 1, 2, 1, 3, 1]),
  (959, [9, 2, 3, 4, 8, 1, 7, 1, 1, 3, 1, 1]),
  (989, [9, 3, 1, 8, 1, 8, 1, 2, 5, 3, 1, 0, 3])
]

private def covered (n : ℕ) : Bool :=
  if 1 < n ∧ n % 2 = 1 ∧ ¬ 3 ∣ n ∧ ¬ 11 ∣ n ∧ reverse n = n
  then rows.any fun row => decide (row.1 = n ∧ trace 1 row.2 = n)
  else true

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private lemma coverage : (List.range 1000).all covered = true := by decide +kernel

private lemma small {n : ℕ} (hn : 1 < n) (bound : n < 1000)
    (odd : Odd n) (h3 : ¬ 3 ∣ n) (h11 : ¬ 11 ∣ n) (pal : reverse n = n) :
    ∃ m < n, ReflTransGen (fun a b : ℕ => ∃ k : ℕ, b = reverse (2^k*a)) m n := by
  have h := (List.all_eq_true.mp coverage) n (List.mem_range.mpr bound)
  have guard : 1 < n ∧ n % 2 = 1 ∧ ¬ 3 ∣ n ∧ ¬ 11 ∣ n ∧ reverse n = n :=
    ⟨hn, Nat.odd_iff.mp odd, h3, h11, pal⟩
  simp only [covered, if_pos guard] at h
  obtain ⟨row, _, eq⟩ := List.any_eq_true.mp h
  have checked : row.1 = n ∧ trace 1 row.2 = n := of_decide_eq_true eq
  exact ⟨1, hn, checked.2 ▸ traceWalk 1 row.2⟩

lemma three_descent {n t j u s k b : ℕ} (odd : Odd n) (pal : reverse n = n)
    (ou : Odd u) (e1 : reverse (5^t*n) = 2^j*u) (e2 : reverse (5^s*u) = 2^k*b)
    (lt : b < n) :
    ∃ m < n, ReflTransGen (fun a b : ℕ => ∃ k : ℕ, b = reverse (2^k*a)) m n := by
  have a : ReflTransGen Step b (5^s*u) := by
    simpa using padded_back (((by decide : Odd (5:ℕ)).pow).mul ou) e2 0
  have c : ReflTransGen Step (5^s*u) (5^t*n) :=
    padded_back (((by decide : Odd (5:ℕ)).pow).mul odd) e1 s
  have d : ReflTransGen Step (5^t*n) n :=
    padded_back (i := 0) odd (by simpa using pal) t
  obtain ⟨r,v,eq,path⟩ := compress ((a.trans c).trans d)
  rw [exponent_zero odd eq, pow_zero, one_mul] at eq
  exact ⟨b,lt,eq ▸ path⟩

/-- The extra test can descend through a larger odd predecessor, as at 353. -/
lemma example353 :
    ∃ m < 353, ReflTransGen (fun a b : ℕ => ∃ k : ℕ, b = reverse (2^k*a)) m 353 :=
  three_descent (t:=2) (j:=3) (u:=661) (s:=0) (k:=1) (b:=83)
    (by decide) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide)

/-- The remaining large palindromes ending in 5. -/
def H1 : Prop := ∀ n : ℕ, 1000 ≤ n → Odd n → ¬ 3 ∣ n → ¬ 11 ∣ n → reverse n = n →
  (∀ t j b : ℕ, reverse (5^t*n) = 2^j*b → n ≤ b) → (∀ t j u s k b : ℕ, Odd u → reverse (5^t*n) = 2^j*u →
    reverse (5^s*u) = 2^k*b → n ≤ b) →
  5 ∣ n → ∃ m < n, ReflTransGen (fun a b : ℕ => ∃ k : ℕ, b = reverse (2^k*a)) m n

/-- The remaining large palindromes with other odd terminal digits. -/
def H2 : Prop := ∀ n : ℕ, 1000 ≤ n → Odd n → ¬ 3 ∣ n → ¬ 11 ∣ n → reverse n = n →
  (∀ t j b : ℕ, reverse (5^t*n) = 2^j*b → n ≤ b) → (∀ t j u s k b : ℕ, Odd u → reverse (5^t*n) = 2^j*u →
    reverse (5^s*u) = 2^k*b → n ≤ b) →
  ¬ 5 ∣ n → ∃ m < n, ReflTransGen (fun a b : ℕ => ∃ k : ℕ, b = reverse (2^k*a)) m n

theorem main : H1 → H2 → OMA.R_oeis_a385194_R1.H1 := by
  intro h1 h2 n hn odd h3 h11 pal localmin
  by_cases short : n < 1000
  · exact small hn short odd h3 h11 pal
  by_cases h : (∀ t j u s k b : ℕ, Odd u → reverse (5^t*n) = 2^j*u →
    reverse (5^s*u) = 2^k*b → n ≤ b)
  · by_cases five : 5 ∣ n
    · exact h1 n (by omega) odd h3 h11 pal localmin h five
    · exact h2 n (by omega) odd h3 h11 pal localmin h five
  · push Not at h
    obtain ⟨t,j,u,s,k,b,ou,e1,e2,lt⟩ := h
    exact three_descent odd pal ou e1 e2 lt

end OMA.R_oeis_a385194_R1_H1_R1

