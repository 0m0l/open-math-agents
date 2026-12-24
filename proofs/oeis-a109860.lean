import OMAStatements.S_oeis_a109860

/- Franklin T. Adams-Watters disproved the conjecture in the 2006 OEIS comments.
The first Lean disproof (#48928) shows that all sufficiently large prime squares
occur. Here floor(x/3) counts the occupied blocks of three, since each block
contains just one residue coprime to six. -/

open OMA.S_oeis_a109860

private noncomputable abbrev last (n : ℕ) := T n (n - 1)
private abbrev eligible (n m : ℕ) := last n < m ∧ m.Coprime (n + 1).factorial

private lemma many (n : ℕ) : {m | eligible n m}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  have := Nat.factorial_pos (n + 1)
  refine ⟨(last n + b + 1) * (n + 1).factorial + 1, ⟨?_, ?_⟩, ?_⟩
  · nlinarith
  · simp [Nat.Coprime]
  · nlinarith

private lemma entry (n j : ℕ) : T (n + 1) j = Nat.nth (eligible n) j := by
  rw [T]

private lemma blocks (n : ℕ) (hn : 2 ≤ n) :
    n + last n / 3 ≤ last (n + 1) / 3 := by
  let row := T (n + 1)
  have mem (j : ℕ) : eligible n (row j) := by
    simpa only [row, entry] using Nat.nth_mem_of_infinite (many n) j
  have residues (j : ℕ) : row j % 6 = 1 ∨ row j % 6 = 5 := by
    have hc := (mem j).2.coprime_dvd_right
      (show 6 ∣ (n+1).factorial from Nat.factorial_dvd_factorial (m := 3) (by omega))
    have gcdOne : (row j % 6).gcd 6 = 1 := (Nat.gcd_rec 6 (row j)).symm.trans hc.symm
    have bound := Nat.mod_lt (row j) (by decide : 0 < 6)
    interval_cases r : row j % 6 <;> simp_all
  have mono : StrictMono row := by
    intro i j hij
    simpa only [row, entry] using Nat.nth_strictMono (many n) hij
  have ordered : StrictMono (fun j => row j / 3) := by
    intro i j hij
    have := mono hij
    have := residues i
    have := residues j
    dsimp only
    omega
  have h := ordered.add_le_nat n 0
  have h0 := (mem 0).1
  change n + row 0 / 3 ≤ row n / 3 at h
  change n + last n / 3 ≤ row n / 3
  omega

private lemma growth (k : ℕ) : k * (k + 3) ≤ 2 * (last (k + 2) / 3) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step := blocks (k + 2) (by omega)
    nlinarith

/-- A prime square is eligible in every row before its prime, until it appears. -/
private lemma capture {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : n < p)
    (hit : p ^ 2 ≤ last n) : IsTerm (p ^ 2) := by
  classical
  induction n with
  | zero =>
    simp [last, T, hp.ne_zero] at hit
  | succ n ih =>
    by_cases prev : p ^ 2 ≤ last n
    · exact ih (by omega) prev
    have good : eligible n (p ^ 2) := by
      refine ⟨by omega, Nat.Coprime.pow_left _ ?_⟩
      rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
      omega
    have bound : p ^ 2 ≤ Nat.nth (eligible n) n := by
      simpa only [last, Nat.add_one_sub_one, entry] using hit
    exact ⟨n+1, Nat.count (eligible n) (p^2), by omega,
      Nat.lt_succ_of_le (Nat.le_nth_of_count_le bound), (entry _ _).trans (Nat.nth_count good)⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a109860.main) := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (b + 13)
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p-3, by omega⟩
  have h := growth k
  have rem := Nat.div_mul_le_self (last (k+2)) 3
  have size : (k+3)^2 ≤ last (k+2) := by nlinarith
  exact ⟨(k+3)^2, ⟨capture hp (k+2) (by omega) size, by nlinarith,
    Nat.Prime.not_prime_pow (by decide)⟩, by nlinarith⟩
