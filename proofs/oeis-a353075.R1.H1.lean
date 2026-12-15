import OMAReductions.R_oeis_a353075_R1

open OMA.S_oeis_a353075
open OMA.R_oeis_a353075_R1

private lemma all_prime_cons {a : ℕ} {l : List ℕ} (ha : a.Prime) (hl : ∀ x ∈ l, x.Prime) :
    ∀ x ∈ a :: l, x.Prime := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hmem
  · exact ha
  · exact hl x hmem

private def certPrimes : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
  53, 59, 61, 67, 71, 73, 79, 97, 101, 107, 109, 131, 149, 151, 157,
  163, 223, 227, 239, 241, 263, 271, 281, 313, 389, 397, 421, 431, 479, 541,
  593, 607, 613, 733, 751, 859, 971, 983, 1009, 1093, 1151, 1193, 1201, 1283, 1301,
  1429, 2111, 2251, 2311, 2381, 2521, 2549, 3067, 3187, 4051, 6311, 7681, 8101, 8269, 9491,
  11351, 12097, 19687, 42841, 51683, 76757, 78887, 128981, 404713, 464539, 606721, 1652789, 1713601
]

private lemma certPrimes_prime : ∀ p ∈ certPrimes, p.Prime := by
  unfold certPrimes
  repeat refine all_prime_cons (by norm_num) ?_
  intro x hx; cases hx

private def stripOne : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => n
  | fuel + 1, n, q => if q ≤ 1 then n else if n % q = 0 then stripOne fuel (n / q) q else n

private lemma stripOne_dvd_preserved : ∀ (fuel n q r : ℕ), r.Prime → q.Prime → r ≠ q → r ∣ n →
    r ∣ stripOne fuel n q := by
  intro fuel
  induction fuel with
  | zero => intro n q r _ _ _ h; exact h
  | succ fuel ih =>
    intro n q r hr hq hne hdvd
    simp only [stripOne]
    split_ifs with hq1 hmod
    · exact hdvd
    · apply ih (n / q) q r hr hq hne
      have hmul : q * (n / q) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      rw [← hmul] at hdvd
      rcases hr.dvd_mul.mp hdvd with hrq | hrdiv
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hq).mp hrq) hne
      · exact hrdiv
    · exact hdvd

private def stripAll : ℕ → List ℕ → ℕ
  | n, [] => n
  | n, q :: qs => stripAll (stripOne 30 n q) qs

private lemma stripAll_eq_one_mem : ∀ (qs : List ℕ) (n r : ℕ),
    (∀ q ∈ qs, q.Prime) → r.Prime → r ∣ n → stripAll n qs = 1 → r ∈ qs := by
  intro qs
  induction qs with
  | nil =>
    intro n r _ hr hdvd h1
    simp only [stripAll] at h1
    rw [h1] at hdvd
    exact absurd hdvd hr.not_dvd_one
  | cons q tl ih =>
    intro n r hqs hr hdvd h1
    simp only [stripAll] at h1
    by_cases hrq : r = q
    · subst hrq; exact List.mem_cons_self ..
    · right
      have hq : q.Prime := hqs q (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, x.Prime := fun x hx => hqs x (List.mem_cons_of_mem q hx)
      exact ih (stripOne 30 n q) r htl hr (stripOne_dvd_preserved 30 n q r hr hq hrq hdvd) h1

private def checkMults (l : List ℕ) (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | j + 1, _ => l.contains (p * (j + 1)) && checkMults l p j 0

private lemma checkMults_sound (l : List ℕ) (p : ℕ) : ∀ (cnt : ℕ),
    checkMults l p cnt 0 = true → ∀ j : ℕ, 1 ≤ j → j ≤ cnt → p * j ∈ l := by
  intro cnt
  induction cnt with
  | zero => intro _ j h1 h2; omega
  | succ c ih =>
    intro h j h1 h2
    simp only [checkMults, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
    by_cases hj : j = c + 1
    · subst hj; exact h.1
    · exact ih h.2 j h1 (by omega)

private def checkStep (l : List ℕ) (v : ℕ) (ps : List ℕ) (C : List ℕ) : Bool :=
  let M := l.getD 0 0 * l.getD 1 0 + Int.natAbs ((l.getD 0 0 : ℤ) - l.getD 1 0)
  decide (0 < v ∧ v ∉ l ∧ 1 < Nat.gcd v M ∧ stripAll M ps = 1) &&
    ps.all (fun p => C.contains p && checkMults l p ((v - 1) / p) 0)

private lemma checkStep_sound (l : List ℕ) (v : ℕ) (ps C : List ℕ)
    (hC : ∀ x ∈ C, x.Prime) (h : checkStep l v ps C = true) : next l = v := by
  simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  rcases h with ⟨⟨hvpos, hvmem, hgcd, hstrip⟩, hps⟩
  set M := l.getD 0 0 * l.getD 1 0 + Int.natAbs ((l.getD 0 0 : ℤ) - l.getD 1 0)
  set S := {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k M}
  have hvS : v ∈ S := ⟨hvpos, hvmem, hgcd⟩
  have hle : ∀ k ∈ S, v ≤ k := by
    intro k hk
    by_contra hlt
    have hklt : k < v := by omega
    rcases hk with ⟨hkpos, hkmem, hkgcd⟩
    set r := (Nat.gcd k M).minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hrg : r ∣ Nat.gcd k M := Nat.minFac_dvd _
    have hrk : r ∣ k := dvd_trans hrg (Nat.gcd_dvd_left k M)
    have hrM : r ∣ M := dvd_trans hrg (Nat.gcd_dvd_right k M)
    have hrmem : r ∈ ps := stripAll_eq_one_mem ps M r (fun p hp => hC p (hps p hp).1) hr hrM hstrip
    rcases hrk with ⟨j, hj⟩
    have hjpos : 1 ≤ j := by
      by_contra hj0
      have hjz : j = 0 := by omega
      rw [hjz, mul_zero] at hj
      omega
    have hjle : j ≤ (v - 1) / r := by
      rw [Nat.le_div_iff_mul_le hr.pos, mul_comm]
      omega
    have hmem_rj : r * j ∈ l := checkMults_sound l r ((v - 1) / r) (hps r hrmem).2 j hjpos hjle
    rw [← hj] at hmem_rj
    exact hkmem hmem_rj
  unfold next
  exact le_antisymm (Nat.sInf_le hvS) (le_csInf ⟨v, hvS⟩ hle)

private def stepList : List (ℕ × List ℕ) := [
  (3, [3]),
  (7, [7]),
  (5, [5]),
  (37, [37]),
  (14, [7, 31]),
  (541, [541]),
  (8101, [8101]),
  (223, [223, 19687]),
  (23, [23, 78887]),
  (73, [73]),
  (13, [7, 13, 19]),
  (1009, [1009]),
  (11, [11, 1283]),
  (12097, [12097]),
  (46, [23, 6311]),
  (22, [11, 51683]),
  (4, [2, 7, 37]),
  (6, [2, 53]),
  (8, [2, 13]),
  (10, [2, 5]),
  (12, [2, 41]),
  (16, [2, 61]),
  (18, [2, 7]),
  (15, [2, 5, 29]),
  (9, [3, 7, 13]),
  (21, [3, 47]),
  (24, [3, 67]),
  (26, [3, 13]),
  (20, [2, 313]),
  (28, [2, 263]),
  (30, [2, 71]),
  (32, [2, 421]),
  (34, [2, 13, 37]),
  (25, [2, 5, 109]),
  (859, [859]),
  (35, [7, 3187]),
  (17, [17, 23, 79]),
  (613, [613]),
  (69, [23, 479]),
  (42841, [42841]),
  (39, [13, 389, 593]),
  (1713601, [1713601]),
  (19, [19, 47, 76757]),
  (92, [23, 157, 9491]),
  (27, [3, 607]),
  (2549, [2549]),
  (38, [5, 19, 751]),
  (43, [43, 2311]),
  (33, [11, 149]),
  (1429, [1429]),
  (115, [23, 2111]),
  (44, [11, 37]),
  (42, [7, 733]),
  (36, [2, 5, 37]),
  (40, [2, 3, 11, 23]),
  (48, [2, 19]),
  (50, [2, 241]),
  (52, [2, 1201]),
  (54, [2, 1301]),
  (45, [2, 5, 281]),
  (51, [3, 271]),
  (57, [3, 13, 59]),
  (60, [3, 971]),
  (49, [3, 7, 163]),
  (65, [13, 227]),
  (55, [3, 11, 97]),
  (63, [3, 5, 239]),
  (138, [23, 151]),
  (66, [3, 37, 79]),
  (56, [2, 3, 5, 17]),
  (58, [2, 17, 109]),
  (62, [2, 5, 13]),
  (64, [2, 3, 5]),
  (68, [2, 5, 397]),
  (70, [2, 3, 11]),
  (72, [2, 2381]),
  (74, [2, 2521]),
  (41, [2, 5, 13, 41]),
  (3067, [3067]),
  (131, [131, 983]),
  (404713, [404713]),
  (75, [5, 23, 464539]),
  (107, [107, 263, 1093]),
  (77, [7, 1151]),
  (8269, [8269]),
  (80, [5, 128981]),
  (59, [59, 11351]),
  (88, [11, 431]),
  (161, [23, 227]),
  (47, [3, 47, 101]),
  (7681, [7681]),
  (78, [7, 13, 4051]),
  (606721, [606721]),
  (29, [29, 1652789]),
  (76, [11, 19, 73, 1193]),
  (2251, [2251])
]

private def runSteps : List ℕ → List (ℕ × List ℕ) → List ℕ → Option (List ℕ)
  | acc, [], _ => some acc
  | acc, (v, ps) :: rest, C =>
    if checkStep acc v ps C then runSteps (v :: acc) rest C else none

private lemma runSteps_sound : ∀ (L : List (ℕ × List ℕ)) (acc C res : List ℕ) (k : ℕ),
    (∀ x ∈ C, x.Prime) →
    acc = terms k →
    runSteps acc L C = some res →
    res = terms (k + L.length) := by
  intro L
  induction L with
  | nil =>
    intro acc C res k _ hacc h
    simp only [runSteps, Option.some.injEq] at h
    simp [← h, hacc]
  | cons hd tl ih =>
    rcases hd with ⟨v, ps⟩
    intro acc C res k hC hacc h
    simp only [runSteps] at h
    split_ifs at h with hchk
    have hnext : next acc = v := checkStep_sound acc v ps C hC hchk
    have hacc' : v :: acc = terms (k + 1) := by
      simp only [terms, ← hacc, hnext]
    have hrec := ih (v :: acc) C res (k + 1) hC hacc' h
    simp only [List.length_cons]
    rw [show k + (tl.length + 1) = k + 1 + tl.length by omega]
    exact hrec

private def pos30 : List ℕ := [1, 2, 3, 19, 5, 20, 4, 21, 27, 22, 15, 23, 13, 7, 26, 24, 39, 25, 45, 31, 28, 18, 11, 29, 36, 30, 47, 32, 96, 33]

private def checkAll30 (S : List (ℕ × List ℕ)) (C : List ℕ) (P : List ℕ) : Bool :=
  match runSteps [2, 1] S C with
  | none => false
  | some acc =>
    let rev := acc.reverse
    (List.range 30).all (fun i =>
      let m := i + 1
      let n := P.getD i 0
      decide (1 ≤ n ∧ n ≤ S.length ∧ rev.getD (n - 1) 0 = m))

private lemma checkAll30_ok : checkAll30 stepList certPrimes pos30 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a353075_R1.H1 := by
  have hchk := checkAll30_ok
  unfold checkAll30 at hchk
  cases hrun : runSteps [2, 1] stepList certPrimes with
  | none => rw [hrun] at hchk; cases hchk
  | some acc =>
    rw [hrun] at hchk
    have hacc : acc = terms stepList.length := by
      have := runSteps_sound stepList [2, 1] certPrimes acc 0 certPrimes_prime rfl hrun
      simpa using this
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
    intro m hm1 hm30
    obtain ⟨hn1, hnle, hget⟩ := hchk (m - 1) (by omega)
    refine ⟨pos30.getD (m - 1) 0, hn1, ?_⟩
    rw [a_eq _ stepList.length hn1 hnle, ← hacc]
    simpa [show m - 1 + 1 = m by omega] using hget
