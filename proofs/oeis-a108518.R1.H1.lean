import OMAReductions.R_oeis_a108518_R1
import Mathlib

/-!
A complete Lucas certificate proves that 100! + 7001 is prime. Each row
gives a prime candidate, a primitive-root witness, and the factorization
of the candidate minus one. Small leaves are checked directly.

The general-purpose certificate lemmas are adapted from the merged
`reductions/oeis-a113890.R1.H1.R1.lean`, which credits @KoaOkano for the
binary modular powering argument. The certificate data below are for this
problem. The factorization of a 155-digit cofactor was located using
FactorDB. All factors and modular residues are checked in the proof.
-/

private lemma binaryPower (p f a e : ℕ) :
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b^j%p)
      (fun _ recur b j =>
        if j = 0 then 1%p
        else if j%2 = 0 then recur (b*b%p) (j/2)
        else b * recur (b*b%p) (j/2) % p) f a e = a^e%p := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    dsimp only
    split_ifs with zero even
    · subst e; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2
      omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two,
        ← pow_mul, ← pow_succ']
      congr 2
      omega

private lemma listPrimeFactor {q : ℕ} (prime : q.Prime) (fs : List (ℕ × ℕ))
    (known : ∀ x ∈ fs, x.1.Prime)
    (divides : q ∣ (fs.map fun x => x.1 ^ x.2).prod) :
    ∃ x ∈ fs, q = x.1 := by
  induction fs with
  | nil => simp at divides; exact (prime.ne_one divides).elim
  | cons z zs ih =>
    simp only [List.map_cons, List.prod_cons] at divides
    rcases prime.dvd_mul.mp divides with left | right
    · exact ⟨z, by simp, (Nat.prime_dvd_prime_iff_eq prime
        (known z (by simp))).mp (prime.dvd_of_dvd_pow left)⟩
    · obtain ⟨w, hw, he⟩ := ih (fun x hx => known x (List.mem_cons_of_mem _ hx)) right
      exact ⟨w, List.mem_cons_of_mem _ hw, he⟩

/-- Lucas primality with a complete factorization of p - 1 and binary modular powers. -/
private theorem prime_of_binary_lucas_certificate (p a : ℕ) (fs : List (ℕ × ℕ)) (hp : 2 ≤ p)
    (prod : (fs.map fun x => x.1 ^ x.2).prod = p-1)
    (known : ∀ x ∈ fs, x.1.Prime)
    (checked :
      let power := fun e : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b^j%p)
          (fun _ recur b j => if j = 0 then 1%p
            else if j%2 = 0 then recur (b*b%p) (j/2)
            else b * recur (b*b%p) (j/2) % p) (e.log2+1) a e
      power (p-1) = 1 ∧ fs.all (fun x => decide (power ((p-1)/x.1) ≠ 1)) = true) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  apply lucas_primality p (a : ZMod p)
  · have one : a^(p-1)%p = 1 := (binaryPower p ((p-1).log2+1) a (p-1)).symm.trans checked.1
    have castOne : ((a^(p-1) : ℕ) : ZMod p) = 1 := by
      rw [← ZMod.natCast_mod, one, Nat.cast_one]
    simpa only [Nat.cast_pow] using castOne
  · intro q hq hd
    obtain ⟨x,hx,rfl⟩ := listPrimeFactor hq fs known (prod.symm ▸ hd)
    intro bad
    have one : a^((p-1)/x.1)%p = 1%p := by
      rw [← ZMod.natCast_eq_natCast_iff']
      simpa only [Nat.cast_pow, Nat.cast_one] using bad
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at one
    exact (of_decide_eq_true (List.all_eq_true.mp checked.2 x hx))
      ((binaryPower p (((p-1)/x.1).log2+1) a ((p-1)/x.1)).trans one)

/-- Each certificate in this finite list has prime factors drawn from smaller
certificates or from primes below 2000, which are tested by trial division. -/
private lemma table_sound (cs : List (ℕ × ℕ × List (ℕ × ℕ)))
    (checked : cs.all (fun row =>
      let p := row.1
      let a := row.2.1
      let fs := row.2.2
      let power := fun e : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun b j => b^j%p)
          (fun _ recur b j => if j = 0 then 1%p
            else if j%2 = 0 then recur (b*b%p) (j/2)
            else b * recur (b*b%p) (j/2) % p) (e.log2+1) a e
      decide (2 ≤ p) && (decide ((fs.map fun x => x.1 ^ x.2).prod = p-1) &&
        (decide (power (p-1) = 1) && fs.all (fun x =>
          decide (x.1 < p) && ((decide (x.1 < 2000 ∧ x.1.Prime) ||
            (cs.map Prod.fst).contains x.1) && decide (power ((p-1)/x.1) ≠ 1)))))) = true) :
    ∀ p ∈ cs.map Prod.fst, p.Prime := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro mem
    obtain ⟨⟨m, a, fs⟩, hin, eq⟩ := List.mem_map.mp mem
    change m = p at eq
    subst m
    have hrow := List.all_eq_true.mp checked (p,a,fs) hin
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hrow
    obtain ⟨hp, prod, one, fac⟩ := hrow
    apply prime_of_binary_lucas_certificate p a fs hp prod
    · intro x hx
      rcases (fac x hx).2.1 with small | earlier
      · exact small.2
      · exact ih _ (fac x hx).1 (List.contains_iff_mem.mp earlier)
    · refine ⟨one, List.all_eq_true.mpr ?_⟩
      intro x hx
      exact decide_eq_true (fac x hx).2.2

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
theorem OMA.solution : OMA.R_oeis_a108518_R1.H1 := by
  refine ⟨7001, by decide, ?_⟩
  let cs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (2357, 2, [(2, 2), (19, 1), (31, 1)]),
    (11613097, 7, [(2, 3), (3, 2), (11, 2), (31, 1), (43, 1)]),
    (70793439313, 5, [(2, 4), (3, 1), (127, 1), (11613097, 1)]),
    (1565148080001750581, 3, [(2, 2), (5, 1), (7, 1), (67, 1), (2357, 1), (70793439313, 1)]),
    (50084738560056018593, 3, [(2, 5), (1565148080001750581, 1)]),
    (12020337254413444462321, 41, [(2, 4), (3, 1), (5, 1), (50084738560056018593, 1)]),
    (58451, 10, [(2, 1), (5, 2), (7, 1), (167, 1)]),
    (116903, 5, [(2, 1), (58451, 1)]),
    (22679183, 5, [(2, 1), (97, 1), (116903, 1)]),
    (8101, 6, [(2, 2), (3, 4), (5, 2)]),
    (97213, 5, [(2, 2), (3, 1), (8101, 1)]),
    (712765717, 2, [(2, 2), (3, 1), (13, 1), (47, 1), (97213, 1)]),
    (2851062869, 2, [(2, 2), (712765717, 1)]),
    (4516083584497, 5, [(2, 4), (3, 2), (11, 1), (2851062869, 1)]),
    (29702114956269993525791, 23, [(2, 1), (5, 1), (29, 1), (22679183, 1), (4516083584497, 1)]),
    (2731, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]),
    (98097521, 3, [(2, 4), (5, 1), (449, 1), (2731, 1)]),
    (2381, 3, [(2, 2), (5, 1), (7, 1), (17, 1)]),
    (7100143, 6, [(2, 1), (3, 1), (7, 1), (71, 1), (2381, 1)]),
    (28542574861, 6, [(2, 2), (3, 1), (5, 1), (67, 1), (7100143, 1)]),
    (157077522445659198494101, 2, [(2, 2), (3, 1), (5, 2), (11, 1), (17, 1), (98097521, 1), (28542574861, 1)]),
    (12110676980560324203895187101, 6, [(2, 2), (3, 1), (5, 2), (257, 1), (157077522445659198494101, 1)]),
    (1069, 6, [(2, 2), (3, 1), (89, 1)]),
    (12829, 2, [(2, 2), (3, 1), (1069, 1)]),
    (396001, 13, [(2, 5), (3, 2), (5, 3), (11, 1)]),
    (7937, 3, [(2, 8), (31, 1)]),
    (1948882729, 7, [(2, 3), (3, 1), (13, 1), (787, 1), (7937, 1)]),
    (404515721, 3, [(2, 3), (5, 1), (7, 1), (23, 2), (2731, 1)]),
    (20800591563100813, 2, [(2, 2), (3, 1), (37, 1), (179, 1), (647, 1), (404515721, 1)]),
    (7066784176976195250113106866800685985163, 3, [(2, 1), (3, 1), (7, 1), (19, 1), (43, 1), (12829, 1), (396001, 1), (1948882729, 1), (20800591563100813, 1)]),
    (5479, 3, [(2, 1), (3, 1), (11, 1), (83, 1)]),
    (5573, 2, [(2, 2), (7, 1), (199, 1)]),
    (52561, 7, [(2, 4), (3, 2), (5, 1), (73, 1)]),
    (47830511, 7, [(2, 1), (5, 1), (7, 1), (13, 1), (52561, 1)]),
    (1327, 3, [(2, 1), (3, 1), (13, 1), (17, 1)]),
    (7963, 5, [(2, 1), (3, 1), (1327, 1)]),
    (47779, 3, [(2, 1), (3, 1), (7963, 1)]),
    (1146697, 5, [(2, 3), (3, 1), (47779, 1)]),
    (27520729, 7, [(2, 3), (3, 1), (1146697, 1)]),
    (7760845579, 2, [(2, 1), (3, 1), (47, 1), (27520729, 1)]),
    (4773143, 5, [(2, 1), (11, 1), (19, 2), (601, 1)]),
    (6551, 17, [(2, 1), (5, 2), (131, 1)]),
    (3000359, 13, [(2, 1), (229, 1), (6551, 1)]),
    (2405951949800617, 5, [(2, 3), (3, 1), (7, 1), (4773143, 1), (3000359, 1)]),
    (436326247099668210438243781356239342636657, 3, [(2, 4), (5479, 1), (5573, 1), (47830511, 1), (7760845579, 1), (2405951949800617, 1)]),
    (93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000007001, 3, [(2, 3), (5, 3), (7, 1), (12020337254413444462321, 1), (29702114956269993525791, 1), (12110676980560324203895187101, 1), (7066784176976195250113106866800685985163, 1), (436326247099668210438243781356239342636657, 1)])
  ]
  exact table_sound cs (by decide +kernel) _ (by decide +kernel)
