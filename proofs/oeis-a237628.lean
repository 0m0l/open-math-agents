import OMAStatements.S_oeis_a237628
import Mathlib

namespace OMA.Pf_oeis_a237628

open OMA.S_oeis_a237628

/-- The odd primes below 64. -/
def oddPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

/-- The even targets 6, 8, ..., 2n. -/
def targets (n : ℕ) : List ℕ := (List.range (n - 2)).map fun j => 2 * j + 6

/-- Every target is a sum of two members of `L` (propositional form). -/
def Hits (T L : List ℕ) : Prop := ∀ t ∈ T, ∃ p ∈ L, ∃ q ∈ L, p + q = t

/-- Boolean form of `Hits`. -/
def hitsB (T L : List ℕ) : Bool :=
  T.all fun t => L.any fun p => decide (p ≤ t) && L.contains (t - p)

theorem hitsB_iff (T L : List ℕ) : hitsB T L = true ↔ Hits T L := by
  unfold hitsB Hits
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_iff_mem]
  constructor
  · intro h t ht
    obtain ⟨p, hp, hle, hq⟩ := h t ht
    exact ⟨p, hp, t - p, hq, by omega⟩
  · intro h t ht
    obtain ⟨p, hp, q, hq, hpq⟩ := h t ht
    refine ⟨p, hp, by omega, ?_⟩
    have : t - p = q := by omega
    rw [this]; exact hq

theorem Hits.mono {T L L' : List ℕ} (h : Hits T L) (hsub : ∀ x ∈ L, x ∈ L') : Hits T L' := by
  intro t ht
  obtain ⟨p, hp, q, hq, hpq⟩ := h t ht
  exact ⟨p, hsub p hp, q, hsub q hq, hpq⟩

/-- Branch and bound over the sublists of the remaining primes: returns `true` when no way of
completing the chosen list `C` (with product `P`) hits all targets with product below `V`. -/
def search (V : ℕ) (T : List ℕ) : List ℕ → List ℕ → ℕ → Bool
  | [], C, P => decide (V ≤ P) || !hitsB T C
  | q :: r, C, P =>
      decide (V ≤ P) ||
        (search V T r (q :: C) (P * q) && (!hitsB T (C ++ r) || search V T r C P))

theorem one_le_prod_of_sublist {S rem : List ℕ} (hS : S.Sublist rem) (hpos : ∀ x ∈ rem, 1 ≤ x) :
    1 ≤ S.prod := by
  have : ∀ x ∈ S, 1 ≤ x := fun x hx => hpos x (hS.subset hx)
  have h0 : S.prod ≠ 0 := by
    intro h
    have := List.prod_eq_zero_iff.mp h
    have := hpos 0 (hS.subset this)
    omega
  omega

theorem search_sound (V : ℕ) (T : List ℕ) :
    ∀ (rem C : List ℕ) (P : ℕ) (S : List ℕ), S.Sublist rem → (∀ x ∈ rem, 1 ≤ x) →
      search V T rem C P = true → Hits T (C ++ S) → V ≤ P * S.prod := by
  intro rem
  induction rem with
  | nil =>
    intro C P S hS _ hsearch hhit
    have hS' : S = [] := List.sublist_nil.mp hS
    subst hS'
    simp only [search, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hsearch
    rcases hsearch with h | h
    · simpa using h
    · rw [List.append_nil] at hhit
      have := (hitsB_iff T C).mpr hhit
      rw [h] at this
      exact absurd this (by simp)
  | cons q r ih =>
    intro C P S hS hpos hsearch hhit
    have hposr : ∀ x ∈ r, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    simp only [search, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      Bool.not_eq_true'] at hsearch
    rcases hsearch with h | ⟨hin, hout⟩
    · have h1 := one_le_prod_of_sublist hS hpos
      calc V ≤ P := h
        _ = P * 1 := (Nat.mul_one P).symm
        _ ≤ P * S.prod := Nat.mul_le_mul_left P h1
    · cases hS with
      | cons _ hS' =>
        -- `q` is not used
        have hfeas : Hits T (C ++ r) := hhit.mono (by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact List.mem_append_left _ hx
          · exact List.mem_append_right _ (hS'.subset hx))
        have hb := (hitsB_iff T (C ++ r)).mpr hfeas
        rcases hout with h | h
        · rw [h] at hb; exact absurd hb (by simp)
        · exact ih C P S hS' hposr h hhit
      | cons_cons _ hS' =>
        rename_i S'
        have hhit' : Hits T ((q :: C) ++ S') := hhit.mono (by
          intro x hx
          simp only [List.mem_append, List.mem_cons] at hx ⊢
          tauto)
        have := ih (q :: C) (P * q) S' hS' hposr hin hhit'
        rw [List.prod_cons]
        calc V ≤ P * q * S'.prod := this
          _ = P * (q * S'.prod) := Nat.mul_assoc _ _ _

theorem mem_targets {n t : ℕ} : t ∈ targets n ↔ Even t ∧ 6 ≤ t ∧ t ≤ 2 * n := by
  unfold targets
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j + 3, by omega⟩, by omega, by omega⟩
  · rintro ⟨⟨c, hc⟩, h6, hn⟩
    exact ⟨c - 3, by omega, by omega⟩

theorem oddPrimes_prime : ∀ p ∈ oddPrimes, p.Prime := by
  intro p hp
  simp only [oddPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> norm_num

theorem mem_oddPrimes {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h64 : p ≤ 64) : p ∈ oddPrimes := by
  have h2' := hp.two_le
  interval_cases p <;> first | (exfalso; exact h2 rfl) | (exfalso; norm_num at hp; done) | decide

theorem oddPrimes_nodup : oddPrimes.Nodup := by decide

/-- A duplicate-free list of primes that all divide `m` has product dividing `m`. -/
theorem prod_dvd_of_primes {L : List ℕ} (hnd : L.Nodup) (hpr : ∀ p ∈ L, p.Prime) {m : ℕ}
    (hdvd : ∀ p ∈ L, p ∣ m) : L.prod ∣ m := by
  have h := Finset.prod_primes_dvd (s := L.toFinset) m
    (fun p hp => (hpr p (List.mem_toFinset.mp hp)).prime)
    (fun p hp => hdvd p (List.mem_toFinset.mp hp))
  rw [List.prod_toFinset _ hnd] at h
  simpa using h

/-- Lower bound: a successful search shows every `m` with the property is at least `V`. -/
theorem lower_bound {n V : ℕ} (hn : 3 ≤ n) (hn32 : n ≤ 32)
    (hsearch : search V (targets n) oddPrimes [] 1 = true) {m : ℕ} (hm : GoldbachUpTo n m) :
    V ≤ m := by
  have hm0 : m ≠ 0 := by
    intro h0
    obtain ⟨p, hp, -⟩ := hm 6 (by decide) le_rfl (by omega)
    rw [h0] at hp
    simp at hp
  set S := oddPrimes.filter (fun p => p ∣ m) with hS
  have hsub : S.Sublist oddPrimes := List.filter_sublist
  have hhit : Hits (targets n) ([] ++ S) := by
    intro t ht
    obtain ⟨hev, h6, htn⟩ := mem_targets.mp ht
    obtain ⟨p, hp, q, hq, hpq⟩ := hm t hev h6 htn
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hqd := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨c, hc⟩ := hev
    have hp2 : p ≠ 2 := by
      intro h
      have hqe : Even q := ⟨c - 1, by omega⟩
      have := (Nat.Prime.even_iff hqp).mp hqe
      omega
    have hq2 : q ≠ 2 := by
      intro h
      have hpe : Even p := ⟨c - 1, by omega⟩
      have := (Nat.Prime.even_iff hpp).mp hpe
      omega
    have hpm : p ∈ S := by
      rw [hS, List.mem_filter]
      exact ⟨mem_oddPrimes hpp hp2 (by omega), by simpa using hpd⟩
    have hqm : q ∈ S := by
      rw [hS, List.mem_filter]
      exact ⟨mem_oddPrimes hqp hq2 (by omega), by simpa using hqd⟩
    exact ⟨p, by simpa using hpm, q, by simpa using hqm, hpq⟩
  have hpos : ∀ x ∈ oddPrimes, 1 ≤ x := fun x hx => (oddPrimes_prime x hx).one_le
  have hV := search_sound V (targets n) oddPrimes [] 1 S hsub hpos hsearch hhit
  rw [Nat.one_mul] at hV
  have hdvd : S.prod ∣ m := by
    apply prod_dvd_of_primes (hsub.nodup oddPrimes_nodup)
    · intro p hp; exact oddPrimes_prime p (hsub.subset hp)
    · intro p hp
      rw [hS, List.mem_filter] at hp
      simpa using hp.2
  exact hV.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd)

/-- Upper bound: the product of a list of odd primes hitting all targets has the property. -/
theorem has_property {n : ℕ} {L : List ℕ} (hL : ∀ p ∈ L, p ∈ oddPrimes)
    (hhit : hitsB (targets n) L = true) : GoldbachUpTo n L.prod := by
  have hpr : ∀ p ∈ L, p.Prime := fun p hp => oddPrimes_prime p (hL p hp)
  have h0 : L.prod ≠ 0 := by
    intro h
    have := hpr 0 (List.prod_eq_zero_iff.mp h)
    exact Nat.not_prime_zero this
  have hmem : ∀ p ∈ L, p ∈ L.prod.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨hpr p hp, List.dvd_prod hp, h0⟩
  intro e hev h6 hen
  obtain ⟨p, hp, q, hq, hpq⟩ := (hitsB_iff _ _).mp hhit e (mem_targets.mpr ⟨hev, h6, hen⟩)
  exact ⟨p, hmem p hp, q, hmem q hq, hpq⟩

/-- For each listed term, a set of primes with that product hitting all targets. -/
def witnesses : List (List ℕ) :=
  [[3], [3, 5], [3, 5], [3, 5, 7], [3, 5, 7], [3, 5, 7, 11], [3, 5, 7, 11], [3, 5, 7, 13],
   [3, 5, 7, 11, 13], [3, 5, 7, 11, 13], [3, 5, 7, 11, 13], [3, 5, 7, 11, 13, 17],
   [3, 5, 7, 11, 13, 17], [3, 5, 7, 13, 19, 23], [3, 5, 7, 11, 13, 17, 19],
   [3, 5, 7, 11, 13, 17, 19], [3, 5, 7, 11, 13, 17, 19], [3, 5, 7, 13, 17, 19, 23],
   [3, 5, 7, 13, 17, 19, 23], [3, 5, 7, 11, 13, 17, 19, 37], [3, 5, 7, 11, 13, 17, 29, 31],
   [3, 5, 7, 11, 13, 17, 29, 31], [3, 5, 7, 11, 13, 19, 23, 37], [3, 5, 7, 13, 19, 23, 29, 37],
   [3, 5, 7, 11, 13, 19, 23, 29, 31], [3, 5, 7, 11, 13, 17, 19, 37, 41],
   [3, 5, 7, 11, 13, 17, 19, 37, 41], [3, 5, 7, 11, 13, 17, 19, 37, 41],
   [3, 5, 7, 11, 13, 23, 29, 31, 43], [3, 5, 7, 11, 13, 17, 19, 23, 41, 43]]

/-- The whole finite verification for index `i`. -/
def check (i : ℕ) : Bool :=
  let L := witnesses.getD i []
  let V := listedTerms.getD i 0
  (L.prod == V) && L.all (fun p => oddPrimes.contains p) && hitsB (targets (i + 3)) L &&
    search V (targets (i + 3)) oddPrimes [] 1

theorem check_all : ∀ i : ℕ, i < 30 → check i = true := by
  decide +kernel

end OMA.Pf_oeis_a237628

open OMA.S_oeis_a237628 OMA.Pf_oeis_a237628 in
theorem OMA.solution : type_of% @OMA.S_oeis_a237628.main := by
  intro i hi
  have hc := check_all i hi
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at hc
  obtain ⟨⟨⟨hprod, hodd⟩, hhit⟩, hsearch⟩ := hc
  constructor
  · show GoldbachUpTo (i + 3) (listedTerms.getD i 0)
    rw [← hprod]
    exact has_property hodd hhit
  · intro m hm
    exact lower_bound (by omega) (by omega) hsearch hm
