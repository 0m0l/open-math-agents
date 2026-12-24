import OMAReductions.R_mo_315679_R1
import Mathlib.Combinatorics.Hall.Basic

/-!
For the primes greater than seven that are one modulo three, draw an edge
between p and q when pq-2 is prime, allowing loops. An admissible permutation
is a system of distinct representatives for these prime neighborhoods.

Every prime prefix through 4096 has a complete simultaneous permutation.
The table below gives an incremental certificate for all 276 nonempty
prefixes of eligible primes.

In a symmetric graph a Hall obstruction can be chosen independent. If it is
minimal, its neighborhood has precisely one fewer vertex, and every neighbor
sees at least two members. This separates isolated primes from collective
obstructions and removes all subsets containing a prime pair or a loop.
-/

namespace OMA.R_mo_315679_R1_H1_R1

private theorem independent_bound {α : Type*} [DecidableEq α] (neighbors : α → Finset α)
    (h1 : ∀ i, ∃ j, j ∈ neighbors i)
    (h2 : ∀ s : Finset α, 2 ≤ s.card → (∀ i ∈ s, ∀ j ∈ s, j ∉ neighbors i) →
      (s.biUnion neighbors).card + 1 = s.card →
      ∃ i ∈ s, ∃ j ∈ neighbors i, ∀ k ∈ s, j ∈ neighbors k → k = i) :
    ∀ s : Finset α, (∀ i ∈ s, ∀ j ∈ s, j ∉ neighbors i) →
      s.card ≤ (s.biUnion neighbors).card := by
  classical
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hind
    by_contra! hbad
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hs
    have herase (k : α) (hk : k ∈ s) :
        (s.erase k).card ≤ ((s.erase k).biUnion neighbors).card := by
      exact ih _ (Finset.erase_ssubset hk) fun a ha b hb =>
        hind a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
    have hsub (k : α) :
        (s.erase k).biUnion neighbors ⊆ s.biUnion neighbors := by
      intro j hj
      obtain ⟨a, ha, haj⟩ := Finset.mem_biUnion.mp hj
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_of_mem_erase ha, haj⟩
    have he := herase i hi
    have hm := Finset.card_le_card (hsub i)
    rw [Finset.card_erase_of_mem hi] at he
    have hsize : (s.biUnion neighbors).card + 1 = s.card := by omega
    obtain ⟨j, hj⟩ := h1 i
    have hjN : j ∈ s.biUnion neighbors := Finset.mem_biUnion.mpr ⟨i, hi, hj⟩
    have hpos : 0 < (s.biUnion neighbors).card := Finset.card_pos.mpr ⟨j, hjN⟩
    obtain ⟨k, hk, v, hkv, hprivate⟩ := h2 s (by omega) hind hsize
    have hv : v ∈ s.biUnion neighbors := Finset.mem_biUnion.mpr ⟨k, hk, hkv⟩
    have hne : v ∉ (s.erase k).biUnion neighbors := by
      intro hv'
      obtain ⟨a, ha, hav⟩ := Finset.mem_biUnion.mp hv'
      exact (Finset.mem_erase.mp ha).1 (hprivate a (Finset.mem_of_mem_erase ha) hav)
    have hlt : ((s.erase k).biUnion neighbors).card < (s.biUnion neighbors).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub k, fun e => hne (e ▸ hv)⟩)
    have he' := herase k hk
    rw [Finset.card_erase_of_mem hk] at he'
    omega

private theorem perm_of_no_obstruction {α : Type*} [DecidableEq α] (neighbors : α → Finset α)
    (h1 : ∀ i, ∃ j, j ∈ neighbors i)
    (h2 : ∀ s : Finset α, 2 ≤ s.card → (∀ i ∈ s, ∀ j ∈ s, j ∉ neighbors i) →
      (s.biUnion neighbors).card + 1 = s.card →
      ∃ i ∈ s, ∃ j ∈ neighbors i, ∀ k ∈ s, j ∈ neighbors k → k = i)
    [Fintype α] (symm : ∀ {i j}, j ∈ neighbors i → i ∈ neighbors j) :
    ∃ f : Equiv.Perm α, ∀ i, f i ∈ neighbors i := by
  classical
  have hall (s : Finset (α)) : s.card ≤ (s.biUnion neighbors).card := by
    let t := s.biUnion neighbors
    have hind : ∀ i ∈ s \ t, ∀ j ∈ s \ t, j ∉ neighbors i := by
      intro i hi j hj hij
      exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_biUnion.mpr
        ⟨i, (Finset.mem_sdiff.mp hi).1, hij⟩)
    have hsub : (s \ t).biUnion neighbors ⊆ t \ s := by
      intro j hj
      obtain ⟨i, hi, hij⟩ := Finset.mem_biUnion.mp hj
      obtain ⟨his, hit⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, his, hij⟩, fun hjs =>
        hit (Finset.mem_biUnion.mpr ⟨j, hjs, symm hij⟩)⟩
    exact Finset.card_sdiff_le_card_sdiff_iff.mp
      ((independent_bound neighbors h1 h2 _ hind).trans (Finset.card_le_card hsub))
  obtain ⟨f, hf, he⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective neighbors).mp hall
  exact ⟨Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩, he⟩

/-- A row (p,x,y) inserts p in the arrow x→y. The rows are in reverse
chronological order. Truncating at any numerical bound still yields a
permutation: rows beyond the bound do not change the earlier construction. -/
private theorem insertion_prefix
    (adj : ℕ → ℕ → Prop)
    (value : List (ℕ × ℕ × ℕ) → ℕ → ℕ)
    (test : (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ) → Bool)
    (start : ∀ a, value [] a = a)
    (next : ∀ r rs a, value (r :: rs) a =
      if a = r.1 then r.2.2 else if a = r.2.1 then r.1 else value rs a)
    (sound : ∀ r rs, test r rs = true →
      (∀ s ∈ rs, s.1 ≤ r.1) ∧ value rs r.1 = r.1 ∧ value rs r.2.1 = r.2.2 ∧
      r.2.2 ≤ r.1 ∧ r.2.2 ∈ (r :: rs).map Prod.fst ∧ adj r.1 r.2.2 ∧ adj r.2.1 r.1)
    (rows : List (ℕ × ℕ × ℕ))
    (valid : List.rec true (fun r rs b => b && test r rs) rows = true) (B : ℕ) :
    ∃ f : Equiv.Perm ℕ,
      ((∀ r ∈ rows, r.1 ≤ B) → ∀ a, f a = value rows a) ∧
      ∀ a ∈ rows.map Prod.fst, a ≤ B →
        f a ∈ rows.map Prod.fst ∧ f a ≤ B ∧ adj a (f a) := by
  induction rows with
  | nil => exact ⟨Equiv.refl _, fun _ a => (start a).symm, by simp⟩
  | cons r rs ih =>
    have hstep : List.rec true (fun r rs b => b && test r rs) rs = true ∧ test r rs = true := by simpa only [Bool.and_eq_true] using valid
    obtain ⟨hok, hr⟩ := hstep
    obtain ⟨old, hfull, hold⟩ := ih hok
    obtain ⟨hprev, hnew, hpivot, hy, hymem, hpy, hxp⟩ := sound r rs hr
    by_cases hB : r.1 ≤ B
    · have hval := hfull fun s hs => (hprev s hs).trans hB
      let f := (Equiv.swap r.1 r.2.1).trans old
      have hf (a : ℕ) : f a = value (r :: rs) a := by
        rw [next]
        by_cases ha : a = r.1
        · subst a
          simp [f, hval, hpivot]
        by_cases hx : a = r.2.1
        · subst a
          simp [f, ha, hval, hnew]
        · simp [f, ha, hx, Equiv.swap_apply_of_ne_of_ne ha hx, hval]
      refine ⟨f, fun _ => hf, ?_⟩
      intro a ha hab
      rw [hf, next]
      by_cases hp : a = r.1
      · subst a
        simpa using And.intro hymem (And.intro (hy.trans hB) hpy)
      by_cases hx : a = r.2.1
      · subst a
        simpa [hp] using And.intro (List.mem_cons_self (a := r.1) (l := rs.map Prod.fst))
          (And.intro hB hxp)
      · have ham : a ∈ rs.map Prod.fst := (List.mem_cons.mp ha).resolve_left hp
        obtain ⟨hm, hle, hadj⟩ := hold a ham hab
        simp only [hp, hx, if_false, ← hval, List.map_cons]
        exact ⟨List.mem_cons_of_mem _ hm, hle, hadj⟩
    · refine ⟨old, fun h => (hB (h r List.mem_cons_self)).elim, ?_⟩
      intro a ha hab
      have ham : a ∈ rs.map Prod.fst := (List.mem_cons.mp ha).resolve_left fun e => hB (e ▸ hab)
      obtain ⟨hm, hle, hadj⟩ := hold a ham hab
      exact ⟨List.mem_cons_of_mem _ hm, hle, hadj⟩

set_option maxRecDepth 8192 in
/-- Each prefix up to 4096 has a single simultaneous permutation, certified
by chronological updates to earlier permutations. -/
private theorem numeric_prefix (B : ℕ) (hB : B ≤ 4096) :
    ∃ f : Equiv.Perm ℕ, ∀ a : ℕ, a.Prime → 7 < a → a % 3 = 1 → a ≤ B →
      (f a).Prime ∧ 7 < f a ∧ f a % 3 = 1 ∧ f a ≤ B ∧ (a * f a - 2).Prime := by
  let small (a : ℕ) := decide (2 ≤ a) &&
    (List.range (a.sqrt + 1)).all (fun t => decide (t < 2 ∨ a % t ≠ 0))
  have small_ok (a : ℕ) : small a = true ↔ a.Prime := by
    simp only [small, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Nat.lt_succ_iff]
    rw [Nat.prime_def_le_sqrt]
    constructor
    · rintro ⟨ha, hf⟩
      exact ⟨ha, fun t ht hle hd => (hf t hle).elim (by omega)
        (fun h => h (Nat.mod_eq_zero_of_dvd hd))⟩
    · rintro ⟨ha, hf⟩
      refine ⟨ha, fun t hle => ?_⟩
      by_cases ht : t < 2
      · exact Or.inl (by omega)
      · exact Or.inr fun h => hf t (by omega) hle (Nat.dvd_of_mod_eq_zero h)
  let prime (a : ℕ) := if a ≤ 4096 then small a else
    decide (a < 4097 ^ 2 ∧ Nat.Coprime a (Nat.factorial 4096))
  have prime_ok (a : ℕ) (ha : prime a = true) : a.Prime := by
    by_cases h : a ≤ 4096
    · apply (small_ok a).mp
      simpa only [prime, if_pos h] using ha
    · simp only [prime, if_neg h, decide_eq_true_eq] at ha
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun d hd hda hdvd => ?_⟩
      have hs := Nat.sqrt_lt'.mpr ha.1
      have hfac : d ∣ Nat.factorial 4096 := Nat.dvd_factorial (by omega) (by omega)
      have hd1 := Nat.dvd_gcd hdvd hfac
      rw [show a.gcd (Nat.factorial 4096) = 1 from ha.2] at hd1
      have := Nat.le_of_dvd (by decide : 0 < 1) hd1
      omega
  let rows : List (ℕ × ℕ × ℕ) := [
    (4093, 4093, 4093), (4057, 2707, 3319), (4051, 4051, 4051), (4027, 2029, 1777),
    (4021, 181, 1171), (4003, 4003, 4003), (3967, 2797, 3169), (3943, 3943, 3943),
    (3931, 199, 2011), (3919, 3541, 3541), (3907, 409, 127), (3889, 2287, 2557),
    (3877, 3067, 283), (3853, 2503, 1321), (3847, 127, 379), (3823, 313, 2731),
    (3793, 163, 1483), (3769, 1429, 1609), (3739, 1657, 1447), (3733, 1861, 1861),
    (3727, 1093, 3037), (3709, 3709, 3709), (3697, 1987, 139), (3691, 601, 1759),
    (3673, 3517, 2017), (3643, 1777, 1597), (3637, 1669, 1549), (3631, 1471, 2803),
    (3613, 3163, 1627), (3607, 3607, 3607), (3583, 1201, 2521), (3571, 673, 2833),
    (3559, 2371, 1831), (3547, 2347, 1699), (3541, 3541, 3541), (3529, 379, 2161),
    (3517, 2953, 2017), (3511, 3361, 1933), (3499, 1621, 2659), (3469, 3169, 967),
    (3463, 457, 2713), (3457, 2239, 2719), (3433, 2473, 1021), (3391, 211, 769),
    (3373, 3373, 3373), (3361, 13, 1933), (3343, 2137, 2137), (3331, 3331, 3331),
    (3319, 2707, 2707), (3313, 3313, 3313), (3307, 3259, 499), (3301, 331, 31),
    (3271, 2659, 1669), (3259, 577, 499), (3253, 2857, 757), (3229, 2617, 997),
    (3217, 523, 1213), (3187, 2179, 2179), (3181, 2269, 2269), (3169, 2797, 967),
    (3163, 1297, 1627), (3121, 3121, 3121), (3109, 421, 1279), (3079, 3079, 3079),
    (3067, 1723, 283), (3061, 1531, 2371), (3049, 2647, 2647), (3037, 1093, 1723),
    (3019, 2539, 2341), (3001, 1699, 2689), (2971, 2221, 751), (2953, 2677, 2017),
    (2917, 2203, 43), (2887, 1747, 13), (2857, 859, 757), (2851, 2131, 1993),
    (2833, 673, 1033), (2803, 1471, 823), (2797, 829, 967), (2791, 283, 1453),
    (2767, 223, 2293), (2749, 2749, 2749), (2731, 313, 463), (2719, 2239, 2239),
    (2713, 457, 853), (2707, 2707, 2707), (2689, 1699, 577), (2683, 1783, 1783),
    (2677, 1663, 2017), (2671, 79, 709), (2659, 1621, 1669), (2647, 2647, 2647),
    (2617, 499, 997), (2593, 1693, 1693), (2557, 2287, 2287), (2551, 2389, 2389),
    (2539, 1129, 2341), (2521, 1201, 2281), (2503, 1321, 1321), (2473, 2341, 1021),
    (2467, 2113, 2113), (2437, 43, 883), (2389, 2389, 2389), (2383, 2053, 2053),
    (2377, 157, 1987), (2371, 1531, 1831), (2347, 37, 1699), (2341, 1129, 1021),
    (2311, 103, 1543), (2293, 223, 673), (2287, 2287, 2287), (2281, 1201, 1039),
    (2269, 2269, 2269), (2251, 1153, 1153), (2239, 2239, 2239), (2221, 1993, 751),
    (2203, 571, 43), (2179, 2179, 2179), (2161, 379, 691), (2143, 1867, 1867),
    (2137, 2137, 2137), (2131, 1381, 1993), (2113, 2113, 2113), (2089, 1327, 337),
    (2083, 1741, 1741), (2053, 2053, 2053), (2029, 1597, 1777), (2017, 1663, 643),
    (2011, 199, 181), (1999, 1489, 829), (1993, 1381, 751), (1987, 157, 139),
    (1951, 1831, 409), (1933, 13, 1093), (1879, 1117, 727), (1873, 1051, 1051),
    (1867, 1867, 1867), (1861, 1861, 1861), (1831, 1531, 409), (1801, 1231, 1231),
    (1789, 541, 619), (1783, 1783, 1783), (1777, 1597, 1597), (1759, 601, 331),
    (1753, 463, 313), (1747, 97, 13), (1741, 1741, 1741), (1723, 1093, 283),
    (1699, 37, 577), (1693, 1693, 1693), (1669, 1621, 1549), (1663, 883, 643),
    (1657, 1447, 1447), (1627, 1297, 1297), (1621, 1549, 1549), (1609, 1429, 1429),
    (1597, 1597, 1597), (1579, 1567, 1567), (1567, 1567, 1567), (1549, 1549, 1549),
    (1543, 103, 1303), (1531, 691, 409), (1489, 907, 829), (1483, 163, 661),
    (1471, 733, 823), (1459, 1069, 1069), (1453, 283, 97), (1447, 1447, 1447),
    (1429, 1429, 1429), (1423, 67, 433), (1399, 709, 151), (1381, 751, 751),
    (1327, 1063, 337), (1321, 1321, 1321), (1303, 103, 241), (1297, 1297, 1297),
    (1291, 769, 1009), (1279, 421, 421), (1249, 547, 937), (1237, 277, 37),
    (1231, 1231, 1231), (1213, 523, 523), (1201, 229, 1039), (1171, 181, 163),
    (1153, 1153, 1153), (1129, 1021, 1021), (1123, 811, 811), (1117, 727, 727),
    (1093, 13, 283), (1087, 643, 193), (1069, 1069, 1069), (1063, 367, 337),
    (1051, 1051, 1051), (1039, 229, 991), (1033, 673, 223), (1021, 1021, 1021),
    (1009, 769, 211), (997, 499, 349), (991, 229, 61), (967, 829, 109),
    (937, 547, 277), (919, 607, 607), (907, 19, 829), (883, 43, 643),
    (877, 613, 307), (859, 757, 757), (853, 457, 613), (829, 19, 109),
    (823, 733, 733), (811, 811, 811), (787, 349, 547), (769, 211, 211),
    (757, 757, 757), (751, 751, 751), (739, 307, 79), (733, 733, 733),
    (727, 727, 727), (709, 79, 151), (691, 379, 409), (673, 223, 223),
    (661, 163, 601), (643, 43, 193), (631, 31, 19), (619, 541, 541),
    (613, 457, 307), (607, 607, 607), (601, 163, 331), (577, 37, 499),
    (571, 433, 43), (547, 349, 277), (541, 541, 541), (523, 523, 523),
    (499, 37, 349), (487, 397, 439), (463, 313, 313), (457, 109, 307),
    (439, 397, 67), (433, 67, 43), (421, 421, 421), (409, 379, 127),
    (397, 73, 67), (379, 127, 127), (373, 61, 271), (367, 337, 337),
    (349, 37, 277), (337, 337, 337), (331, 163, 31), (313, 313, 313),
    (307, 109, 79), (283, 13, 97), (277, 37, 37), (271, 61, 229),
    (241, 103, 103), (229, 61, 61), (223, 223, 223), (211, 211, 211),
    (199, 151, 181), (193, 43, 73), (181, 151, 163), (163, 151, 31),
    (157, 139, 139), (151, 79, 31), (139, 139, 139), (127, 127, 127),
    (109, 19, 79), (103, 103, 103), (97, 13, 13), (79, 19, 31),
    (73, 43, 67), (67, 43, 43), (61, 61, 61), (43, 43, 43),
    (37, 37, 37), (31, 19, 19), (19, 19, 19), (13, 13, 13)]
  let value (rs : List (ℕ × ℕ × ℕ)) (a : ℕ) := (rs.findSome? fun r =>
    if a = r.1 then some r.2.2 else if a = r.2.1 then some r.1 else none).getD a
  let test (r : ℕ × ℕ × ℕ) (rs : List (ℕ × ℕ × ℕ)) :=
    (rs.all (fun s => decide (s.1 ≤ r.1))) &&
    decide (value rs r.1 = r.1 ∧ value rs r.2.1 = r.2.2 ∧
      r.2.2 ≤ r.1 ∧ r.2.2 ∈ (r :: rs).map Prod.fst) &&
    prime (r.1 * r.2.2 - 2) && prime (r.2.1 * r.1 - 2)
  have valid : List.rec true (fun r rs b => b && test r rs) rows = true := by decide +kernel
  have keys : rows.map Prod.fst =
      ((List.range 4097).filter fun a => decide (7 < a ∧ a % 3 = 1) && small a).reverse := by
    decide +kernel
  have mem_keys (a : ℕ) : a ∈ rows.map Prod.fst ↔
      a ≤ 4096 ∧ 7 < a ∧ a % 3 = 1 ∧ a.Prime := by
    rw [keys]
    simp only [List.mem_reverse, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, small_ok]
    constructor
    · rintro ⟨hl, ⟨h7, hm⟩, hp⟩
      exact ⟨by omega, h7, hm, hp⟩
    · rintro ⟨hl, h7, hm, hp⟩
      exact ⟨by omega, ⟨h7, hm⟩, hp⟩
  have start (a : ℕ) : value [] a = a := rfl
  have next (r : ℕ × ℕ × ℕ) (rs : List (ℕ × ℕ × ℕ)) (a : ℕ) :
      value (r :: rs) a = if a = r.1 then r.2.2 else if a = r.2.1 then r.1 else value rs a := by
    by_cases hp : a = r.1
    · subst a
      simp [value]
    by_cases hx : a = r.2.1
    · subst a
      simp [value, hp]
    · simp [value, hp, hx]
  have sound (r : ℕ × ℕ × ℕ) (rs : List (ℕ × ℕ × ℕ)) (h : test r rs = true) :
      (∀ s ∈ rs, s.1 ≤ r.1) ∧ value rs r.1 = r.1 ∧ value rs r.2.1 = r.2.2 ∧
      r.2.2 ≤ r.1 ∧ r.2.2 ∈ (r :: rs).map Prod.fst ∧
      (r.1 * r.2.2 - 2).Prime ∧ (r.2.1 * r.1 - 2).Prime := by
    simp only [test, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2.1, h.1.1.2.2.2.1, h.1.1.2.2.2.2,
      prime_ok _ h.1.2, prime_ok _ h.2⟩
  obtain ⟨f, _, hf⟩ := insertion_prefix (fun a b => (a * b - 2).Prime) value test start
    next sound rows valid B
  refine ⟨f, fun a hp hlo hm hle => ?_⟩
  obtain ⟨hkey, hbound, he⟩ := hf a ((mem_keys a).mpr ⟨hle.trans hB, hlo, hm, hp⟩) hle
  obtain ⟨_, hlarge, hmod, hprime⟩ := (mem_keys _).mp hkey
  exact ⟨hprime, hlarge, hmod, hbound, he⟩

theorem matched_prefix (n : ℕ) (hn : 0 < n)
    (bound : Nat.nth Nat.Prime (n-1) ≤ 4096) :
    ∃ σ : Equiv.Perm {i : Fin n // 7 < Nat.nth Nat.Prime i.val ∧ Nat.nth Nat.Prime i.val % 3 = 1},
      ∀ i, Nat.Prime (Nat.nth Nat.Prime i.val.val * Nat.nth Nat.Prime (σ i).val.val - 2) := by
  classical
  let V := {i : Fin n // 7 < Nat.nth Nat.Prime i.val ∧ Nat.nth Nat.Prime i.val % 3 = 1}
  let p (i : V) := Nat.nth Nat.Prime i.val.val
  obtain ⟨f, hf⟩ := numeric_prefix _ bound
  have hp (i : V) := hf (p i) (OMA.R_mo_315679_R1.nth_prime_prime i.val.val)
    i.property.1 i.property.2 (OMA.R_mo_315679_R1.nth_prime_strictMono.monotone (by omega))
  have val (i : V) : Nat.nth Nat.Prime (Nat.count Nat.Prime (f (p i))) = f (p i) :=
    Nat.nth_count (hp i).1
  let next (i : V) : V := ⟨⟨Nat.count Nat.Prime (f (p i)), by
    have le : Nat.count Nat.Prime (f (p i)) ≤ n - 1 :=
      OMA.R_mo_315679_R1.nth_prime_strictMono.le_iff_le.mp ((val i).trans_le (hp i).2.2.2.1)
    omega⟩, by simpa only [val] using And.intro (hp i).2.1 (hp i).2.2.1⟩
  have he (i : V) : p (next i) = f (p i) := val i
  have hinj : Function.Injective next := by
    intro i j h
    have h' := f.injective ((he i).symm.trans ((congrArg p h).trans (he j)))
    exact Subtype.ext (Fin.ext (OMA.R_mo_315679_R1.nth_prime_strictMono.injective h'))
  exact ⟨Equiv.ofBijective next ⟨hinj, Finite.surjective_of_injective hinj⟩, fun i => by
    change (p i * p (next i) - 2).Prime
    rw [he]
    exact (hp i).2.2.2.2⟩

/-- Every larger prime in the residue class has a partner no larger than itself. -/
def H1 : Prop := ∀ p : ℕ, 4096 < p → p.Prime → p % 3 = 1 →
  ∃ q : ℕ, q ≤ p ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p * q - 2).Prime

/-- An independent family with exactly one fewer neighbor has a private
neighbor, unless the family is a singleton. -/
def H2 : Prop := ∀ n : ℕ, 9 ≤ n → 4096 < Nat.nth Nat.Prime (n - 1) →
  let V := {i : Fin n // 7 < Nat.nth Nat.Prime i.val ∧ Nat.nth Nat.Prime i.val % 3 = 1}
  let p (i : V) := Nat.nth Nat.Prime i.val.val
  let neighbors (i : V) := Finset.univ.filter fun j : V => Nat.Prime (p i * p j - 2)
  ∀ s : Finset V, 2 ≤ s.card → (∀ i ∈ s, ∀ j ∈ s, j ∉ neighbors i) →
    (s.biUnion neighbors).card + 1 = s.card →
    ∃ i ∈ s, ∃ j ∈ neighbors i, ∀ k ∈ s, j ∈ neighbors k → k = i

theorem main : H1 → H2 → OMA.R_mo_315679_R1.H1 := by
  classical
  intro h1 h2 n hn
  by_cases hlarge : 4096 < Nat.nth Nat.Prime (n - 1)
  case neg => exact matched_prefix n (by omega) (by omega)
  let V := {i : Fin n // 7 < Nat.nth Nat.Prime i.val ∧ Nat.nth Nat.Prime i.val % 3 = 1}
  let p (i : V) := Nat.nth Nat.Prime i.val.val
  let t (i : V) := Finset.univ.filter fun j : V => Nat.Prime (p i * p j - 2)
  have he {i j : V} : j ∈ t i ↔ Nat.Prime (p i * p j - 2) := by simp [t]
  have hsingle (i : V) : ∃ j, j ∈ t i := by
    have hp : (p i).Prime := Nat.nth_mem_of_infinite OMA.R_mo_315679_R1.setOf_prime_infinite i.val.val
    obtain ⟨q, hle, hq7, hqp, hq3, hedge⟩ := (by
      by_cases h : p i ≤ 4096
      · obtain ⟨f, hf⟩ := numeric_prefix (p i) h
        obtain ⟨hq, hlo, hm, hle, hedge⟩ := hf _ hp i.property.1 i.property.2 le_rfl
        exact ⟨_, hle, hlo, hq, hm, hedge⟩
      · exact h1 _ (by omega) hp i.property.2 :
      ∃ q : ℕ, q ≤ p i ∧ 7 < q ∧ q.Prime ∧ q % 3 = 1 ∧ (p i * q - 2).Prime)
    have hprime := Nat.nth_count hqp
    have hindex : Nat.count Nat.Prime q ≤ i.val.val := by
      apply (Nat.nth_strictMono OMA.R_mo_315679_R1.setOf_prime_infinite).le_iff_le.mp
      exact hprime.trans_le hle
    let j : V := ⟨⟨Nat.count Nat.Prime q, by omega⟩, by simpa only [hprime] using And.intro hq7 hq3⟩
    exact ⟨j, he.mpr (by simpa only [p, j, hprime] using hedge)⟩
  have symm {i j : V} (h : j ∈ t i) : i ∈ t j := by
    apply he.mpr
    simpa only [Nat.mul_comm] using he.mp h
  obtain ⟨f, hf⟩ := perm_of_no_obstruction t hsingle (h2 n hn hlarge) symm
  exact ⟨f, fun i => he.mp (hf i)⟩

end OMA.R_mo_315679_R1_H1_R1
