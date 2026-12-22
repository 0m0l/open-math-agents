import OMAReductions.R_KotzigConjecture_kotzig_conjecture_R3

-- Step KotzigConjecture.kotzig_conjecture.R3.H1: hypothesis H1 of reduction KotzigConjecture.kotzig_conjecture.R3
-- Credit: @zepedroc
-- H1 := ∀ {V : Type} [Finite V] (T : SimpleGraph V), T.IsTree →     ∀ n : ℕ, T.edgeSet.ncard = n →     (∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧       Nonempty (T ≃g SimpleGraph.fromRel (fun u v : Fin (n + 1) =>         (u.val = 0 ∧ (v.val = 1 ∨ v.val = a + 1 ∨ v.val = a + b + 1)) ∨         (1 ≤ u.val ∧ u.val ≠ a ∧ u.val ≠ a + b ∧ v.val = u.val + 1)))) →     ∃ e : V ↪ Fin (2 * n + 1), Function.Injective (fun d : T.Dart => e d.snd - e d.fst)

-- Strategy. Write n = a + b + c. The spider on {0, ..., n} (centre 0, legs 1..a, a+1..a+b,
-- a+b+1..n) gets the labelling `lab` with values in {0, ..., 2n}: the centre gets 0 and the j-th
-- vertex of a leg (j = 2k+1 odd / j = 2k even) gets
--   first leg :  a+b-1-k        /  a+b-1+k
--   second leg:  n+k            /  n+a+b-1-k
--   third leg :  n-1-k          /  n+a+b-2+k
-- The edge joining a vertex v ≥ 1 to its parent has label difference exactly `len v` in absolute
-- value (as integers, no reduction modulo 2n+1 is needed), where `len` is a bijection of
-- {1, ..., n}:  first leg {a+b-1} ∪ [1, a-1], second leg {n} ∪ [a, a+b-2],
-- third leg {n-1} ∪ [a+b, n-2].  Hence the 2n dart differences are ±1, ..., ±n modulo 2n+1,
-- pairwise distinct: a ρ-labelling (it is not graceful, the labels run up to 2n).

namespace OMA.KotzigSpiderH1

/-- The ρ-labelling of the spider `S(a, b, c)` on `{0, ..., a + b + c}`. -/
def lab (a b c u : ℕ) : ℕ :=
  if u = 0 then 0
  else if u ≤ a then
    (if u % 2 = 1 then a + b - 1 - u / 2 else a + b - 1 + u / 2)
  else if u ≤ a + b then
    (if (u - a) % 2 = 1 then a + b + c + (u - a) / 2
     else a + b + c + a + b - 1 - (u - a) / 2)
  else
    (if (u - a - b) % 2 = 1 then a + b + c - 1 - (u - a - b) / 2
     else a + b + c + a + b - 2 + (u - a - b) / 2)

/-- The length (absolute label difference) of the edge joining `v` to its parent. -/
def len (a b c v : ℕ) : ℕ :=
  if v = 1 then a + b - 1
  else if v ≤ a then v - 1
  else if v = a + 1 then a + b + c
  else if v ≤ a + b then 2 * a + b - v
  else if v = a + b + 1 then a + b + c - 1
  else v - 2

/-- `rel a b u v`: `u` is the parent of `v` in the spider. -/
def rel (a b u v : ℕ) : Prop :=
  (u = 0 ∧ (v = 1 ∨ v = a + 1 ∨ v = a + b + 1)) ∨
    (1 ≤ u ∧ u ≠ a ∧ u ≠ a + b ∧ v = u + 1)

theorem rel_pos {a b u v : ℕ} (h : rel a b u v) : 1 ≤ v := by
  unfold rel at h
  omega

theorem rel_unique {a b u u' v : ℕ} (h : rel a b u v) (h' : rel a b u' v) : u = u' := by
  unfold rel at h h'
  omega

theorem lab_le (a b c u : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hu : u ≤ a + b + c) : lab a b c u ≤ 2 * (a + b + c) := by
  unfold lab
  split_ifs <;> omega

theorem lab_inj (a b c u v : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hu : u ≤ a + b + c) (hv : v ≤ a + b + c) (h : lab a b c u = lab a b c v) : u = v := by
  unfold lab at h
  split_ifs at h <;> omega

theorem len_bounds (a b c v : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hv1 : 1 ≤ v) (hv : v ≤ a + b + c) : 1 ≤ len a b c v ∧ len a b c v ≤ a + b + c := by
  unfold len
  split_ifs <;> omega

theorem len_inj (a b c v v' : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hv1 : 1 ≤ v) (hv : v ≤ a + b + c) (hv1' : 1 ≤ v') (hv' : v' ≤ a + b + c)
    (h : len a b c v = len a b c v') : v = v' := by
  unfold len at h
  split_ifs at h <;> omega

theorem lab_zero (a b c : ℕ) : lab a b c 0 = 0 := by
  unfold lab
  rw [if_pos rfl]

theorem lab_legA (a b c u : ℕ) (h1 : 1 ≤ u) (h2 : u ≤ a) :
    lab a b c u = if u % 2 = 1 then a + b - 1 - u / 2 else a + b - 1 + u / 2 := by
  unfold lab
  rw [if_neg (by omega), if_pos h2]

theorem lab_legB (a b c u : ℕ) (h1 : a < u) (h2 : u ≤ a + b) :
    lab a b c u = if (u - a) % 2 = 1 then a + b + c + (u - a) / 2
      else a + b + c + a + b - 1 - (u - a) / 2 := by
  unfold lab
  rw [if_neg (by omega), if_neg (by omega), if_pos h2]

theorem lab_legC (a b c u : ℕ) (h1 : a + b < u) :
    lab a b c u = if (u - a - b) % 2 = 1 then a + b + c - 1 - (u - a - b) / 2
      else a + b + c + a + b - 2 + (u - a - b) / 2 := by
  unfold lab
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- The edge from `v` to its parent `u` has label difference `len v` in absolute value. -/
theorem lab_step (a b c u v : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hv : v ≤ a + b + c) (h : rel a b u v) :
    lab a b c v = lab a b c u + len a b c v ∨ lab a b c u = lab a b c v + len a b c v := by
  unfold rel at h
  rcases h with ⟨rfl, hv0⟩ | ⟨h1, h2, h3, rfl⟩
  · rw [lab_zero]
    rcases hv0 with rfl | rfl | rfl
    · rw [lab_legA a b c 1 (le_refl 1) ha]
      unfold len
      split_ifs <;> omega
    · rw [lab_legB a b c (a + 1) (by omega) (by omega)]
      unfold len
      split_ifs <;> omega
    · rw [lab_legC a b c (a + b + 1) (by omega)]
      unfold len
      split_ifs <;> omega
  · rcases Nat.lt_or_ge u a with hA | hA
    · rw [lab_legA a b c u h1 (by omega), lab_legA a b c (u + 1) (by omega) (by omega)]
      unfold len
      split_ifs <;> omega
    · rcases Nat.lt_or_ge u (a + b) with hB | hB
      · rw [lab_legB a b c u (by omega) (by omega),
          lab_legB a b c (u + 1) (by omega) (by omega)]
        unfold len
        split_ifs <;> omega
      · rw [lab_legC a b c u (by omega), lab_legC a b c (u + 1) (by omega)]
        unfold len
        split_ifs <;> omega

theorem mod_cases (m x y : ℕ) (hx : x < 2 * m) (hy : y < 2 * m) (h : x % m = y % m) :
    x = y ∨ x = y + m ∨ y = x + m := by
  rcases Nat.lt_or_ge x m with hxm | hxm <;> rcases Nat.lt_or_ge y m with hym | hym
  · rw [Nat.mod_eq_of_lt hxm, Nat.mod_eq_of_lt hym] at h
    exact Or.inl h
  · rw [Nat.mod_eq_of_lt hxm, Nat.mod_eq_sub_mod hym, Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_sub_mod hxm, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hym] at h
    omega
  · rw [Nat.mod_eq_sub_mod hxm, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_sub_mod hym,
      Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- Distinct darts of the spider have distinct label differences modulo `2n + 1`. -/
theorem dart_core (a b c u v u' v' : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hu : u ≤ a + b + c) (hv : v ≤ a + b + c) (hu' : u' ≤ a + b + c) (hv' : v' ≤ a + b + c)
    (h1 : rel a b u v ∨ rel a b v u) (h2 : rel a b u' v' ∨ rel a b v' u')
    (h : (2 * (a + b + c) + 1 - lab a b c u + lab a b c v) % (2 * (a + b + c) + 1) =
      (2 * (a + b + c) + 1 - lab a b c u' + lab a b c v') % (2 * (a + b + c) + 1)) :
    u = u' ∧ v = v' := by
  have bu := lab_le a b c u ha hab hbc hu
  have bv := lab_le a b c v ha hab hbc hv
  have bu' := lab_le a b c u' ha hab hbc hu'
  have bv' := lab_le a b c v' ha hab hbc hv'
  have hm := mod_cases _ _ _ (by omega) (by omega) h
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · have s1 := lab_step a b c u v ha hab hbc hv h1
    have s2 := lab_step a b c u' v' ha hab hbc hv' h2
    have l1 := len_bounds a b c v ha hab hbc (rel_pos h1) hv
    have l2 := len_bounds a b c v' ha hab hbc (rel_pos h2) hv'
    have hl : len a b c v = len a b c v' := by omega
    have hvv : v = v' := len_inj a b c v v' ha hab hbc (rel_pos h1) hv (rel_pos h2) hv' hl
    subst hvv
    exact ⟨rel_unique h1 h2, rfl⟩
  · have s1 := lab_step a b c u v ha hab hbc hv h1
    have s2 := lab_step a b c v' u' ha hab hbc hu' h2
    have l1 := len_bounds a b c v ha hab hbc (rel_pos h1) hv
    have l2 := len_bounds a b c u' ha hab hbc (rel_pos h2) hu'
    have hl : len a b c v = len a b c u' := by omega
    have hvv : v = u' := len_inj a b c v u' ha hab hbc (rel_pos h1) hv (rel_pos h2) hu' hl
    subst hvv
    have huu : u = v' := rel_unique h1 h2
    subst huu
    omega
  · have s1 := lab_step a b c v u ha hab hbc hu h1
    have s2 := lab_step a b c u' v' ha hab hbc hv' h2
    have l1 := len_bounds a b c u ha hab hbc (rel_pos h1) hu
    have l2 := len_bounds a b c v' ha hab hbc (rel_pos h2) hv'
    have hl : len a b c u = len a b c v' := by omega
    have hvv : u = v' := len_inj a b c u v' ha hab hbc (rel_pos h1) hu (rel_pos h2) hv' hl
    subst hvv
    have huu : v = u' := rel_unique h1 h2
    subst huu
    omega
  · have s1 := lab_step a b c v u ha hab hbc hu h1
    have s2 := lab_step a b c v' u' ha hab hbc hu' h2
    have l1 := len_bounds a b c u ha hab hbc (rel_pos h1) hu
    have l2 := len_bounds a b c u' ha hab hbc (rel_pos h2) hu'
    have hl : len a b c u = len a b c u' := by omega
    have hvv : u = u' := len_inj a b c u u' ha hab hbc (rel_pos h1) hu (rel_pos h2) hu' hl
    subst hvv
    exact ⟨rfl, rel_unique h1 h2⟩

end OMA.KotzigSpiderH1

open OMA.KotzigSpiderH1 in
theorem OMA.solution : OMA.R_KotzigConjecture_kotzig_conjecture_R3.H1 := by
  intro V _ T _ n _ hsp
  obtain ⟨a, b, c, ha, hab, hbc, hn, ⟨φ⟩⟩ := hsp
  subst hn
  have hval : ∀ x : V, (φ x).val ≤ a + b + c := fun x => Nat.lt_succ_iff.mp (φ x).isLt
  have hlt : ∀ x : V, lab a b c (φ x).val < 2 * (a + b + c) + 1 := fun x =>
    Nat.lt_succ_of_le (lab_le a b c _ ha hab hbc (hval x))
  have hinj : Function.Injective
      (fun x : V => (⟨lab a b c (φ x).val, hlt x⟩ : Fin (2 * (a + b + c) + 1))) := by
    intro x y hxy
    have h1 : lab a b c (φ x).val = lab a b c (φ y).val := congrArg Fin.val hxy
    exact φ.injective (Fin.ext (lab_inj a b c _ _ ha hab hbc (hval x) (hval y) h1))
  refine ⟨⟨fun x => ⟨lab a b c (φ x).val, hlt x⟩, hinj⟩, ?_⟩
  intro d d' h
  have hadj : ∀ x y : V, T.Adj x y →
      rel a b (φ x).val (φ y).val ∨ rel a b (φ y).val (φ x).val := by
    intro x y hxy
    exact ((SimpleGraph.fromRel_adj _ _ _).mp (φ.map_adj_iff.mpr hxy)).2
  have h' : (2 * (a + b + c) + 1 - lab a b c (φ d.fst).val + lab a b c (φ d.snd).val) %
        (2 * (a + b + c) + 1) =
      (2 * (a + b + c) + 1 - lab a b c (φ d'.fst).val + lab a b c (φ d'.snd).val) %
        (2 * (a + b + c) + 1) := by
    have h2 := congrArg Fin.val h
    simpa [Fin.val_sub] using h2
  obtain ⟨h1, h2⟩ := dart_core a b c _ _ _ _ ha hab hbc (hval d.fst) (hval d.snd)
    (hval d'.fst) (hval d'.snd) (hadj _ _ d.adj) (hadj _ _ d'.adj) h'
  have e1 : d.fst = d'.fst := φ.injective (Fin.ext h1)
  have e2 : d.snd = d'.snd := φ.injective (Fin.ext h2)
  exact SimpleGraph.Dart.ext _ _ (Prod.ext e1 e2)
