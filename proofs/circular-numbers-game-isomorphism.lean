import OMAStatements.S_circular_numbers_game_isomorphism
import Mathlib

/-!
# Proof of `circular-numbers-game-isomorphism`

Conjecture 49 of A. Abram, N. Chapelier-Laget and C. Reutenauer,
*An order on circular permutations*, Electron. J. Combin. 28(3) (2021), #P3.31.

We establish a poset isomorphism between the `(n + 1)`-cycles `CircPerm n` under
`circStep n` and the type `A_n` numbers-game poset `Reach n` under `gameStep n`
for every `n ≥ 1`.

Each circular permutation `σ` admits a unique lifted position vector
`p : Fin (n + 1) → ℤ` such that:
1. `a ↦ (p a : ZMod (n + 1))` is a bijection whose inverse cyclic word
   `w : ZMod (n + 1) ≃ Fin (n + 1)` satisfies `σ (w i) = w (i + 1)`;
2. `∑ a, p a = (n + 1) * n / 2`;
3. `0 < p (k + 1) - p k < n + 1` for all `k + 1 < n`, and
   `0 < p (n - 1) - p n < n + 1`.

Sending `σ` to the cyclic difference vector `v i = w (i + 1) - w i` maps the
base cycle `(0 1 ... n)` to `start n`, is injective, and intertwines
`circStep n` (conjugating by `(r s)` where `σ s = r` and `r + 2 ≤ s`) with
`gameStep n` (firing `i = p s mod (n + 1)`, which increments `p s` by `1` and
decrements `p r` by `1` while preserving all three conditions). Finally,
every `(n + 1)`-cycle is reachable from `(0 1 ... n)` by strong induction on
the energy `∑ a, a * p a`.
-/

namespace CircularNumbersGameIso

open OMA.S_circular_numbers_game_isomorphism

/-!
Proof outline (using canonical lifted position vectors `p : Fin (n + 1) → ℤ`):

Each circular permutation `σ` on `{0, ..., n}` has a unique integer position function
`p : Fin (n + 1) → ℤ` such that:
1. `a ↦ (p a : ZMod (n + 1))` is a bijection whose inverse cyclic word `w : ZMod (n + 1) ≃ Fin (n + 1)`
   represents `σ`, i.e., `σ (w i) = w (i + 1)`;
2. `∑ a, p a = (n + 1) * n / 2`;
3. `0 < p (k + 1) - p k < n + 1` for all `k + 1 < n`, and `0 < p (n - 1) - p n < n + 1`.

Mapping `σ` to the cyclic difference vector `v i = w (i + 1) - w i` sends the base cycle
`(0 1 ... n)` to `start n`, is injective, intertwines `circStep n` (conjugating by `(r s)` for
`σ s = r` with `r + 2 ≤ s`) precisely with `gameStep n` (firing `i = p s mod (n + 1)`, which
increments `p s` by `1` and decrements `p r` by `1` while preserving all three conditions), and
every `(n + 1)`-cycle is reachable from `(0 1 ... n)` by induction on `∑ a, a * p a`.
-/

private structure ValidP (n : ℕ) (p : Fin (n + 1) → ℤ) : Prop where
  bij : Function.Bijective (fun a : Fin (n + 1) => (p a : ZMod (n + 1)))
  sum_eq : ∑ a : Fin (n + 1), p a = (((n + 1) * n / 2 : ℕ) : ℤ)
  step_bounds : ∀ k : ℕ, (hk : k + 1 < n) →
    0 < p ⟨k + 1, by omega⟩ - p ⟨k, by omega⟩ ∧
    p ⟨k + 1, by omega⟩ - p ⟨k, by omega⟩ < (n + 1 : ℤ)
  last_bounds : 1 ≤ n →
    0 < p ⟨n - 1, by omega⟩ - p ⟨n, by omega⟩ ∧
    p ⟨n - 1, by omega⟩ - p ⟨n, by omega⟩ < (n + 1 : ℤ)

private noncomputable def wOfP {n : ℕ} {p : Fin (n + 1) → ℤ} (hp : ValidP n p) :
    ZMod (n + 1) ≃ Fin (n + 1) :=
  (Equiv.ofBijective _ hp.bij).symm

private lemma wOfP_cast {n : ℕ} {p : Fin (n + 1) → ℤ} (hp : ValidP n p) (a : Fin (n + 1)) :
    wOfP hp (p a : ZMod (n + 1)) = a := by
  exact (Equiv.ofBijective _ hp.bij).symm_apply_apply a

private lemma cast_wOfP {n : ℕ} {p : Fin (n + 1) → ℤ} (hp : ValidP n p) (i : ZMod (n + 1)) :
    (p (wOfP hp i) : ZMod (n + 1)) = i := by
  exact (Equiv.ofBijective _ hp.bij).apply_symm_apply i

private def permOfW {n : ℕ} (w : ZMod (n + 1) ≃ Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  w.symm.trans ((Equiv.addRight (1 : ZMod (n + 1))).trans w)

private lemma permOfW_apply {n : ℕ} (w : ZMod (n + 1) ≃ Fin (n + 1)) (i : ZMod (n + 1)) :
    permOfW w (w i) = w (i + 1) := by
  simp [permOfW]

private lemma permOfW_pow_apply {n : ℕ} (w : ZMod (n + 1) ≃ Fin (n + 1))
    (i : ZMod (n + 1)) (k : ℕ) :
    (permOfW w)^[k] (w i) = w (i + (k : ZMod (n + 1))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, permOfW_apply]
    push_cast
    ring_nf

private lemma permOfW_isCircPerm {n : ℕ} (hn : 1 ≤ n) (w : ZMod (n + 1) ≃ Fin (n + 1)) :
    (permOfW w).IsCycle ∧ (permOfW w).support = Finset.univ := by
  have hne : ∀ i : ZMod (n + 1), i + 1 ≠ i := by
    intro i h
    have : Fact (1 < n + 1) := ⟨by omega⟩
    have h1 : (1 : ZMod (n + 1)) = 0 := by linear_combination h
    have := congr_arg ZMod.val h1
    rw [ZMod.val_one, ZMod.val_zero] at this
    exact one_ne_zero this
  have hsupp : (permOfW w).support = Finset.univ := by
    ext x
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    have hx : x = w (w.symm x) := (w.apply_symm_apply x).symm
    rw [hx, permOfW_apply]
    intro heq
    exact hne (w.symm x) (w.injective heq)
  refine ⟨?_, hsupp⟩
  refine ⟨w 0, ?_, ?_⟩
  · rw [permOfW_apply]
    intro heq
    exact hne 0 (w.injective heq)
  · intro y _
    refine ⟨((w.symm y).val : ℤ), ?_⟩
    rw [zpow_natCast, Equiv.Perm.coe_pow, permOfW_pow_apply]
    simp

private def vOfW {n : ℕ} (w : ZMod (n + 1) ≃ Fin (n + 1)) : ZMod (n + 1) → ℤ :=
  fun i => ((w (i + 1)).val : ℤ) - ((w i).val : ℤ)

private lemma vOfW_injective {n : ℕ} : Function.Injective (@vOfW n) := by
  intro w₁ w₂ h
  have hdiff : ∀ k : ℕ,
      ((w₁ (k : ZMod (n + 1))).val : ℤ) - ((w₁ 0).val : ℤ) =
      ((w₂ (k : ZMod (n + 1))).val : ℤ) - ((w₂ 0).val : ℤ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := congr_fun h (k : ZMod (n + 1))
      simp only [vOfW] at hk
      have hcast : ((k + 1 : ℕ) : ZMod (n + 1)) = (k : ZMod (n + 1)) + 1 := by push_cast; rfl
      rw [hcast]
      linarith
  have hall : ∀ i : ZMod (n + 1),
      ((w₁ i).val : ℤ) - ((w₂ i).val : ℤ) = ((w₁ 0).val : ℤ) - ((w₂ 0).val : ℤ) := by
    intro i
    have hi : (i.val : ZMod (n + 1)) = i := ZMod.natCast_zmod_val i
    have := hdiff i.val
    rw [hi] at this
    linarith
  obtain ⟨i₁, hi₁⟩ := w₁.surjective 0
  obtain ⟨i₂, hi₂⟩ := w₂.surjective 0
  have hle : ((w₁ 0).val : ℤ) - ((w₂ 0).val : ℤ) ≤ 0 := by
    have := hall i₁; rw [hi₁] at this; simp only [Fin.val_zero, Nat.cast_zero] at this; omega
  have hge : 0 ≤ ((w₁ 0).val : ℤ) - ((w₂ 0).val : ℤ) := by
    have := hall i₂; rw [hi₂] at this; simp only [Fin.val_zero, Nat.cast_zero] at this; omega
  have hc : ((w₁ 0).val : ℤ) - ((w₂ 0).val : ℤ) = 0 := by omega
  ext i
  have := hall i
  have : (w₁ i).val = (w₂ i).val := by omega
  exact Fin.ext this

private def swapP {n : ℕ} (p : Fin (n + 1) → ℤ) (r s : Fin (n + 1)) : Fin (n + 1) → ℤ :=
  fun a => if a = s then p a + 1 else if a = r then p a - 1 else p a

private lemma zmod_ne_zero_of_lt {n : ℕ} {d : ℤ} (h1 : 0 < d) (h2 : d < (n + 1 : ℤ)) :
    (d : ZMod (n + 1)) ≠ 0 := by
  intro h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨q, hq⟩ := h
  have hq0 : q = 0 := by
    push_cast at hq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((n : ℤ) + 1) * q ≤ -((n : ℤ) + 1) := by nlinarith
      linarith
    · have : (n : ℤ) + 1 ≤ ((n : ℤ) + 1) * q := by nlinarith
      linarith
  subst hq0
  omega

private lemma int_eq_zero_of_abs_lt_zmod_eq_zero {n : ℕ} {d : ℤ}
    (h1 : -(n + 1 : ℤ) < d) (h2 : d < (n + 1 : ℤ)) (hz : (d : ZMod (n + 1)) = 0) :
    d = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  obtain ⟨q, hq⟩ := hz
  have hq0 : q = 0 := by
    push_cast at hq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((n : ℤ) + 1) * q ≤ -((n : ℤ) + 1) := by nlinarith
      linarith
    · have : (n : ℤ) + 1 ≤ ((n : ℤ) + 1) * q := by nlinarith
      linarith
  subst hq0
  omega

private lemma swapP_valid {n : ℕ} {p : Fin (n + 1) → ℤ} (hp : ValidP n p)
    {r s : Fin (n + 1)} (hrs : r.val + 2 ≤ s.val)
    (hadj : (p r : ZMod (n + 1)) = (p s : ZMod (n + 1)) + 1) :
    ValidP n (swapP p r s) := by
  have hrne : r ≠ s := by intro h; subst h; omega
  have hcast : ∀ a : Fin (n + 1),
      (swapP p r s a : ZMod (n + 1)) =
        Equiv.swap (p s : ZMod (n + 1)) ((p s : ZMod (n + 1)) + 1) (p a : ZMod (n + 1)) := by
    intro a
    by_cases has : a = s
    · subst has; simp [swapP]
    · by_cases har : a = r
      · subst har; simp [swapP, hrne, hadj]
      · simp only [swapP, has, har, if_false]
        have h1 : (p a : ZMod (n + 1)) ≠ (p s : ZMod (n + 1)) := fun h => has (hp.bij.1 h)
        have h2 : (p a : ZMod (n + 1)) ≠ (p s : ZMod (n + 1)) + 1 := by
          rw [← hadj]; exact fun h => har (hp.bij.1 h)
        exact (Equiv.swap_apply_of_ne_of_ne h1 h2).symm
  have hbij : Function.Bijective (fun a : Fin (n + 1) => (swapP p r s a : ZMod (n + 1))) := by
    have : (fun a : Fin (n + 1) => (swapP p r s a : ZMod (n + 1))) =
        (Equiv.swap (p s : ZMod (n + 1)) ((p s : ZMod (n + 1)) + 1)) ∘
        (fun a : Fin (n + 1) => (p a : ZMod (n + 1))) := funext hcast
    rw [this]
    exact (Equiv.bijective _).comp hp.bij
  have hsum : ∑ a : Fin (n + 1), swapP p r s a = (((n + 1) * n / 2 : ℕ) : ℤ) := by
    rw [← hp.sum_eq]
    have hdiff : ∀ a : Fin (n + 1),
        swapP p r s a - p a = (if a = s then (1 : ℤ) else 0) - (if a = r then (1 : ℤ) else 0) := by
      intro a
      by_cases has : a = s
      · subst has; simp [swapP, hrne.symm]
      · by_cases har : a = r
        · subst har; simp [swapP, hrne]
        · simp [swapP, has, har]
    have : ∑ a : Fin (n + 1), (swapP p r s a - p a) = 0 := by
      simp_rw [hdiff]
      simp [Finset.sum_sub_distrib]
    linarith [Finset.sum_sub_distrib (s := Finset.univ) (f := swapP p r s) (g := p)]
  have hpair : ∀ x y : Fin (n + 1), x ≠ y →
      ¬(x = r ∧ y = s) → ¬(x = s ∧ y = r) →
      0 < p x - p y → p x - p y < (n + 1 : ℤ) →
      0 < swapP p r s x - swapP p r s y ∧ swapP p r s x - swapP p r s y < (n + 1 : ℤ) := by
    intro x y hxy h1 h2 hlt hgt
    have hdelta : -1 ≤ (swapP p r s x - swapP p r s y) - (p x - p y) ∧
        (swapP p r s x - swapP p r s y) - (p x - p y) ≤ 1 := by
      dsimp only [swapP]
      split_ifs <;> simp_all
    have h0 : swapP p r s x - swapP p r s y ≠ 0 := by
      intro hz
      have : (swapP p r s x : ZMod (n + 1)) = (swapP p r s y : ZMod (n + 1)) := by
        have := congr_arg (fun t : ℤ => (t : ZMod (n + 1))) (sub_eq_zero.mp hz)
        exact this
      exact hxy (hbij.1 this)
    have hn1 : swapP p r s x - swapP p r s y ≠ (n + 1 : ℤ) := by
      intro hz
      have hx : swapP p r s x = swapP p r s y + (n + 1 : ℤ) := by omega
      have : (swapP p r s x : ZMod (n + 1)) = (swapP p r s y : ZMod (n + 1)) := by
        have := congr_arg (fun t : ℤ => (t : ZMod (n + 1))) hx
        simpa using this
      exact hxy (hbij.1 this)
    omega
  refine ⟨hbij, hsum, ?_, ?_⟩
  · intro k hk
    have hb := hp.step_bounds k hk
    exact hpair ⟨k + 1, by omega⟩ ⟨k, by omega⟩
      (by intro h; simp [Fin.ext_iff] at h)
      (by rintro ⟨h1, h2⟩; simp [Fin.ext_iff] at h1 h2; omega)
      (by rintro ⟨h1, h2⟩; simp [Fin.ext_iff] at h1 h2; omega)
      hb.1 hb.2
  · intro hn
    have hb := hp.last_bounds hn
    exact hpair ⟨n - 1, by omega⟩ ⟨n, by omega⟩
      (by intro h; simp [Fin.ext_iff] at h; omega)
      (by rintro ⟨h1, h2⟩; simp [Fin.ext_iff] at h1 h2; omega)
      (by rintro ⟨h1, h2⟩; simp [Fin.ext_iff] at h1 h2; omega)
      hb.1 hb.2

private lemma wOfP_swapP {n : ℕ} {p : Fin (n + 1) → ℤ} (hp : ValidP n p)
    {r s : Fin (n + 1)} (hrs : r.val + 2 ≤ s.val)
    (hadj : (p r : ZMod (n + 1)) = (p s : ZMod (n + 1)) + 1)
    (j : ZMod (n + 1)) :
    wOfP (swapP_valid hp hrs hadj) j =
      wOfP hp (Equiv.swap (p s : ZMod (n + 1)) ((p s : ZMod (n + 1)) + 1) j) := by
  set hp' := swapP_valid hp hrs hadj
  set i := (p s : ZMod (n + 1))
  have hrne : r ≠ s := by intro h; subst h; omega
  have hcast : ∀ a : Fin (n + 1),
      (swapP p r s a : ZMod (n + 1)) = Equiv.swap i (i + 1) (p a : ZMod (n + 1)) := by
    intro a
    by_cases has : a = s
    · subst has; simp [swapP, i]
    · by_cases har : a = r
      · subst har; simp [swapP, hrne, hadj, i]
      · simp only [swapP, has, har, if_false]
        have h1 : (p a : ZMod (n + 1)) ≠ i := fun h => has (hp.bij.1 h)
        have h2 : (p a : ZMod (n + 1)) ≠ i + 1 := by
          rw [← hadj]; exact fun h => har (hp.bij.1 h)
        exact (Equiv.swap_apply_of_ne_of_ne h1 h2).symm
  apply hp'.bij.1
  change (swapP p r s (wOfP hp' j) : ZMod (n + 1)) =
    (swapP p r s (wOfP hp (Equiv.swap i (i + 1) j)) : ZMod (n + 1))
  rw [cast_wOfP, hcast, cast_wOfP, Equiv.swap_apply_self]

private lemma zmod_ne_add1 {n : ℕ} (hn : 1 ≤ n) (i : ZMod (n + 1)) : i + 1 ≠ i := by
  intro h
  have : Fact (1 < n + 1) := ⟨by omega⟩
  have h1 : (1 : ZMod (n + 1)) = 0 := by linear_combination h
  have := congr_arg ZMod.val h1
  rw [ZMod.val_one, ZMod.val_zero] at this
  exact one_ne_zero this

private lemma zmod_add1_ne_sub1 {n : ℕ} (hn : 2 ≤ n) (i : ZMod (n + 1)) : i + 1 ≠ i - 1 := by
  intro h
  have h1 : ((2 : ℕ) : ZMod (n + 1)) = 0 := by push_cast; linear_combination h
  have h2 : (2 : ℕ) % (n + 1) = 0 := by
    have := congr_arg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_zero] at this
    exact this
  rw [Nat.mod_eq_of_lt (by omega)] at h2; omega

private lemma permOfW_swapP {n : ℕ} {p : Fin (n + 1) → ℤ} (hp : ValidP n p)
    {r s : Fin (n + 1)} (hrs : r.val + 2 ≤ s.val)
    (hadj : (p r : ZMod (n + 1)) = (p s : ZMod (n + 1)) + 1) :
    permOfW (wOfP (swapP_valid hp hrs hadj)) =
      Equiv.swap r s * permOfW (wOfP hp) * Equiv.swap r s := by
  have hn2 : 2 ≤ n := by omega
  set i := (p s : ZMod (n + 1))
  set w := wOfP hp
  set w' := wOfP (swapP_valid hp hrs hadj)
  have hws : w i = s := wOfP_cast hp s
  have hwr : w (i + 1) = r := by rw [← hadj]; exact wOfP_cast hp r
  have hw' : ∀ j, w' j = w (Equiv.swap i (i + 1) j) := wOfP_swapP hp hrs hadj
  have hi_ne_add1 : i + 1 ≠ i := zmod_ne_add1 (by omega) i
  have hi_ne_sub1 : i - 1 ≠ i := fun h => hi_ne_add1 (by linear_combination -h)
  have hi_add1_ne_sub1 : i + 1 ≠ i - 1 := zmod_add1_ne_sub1 hn2 i
  have hstep : ∀ j : ZMod (n + 1),
      permOfW w' (w j) = (Equiv.swap r s * permOfW w * Equiv.swap r s) (w j) := by
    intro j
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    by_cases hji : j = i
    · subst hji
      rw [hws, Equiv.swap_apply_right, ← hwr, permOfW_apply]
      have h1 : w' (i + 1) = w i := by rw [hw', Equiv.swap_apply_right]
      have h2 : w' (i + 1 + 1) = w (i + 1 + 1) := by
        rw [hw', Equiv.swap_apply_of_ne_of_ne]
        · intro h; exact hi_add1_ne_sub1 (by linear_combination h)
        · intro h; exact hi_ne_add1 (by linear_combination h)
      rw [← hws, ← h1, permOfW_apply, h2]
      have hne_r : w (i + 1 + 1) ≠ r := by
        rw [← hwr]; intro h
        exact hi_ne_add1 (by linear_combination w.injective h)
      have hne_s : w (i + 1 + 1) ≠ s := by
        rw [← hws]; intro h
        exact hi_add1_ne_sub1 (by linear_combination w.injective h)
      rw [h1, hws, hwr]
      exact (Equiv.swap_apply_of_ne_of_ne hne_r hne_s).symm
    · by_cases hji1 : j = i + 1
      · subst hji1
        rw [hwr, Equiv.swap_apply_left, ← hws, permOfW_apply, hwr]
        have h1 : w' i = w (i + 1) := by rw [hw', Equiv.swap_apply_left]
        have h2 : w' (i + 1) = w i := by rw [hw', Equiv.swap_apply_right]
        rw [← hwr, ← h1, permOfW_apply, h2, hws, Equiv.swap_apply_left]
      · by_cases hjm1 : j = i - 1
        · subst hjm1
          have hne_r : w (i - 1) ≠ r := fun h => hi_add1_ne_sub1 (w.injective (h.trans hwr.symm)).symm
          have hne_s : w (i - 1) ≠ s := fun h => hi_ne_sub1 (w.injective (h.trans hws.symm))
          rw [Equiv.swap_apply_of_ne_of_ne hne_r hne_s, permOfW_apply]
          have h1 : w' (i - 1) = w (i - 1) := by
            rw [hw', Equiv.swap_apply_of_ne_of_ne hi_ne_sub1 hi_add1_ne_sub1.symm]
          have h2 : w' i = w (i + 1) := by rw [hw', Equiv.swap_apply_left]
          rw [← h1, permOfW_apply, show i - 1 + 1 = i by ring, h2, hws, hwr,
            Equiv.swap_apply_right]
        · have hne_r : w j ≠ r := fun h => hji1 (w.injective (h.trans hwr.symm))
          have hne_s : w j ≠ s := fun h => hji (w.injective (h.trans hws.symm))
          have hj1_ne_i : j + 1 ≠ i := fun h => hjm1 (by linear_combination h)
          have hj1_ne_i1 : j + 1 ≠ i + 1 := fun h => hji (by linear_combination h)
          have h1 : w' j = w j := by rw [hw', Equiv.swap_apply_of_ne_of_ne hji hji1]
          have h2 : w' (j + 1) = w (j + 1) := by rw [hw', Equiv.swap_apply_of_ne_of_ne hj1_ne_i hj1_ne_i1]
          rw [Equiv.swap_apply_of_ne_of_ne hne_r hne_s, permOfW_apply, ← h1, permOfW_apply, h2]
          have hne_r' : w (j + 1) ≠ r := fun h => hj1_ne_i1 (w.injective (h.trans hwr.symm))
          have hne_s' : w (j + 1) ≠ s := fun h => hj1_ne_i (w.injective (h.trans hws.symm))
          exact (Equiv.swap_apply_of_ne_of_ne hne_r' hne_s').symm
  ext x
  obtain ⟨j, rfl⟩ := w.surjective x
  exact congr_arg Fin.val (hstep j)

private lemma vOfW_swapP {n : ℕ} {p : Fin (n + 1) → ℤ} (hp : ValidP n p)
    {r s : Fin (n + 1)} (hrs : r.val + 2 ≤ s.val)
    (hadj : (p r : ZMod (n + 1)) = (p s : ZMod (n + 1)) + 1) :
    vOfW (wOfP (swapP_valid hp hrs hadj)) = fire n (p s : ZMod (n + 1)) (vOfW (wOfP hp)) := by
  have hn2 : 2 ≤ n := by omega
  set i := (p s : ZMod (n + 1))
  set w := wOfP hp
  set w' := wOfP (swapP_valid hp hrs hadj)
  have hw' : ∀ j, w' j = w (Equiv.swap i (i + 1) j) := wOfP_swapP hp hrs hadj
  have hi_ne_add1 : i + 1 ≠ i := zmod_ne_add1 (by omega) i
  have hi_ne_sub1 : i - 1 ≠ i := fun h => hi_ne_add1 (by linear_combination -h)
  have hi_add1_ne_sub1 : i + 1 ≠ i - 1 := zmod_add1_ne_sub1 hn2 i
  funext j
  simp only [vOfW, fire, cartan]
  by_cases hji : j = i
  · subst hji
    simp [hi_ne_add1.symm, hi_ne_sub1.symm, hw']
    try ring
  · by_cases hji1 : j = i + 1
    · subst hji1
      have h2_ne_i : i + 1 + 1 ≠ i := fun h => hi_add1_ne_sub1 (by linear_combination h)
      have h2_ne_i1 : i + 1 + 1 ≠ i + 1 := fun h => hi_ne_add1 (by linear_combination h)
      simp [hi_ne_add1, hi_add1_ne_sub1, hw',
        Equiv.swap_apply_of_ne_of_ne h2_ne_i h2_ne_i1]
      try ring
    · by_cases hjm1 : j = i - 1
      · subst hjm1
        simp [hi_ne_sub1, hi_add1_ne_sub1.symm, hw',
          Equiv.swap_apply_of_ne_of_ne hi_ne_sub1 hi_add1_ne_sub1.symm]
        try ring
      · have hj1_ne_i : j + 1 ≠ i := fun h => hjm1 (by linear_combination h)
        have hj1_ne_i1 : j + 1 ≠ i + 1 := fun h => hji (by linear_combination h)
        simp [hji, hji1, hjm1, hw',
          Equiv.swap_apply_of_ne_of_ne hji hji1,
          Equiv.swap_apply_of_ne_of_ne hj1_ne_i hj1_ne_i1]

private lemma exists_w_of_circPerm {n : ℕ} (hn : 1 ≤ n) (σ : CircPerm n) :
    ∃ w : ZMod (n + 1) ≃ Fin (n + 1), permOfW w = σ.1 := by
  have hcard_supp : σ.1.support.card = n + 1 := by
    rw [σ.2.2]; simp
  have hord : orderOf σ.1 = n + 1 := by
    rw [σ.2.1.orderOf, hcard_supp]
  let f : ZMod (n + 1) → Fin (n + 1) := fun i => σ.1^[i.val] 0
  have hpow : ∀ k : ℕ, σ.1^[k] 0 = f (k : ZMod (n + 1)) := by
    intro k
    dsimp only [f]
    rw [ZMod.val_natCast]
    have : σ.1 ^ k = σ.1 ^ (k % (n + 1)) := by
      have hp := pow_mod_orderOf σ.1 k
      rw [hord] at hp
      exact hp.symm
    simpa [Equiv.Perm.coe_pow] using congr_arg (fun e : Equiv.Perm (Fin (n + 1)) => e 0) this
  have hsurj : Function.Surjective f := by
    intro y
    have h0 : (0 : Fin (n + 1)) ∈ σ.1.support := by rw [σ.2.2]; simp
    have hy : y ∈ σ.1.support := by rw [σ.2.2]; simp
    have hsc : σ.1.SameCycle 0 y :=
      σ.2.1.sameCycle (Equiv.Perm.mem_support.mp h0) (Equiv.Perm.mem_support.mp hy)
    obtain ⟨m, hm⟩ := hsc
    have hm' : σ.1 ^ m = σ.1 ^ (m % ((n + 1 : ℕ) : ℤ)) := by
      have hp := zpow_mod_orderOf σ.1 m
      rw [hord] at hp
      exact hp.symm
    have hnn : 0 ≤ m % ((n + 1 : ℕ) : ℤ) := Int.emod_nonneg m (by omega)
    let k : ℕ := (m % ((n + 1 : ℕ) : ℤ)).toNat
    have hk : (k : ℤ) = m % ((n + 1 : ℕ) : ℤ) := Int.toNat_of_nonneg hnn
    refine ⟨(k : ZMod (n + 1)), ?_⟩
    rw [← hpow k, ← Equiv.Perm.coe_pow, ← zpow_natCast, hk, ← hm', hm]
  have hcard : Fintype.card (ZMod (n + 1)) = Fintype.card (Fin (n + 1)) := by simp
  have hbij : Function.Bijective f := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩
  refine ⟨Equiv.ofBijective f hbij, ?_⟩
  ext x
  obtain ⟨i, rfl⟩ := (Equiv.ofBijective f hbij).surjective x
  have h1 := permOfW_apply (Equiv.ofBijective f hbij) i
  have h2 : σ.1 (f i) = f (i + 1) := by
    have : f (i + 1) = f ((i.val + 1 : ℕ) : ZMod (n + 1)) := by
      congr 1; push_cast; simp
    rw [this, ← hpow (i.val + 1), Function.iterate_succ_apply']
  exact congr_arg Fin.val (h1.trans h2.symm)

private def qNat {n : ℕ} (w : ZMod (n + 1) ≃ Fin (n + 1)) : ℕ → ℤ
  | 0 => 0
  | k + 1 => qNat w k +
      if h : k + 1 < n then
        ((w.symm ⟨k + 1, by omega⟩ - w.symm ⟨k, by omega⟩).val : ℤ)
      else 0

private lemma qNat_cast {n : ℕ} (_hn : 1 ≤ n) (w : ZMod (n + 1) ≃ Fin (n + 1)) :
    ∀ k : ℕ, (hk : k < n) →
      (qNat w k : ZMod (n + 1)) = w.symm ⟨k, by omega⟩ - w.symm 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [qNat]
  | succ k ih =>
    intro hk
    simp only [qNat, hk, ↓reduceDIte, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [ih (by omega)]
    ring

private lemma validP_exists {n : ℕ} (hn : 1 ≤ n) (σ : CircPerm n) :
    ∃ (p : Fin (n + 1) → ℤ) (hp : ValidP n p), permOfW (wOfP hp) = σ.1 := by
  obtain ⟨w, hw⟩ := exists_w_of_circPerm hn σ
  let q : Fin (n + 1) → ℤ := fun a =>
    if a.val < n then qNat w a.val
    else qNat w (n - 1) - ((w.symm ⟨n - 1, by omega⟩ - w.symm ⟨n, by omega⟩).val : ℤ)
  have hq_cast : ∀ a : Fin (n + 1), (q a : ZMod (n + 1)) = w.symm a - w.symm 0 := by
    intro a
    by_cases ha : a.val < n
    · simp only [q, ha, ↓reduceIte]
      exact qNat_cast hn w a.val ha
    · have han : a = ⟨n, by omega⟩ := Fin.ext (by have := a.isLt; simp only; omega)
      rw [han]
      simp only [lt_irrefl, ↓reduceIte, q, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [qNat_cast hn w (n - 1) (by omega)]
      ring
  have hsum_dvd : ((n + 1 : ℕ) : ℤ) ∣ (((n + 1) * n / 2 : ℕ) : ℤ) - ∑ a : Fin (n + 1), q a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [Int.cast_sub, Int.cast_sum]
    have hsum_q : ∑ a : Fin (n + 1), (q a : ZMod (n + 1)) =
        ∑ a : Fin (n + 1), (w.symm a - w.symm 0) :=
      Finset.sum_congr rfl fun a _ => hq_cast a
    rw [hsum_q]
    have hshift : ∑ a : Fin (n + 1), (w.symm a - w.symm 0) =
        ∑ i : ZMod (n + 1), i := by
      have : ∑ a : Fin (n + 1), (w.symm a - w.symm 0) =
          ∑ i : ZMod (n + 1), (i - w.symm 0) :=
        Equiv.sum_comp w.symm (fun i => i - w.symm 0)
      rw [this]
      exact Equiv.sum_comp (Equiv.subRight (w.symm 0)) id
    rw [hshift]
    have hzsum : ∑ i : ZMod (n + 1), i = (((n + 1) * n / 2 : ℕ) : ZMod (n + 1)) := by
      let ef : Fin (n + 1) ≃ ZMod (n + 1) :=
        Equiv.ofBijective (fun k : Fin (n + 1) => (k.val : ZMod (n + 1))) <| by
          refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
          intro a b hab
          have := congr_arg ZMod.val hab
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt,
            Nat.mod_eq_of_lt b.isLt] at this
          exact Fin.ext this
      have he : ∑ i : ZMod (n + 1), i = ∑ k : Fin (n + 1), (k.val : ZMod (n + 1)) :=
        (Equiv.sum_comp ef (fun i : ZMod (n + 1) => i)).symm
      rw [he, Fin.sum_univ_eq_sum_range (fun k : ℕ => (k : ZMod (n + 1))) (n + 1),
        ← Nat.cast_sum, Finset.sum_range_id]
      simp
    rw [hzsum, Int.cast_natCast, sub_self]
  obtain ⟨s, hs⟩ := hsum_dvd
  let p : Fin (n + 1) → ℤ := fun a => q a + s
  have hp_cast : ∀ a : Fin (n + 1),
      (p a : ZMod (n + 1)) = w.symm a - w.symm 0 + (s : ZMod (n + 1)) := by
    intro a
    simp only [p, Int.cast_add, hq_cast]
  have hbij : Function.Bijective (fun a : Fin (n + 1) => (p a : ZMod (n + 1))) := by
    let e : Fin (n + 1) ≃ ZMod (n + 1) :=
      w.symm.trans (Equiv.addRight (-w.symm 0 + (s : ZMod (n + 1))))
    have he : (fun a : Fin (n + 1) => (p a : ZMod (n + 1))) = e := by
      funext a
      rw [hp_cast]
      dsimp [e]
      ring
    rw [he]
    exact e.bijective
  have hsum : ∑ a : Fin (n + 1), p a = (((n + 1) * n / 2 : ℕ) : ℤ) := by
    simp only [p, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    linarith
  have hstep : ∀ k : ℕ, (hk : k + 1 < n) →
      0 < p ⟨k + 1, by omega⟩ - p ⟨k, by omega⟩ ∧
      p ⟨k + 1, by omega⟩ - p ⟨k, by omega⟩ < (n + 1 : ℤ) := by
    intro k hk
    have h1 : k < n := by omega
    simp only [p, q, hk, h1, ↓reduceIte, qNat, ↓reduceDIte]
    have hdiff_ne : w.symm ⟨k + 1, by omega⟩ - w.symm ⟨k, by omega⟩ ≠ 0 := by
      intro hz
      have := w.symm.injective (sub_eq_zero.mp hz)
      simp [Fin.ext_iff] at this
    have hpos : 0 < (w.symm ⟨k + 1, by omega⟩ - w.symm ⟨k, by omega⟩).val :=
      Nat.pos_of_ne_zero (fun h => hdiff_ne ((ZMod.val_eq_zero _).mp h))
    have hlt : (w.symm ⟨k + 1, by omega⟩ - w.symm ⟨k, by omega⟩).val < n + 1 := ZMod.val_lt _
    omega
  have hlast : 1 ≤ n →
      0 < p ⟨n - 1, by omega⟩ - p ⟨n, by omega⟩ ∧
      p ⟨n - 1, by omega⟩ - p ⟨n, by omega⟩ < (n + 1 : ℤ) := by
    intro _
    have h1 : n - 1 < n := by omega
    have h2 : ¬(n < n) := by omega
    simp only [p, q, h1, h2, ↓reduceIte]
    have hdiff_ne : w.symm ⟨n - 1, by omega⟩ - w.symm ⟨n, by omega⟩ ≠ 0 := by
      intro hz
      have := w.symm.injective (sub_eq_zero.mp hz)
      simp [Fin.ext_iff] at this
      omega
    have hpos : 0 < (w.symm ⟨n - 1, by omega⟩ - w.symm ⟨n, by omega⟩).val :=
      Nat.pos_of_ne_zero (fun h => hdiff_ne ((ZMod.val_eq_zero _).mp h))
    have hlt : (w.symm ⟨n - 1, by omega⟩ - w.symm ⟨n, by omega⟩).val < n + 1 := ZMod.val_lt _
    omega
  let hp : ValidP n p := ⟨hbij, hsum, hstep, hlast⟩
  refine ⟨p, hp, ?_⟩
  have hw_eq : ∀ j : ZMod (n + 1), wOfP hp j = w (j + w.symm 0 - (s : ZMod (n + 1))) := by
    intro j
    apply hp.bij.1
    change (p (wOfP hp j) : ZMod (n + 1)) = (p (w (j + w.symm 0 - (s : ZMod (n + 1)))) : ZMod (n + 1))
    rw [cast_wOfP, hp_cast]
    simp
    ring
  rw [← hw]
  ext x
  obtain ⟨j, rfl⟩ := (wOfP hp).surjective x
  rw [permOfW_apply, hw_eq, hw_eq]
  rw [show j + 1 + w.symm 0 - (s : ZMod (n + 1)) = (j + w.symm 0 - (s : ZMod (n + 1))) + 1 by ring]
  exact congr_arg Fin.val (permOfW_apply w _).symm

private lemma validP_unique {n : ℕ} (hn : 1 ≤ n) {p₁ p₂ : Fin (n + 1) → ℤ}
    (hp₁ : ValidP n p₁) (hp₂ : ValidP n p₂)
    (hperm : permOfW (wOfP hp₁) = permOfW (wOfP hp₂)) : p₁ = p₂ := by
  set c : ZMod (n + 1) := (p₂ 0 : ZMod (n + 1)) - (p₁ 0 : ZMod (n + 1))
  have hc : ∀ a : Fin (n + 1), (p₂ a : ZMod (n + 1)) = (p₁ a : ZMod (n + 1)) + c := by
    intro a
    set k : ℕ := ((p₁ a : ZMod (n + 1)) - (p₁ 0 : ZMod (n + 1))).val
    have hk : (k : ZMod (n + 1)) = (p₁ a : ZMod (n + 1)) - (p₁ 0 : ZMod (n + 1)) :=
      ZMod.natCast_zmod_val _
    have h1 : (permOfW (wOfP hp₁))^[k] 0 = a := by
      rw [← wOfP_cast hp₁ 0, permOfW_pow_apply, hk]
      have : (p₁ 0 : ZMod (n + 1)) + ((p₁ a : ZMod (n + 1)) - (p₁ 0 : ZMod (n + 1))) =
          (p₁ a : ZMod (n + 1)) := by ring
      rw [this, wOfP_cast]
    have h2 : (permOfW (wOfP hp₂))^[k] 0 = wOfP hp₂ ((p₂ 0 : ZMod (n + 1)) + (k : ZMod (n + 1))) := by
      have h0 : wOfP hp₂ (p₂ 0 : ZMod (n + 1)) = 0 := wOfP_cast hp₂ 0
      rw [← h0, permOfW_pow_apply, h0]
    have ha : a = wOfP hp₂ ((p₂ 0 : ZMod (n + 1)) + (k : ZMod (n + 1))) := by
      rw [← h1, hperm, h2]
    have hpa : (p₂ a : ZMod (n + 1)) = (p₂ 0 : ZMod (n + 1)) + (k : ZMod (n + 1)) := by
      calc (p₂ a : ZMod (n + 1))
          = (p₂ (wOfP hp₂ ((p₂ 0 : ZMod (n + 1)) + (k : ZMod (n + 1)))) : ZMod (n + 1)) := by
            rw [← ha]
        _ = (p₂ 0 : ZMod (n + 1)) + (k : ZMod (n + 1)) := cast_wOfP hp₂ _
    rw [hpa, hk]
    ring
  have hpair_eq : ∀ x y : Fin (n + 1),
      0 < p₁ x - p₁ y → p₁ x - p₁ y < (n + 1 : ℤ) →
      0 < p₂ x - p₂ y → p₂ x - p₂ y < (n + 1 : ℤ) →
      p₂ x - p₁ x = p₂ y - p₁ y := by
    intro x y h1l h1r h2l h2r
    have hz : (((p₂ x - p₁ x) - (p₂ y - p₁ y) : ℤ) : ZMod (n + 1)) = 0 := by
      push_cast; rw [hc x, hc y]; ring
    have heq := int_eq_zero_of_abs_lt_zmod_eq_zero (by omega) (by omega) hz
    omega
  have hd_lt : ∀ k : ℕ, (hk : k < n) →
      p₂ ⟨k, by omega⟩ - p₁ ⟨k, by omega⟩ = p₂ 0 - p₁ 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hb1 := hp₁.step_bounds k hk
      have hb2 := hp₂.step_bounds k hk
      rw [hpair_eq ⟨k + 1, by omega⟩ ⟨k, by omega⟩ hb1.1 hb1.2 hb2.1 hb2.2]
      exact ih (by omega)
  have hd_all : ∀ a : Fin (n + 1), p₂ a - p₁ a = p₂ 0 - p₁ 0 := by
    intro a
    by_cases ha : a.val < n
    · exact hd_lt a.val ha
    · have han : a = ⟨n, by omega⟩ := Fin.ext (by have := a.isLt; simp only; omega)
      rw [han]
      have hb1 := hp₁.last_bounds hn
      have hb2 := hp₂.last_bounds hn
      have := hpair_eq ⟨n - 1, by omega⟩ ⟨n, by omega⟩ hb1.1 hb1.2 hb2.1 hb2.2
      rw [← this]
      exact hd_lt (n - 1) (by omega)
  have hsum : ∑ a : Fin (n + 1), (p₂ a - p₁ a) = 0 := by
    rw [Finset.sum_sub_distrib, hp₁.sum_eq, hp₂.sum_eq, sub_self]
  have hd_zero : p₂ 0 - p₁ 0 = 0 := by
    simp_rw [hd_all] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hpos : (n + 1 : ℤ) ≠ 0 := by omega
    exact (mul_eq_zero.mp hsum).resolve_left hpos
  funext a
  have := hd_all a
  omega

private noncomputable def pOf {n : ℕ} (hn : 1 ≤ n) (σ : CircPerm n) : Fin (n + 1) → ℤ :=
  (validP_exists hn σ).choose

private lemma pOf_valid {n : ℕ} (hn : 1 ≤ n) (σ : CircPerm n) : ValidP n (pOf hn σ) :=
  (validP_exists hn σ).choose_spec.1

private lemma pOf_perm {n : ℕ} (hn : 1 ≤ n) (σ : CircPerm n) :
    permOfW (wOfP (pOf_valid hn σ)) = σ.1 :=
  (validP_exists hn σ).choose_spec.2

private lemma pOf_unique {n : ℕ} (hn : 1 ≤ n) (σ : CircPerm n)
    {p : Fin (n + 1) → ℤ} (hp : ValidP n p) (hperm : permOfW (wOfP hp) = σ.1) :
    p = pOf hn σ :=
  validP_unique hn hp (pOf_valid hn σ) (hperm.trans (pOf_perm hn σ).symm)

private noncomputable def valOf {n : ℕ} (hn : 1 ≤ n) (σ : CircPerm n) : ZMod (n + 1) → ℤ :=
  vOfW (wOfP (pOf_valid hn σ))

private lemma valOf_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (valOf hn) := by
  intro σ τ h
  have hw : wOfP (pOf_valid hn σ) = wOfP (pOf_valid hn τ) := vOfW_injective h
  apply Subtype.ext
  rw [← pOf_perm hn σ, ← pOf_perm hn τ, hw]

private lemma circStep_to_gameStep {n : ℕ} (hn : 1 ≤ n) {σ τ : CircPerm n}
    (h : circStep n σ τ) : gameStep n (valOf hn σ) (valOf hn τ) := by
  obtain ⟨r, s, hrs, hsr, hτ⟩ := h
  set p := pOf hn σ
  set hp := pOf_valid hn σ
  set i := (p s : ZMod (n + 1))
  have hws : wOfP hp i = s := wOfP_cast hp s
  have hwr : wOfP hp (i + 1) = r := by
    have := permOfW_apply (wOfP hp) i
    rw [pOf_perm hn σ, hws, hsr] at this
    exact this.symm
  have hadj : (p r : ZMod (n + 1)) = i + 1 := by
    rw [← hwr, cast_wOfP]
  have hvi : valOf hn σ i < -1 := by
    simp only [valOf, vOfW, hws, hwr]
    omega
  have hp' := swapP_valid hp hrs hadj
  have hperm' : permOfW (wOfP hp') = τ.1 := by
    rw [permOfW_swapP hp hrs hadj, pOf_perm hn σ, hτ]
  have heq : swapP p r s = pOf hn τ := pOf_unique hn τ hp' hperm'
  refine ⟨i, hvi, ?_⟩
  have hveq : valOf hn τ = vOfW (wOfP hp') := by
    unfold valOf
    congr 1
    ext j
    have : pOf hn τ = swapP p r s := heq.symm
    have hw_eq : ∀ q₁ q₂ (hq₁ : ValidP n q₁) (hq₂ : ValidP n q₂), q₁ = q₂ →
        wOfP hq₁ = wOfP hq₂ := by
      rintro q₁ _ hq₁ hq₂ rfl; rfl
    rw [hw_eq _ _ (pOf_valid hn τ) hp' this]
  rw [hveq, vOfW_swapP hp hrs hadj]
  rfl

private lemma gameStep_to_circStep {n : ℕ} (hn : 1 ≤ n) {σ : CircPerm n}
    {v' : ZMod (n + 1) → ℤ} (h : gameStep n (valOf hn σ) v') :
    ∃ τ : CircPerm n, circStep n σ τ ∧ valOf hn τ = v' := by
  obtain ⟨i, hvi, rfl⟩ := h
  set p := pOf hn σ
  set hp := pOf_valid hn σ
  set s := wOfP hp i
  set r := wOfP hp (i + 1)
  have hrs : r.val + 2 ≤ s.val := by
    simp only [valOf, vOfW] at hvi
    omega
  have hsr : σ.1 s = r := by
    have := permOfW_apply (wOfP hp) i
    rw [pOf_perm hn σ] at this
    exact this
  have hpi : (p s : ZMod (n + 1)) = i := cast_wOfP hp i
  have hadj : (p r : ZMod (n + 1)) = (p s : ZMod (n + 1)) + 1 := by
    rw [hpi]; exact cast_wOfP hp (i + 1)
  have hp' := swapP_valid hp hrs hadj
  let τ : CircPerm n := ⟨permOfW (wOfP hp'), permOfW_isCircPerm hn (wOfP hp')⟩
  have hτ_eq : τ.1 = Equiv.swap r s * σ.1 * Equiv.swap r s := by
    dsimp only [τ]
    rw [permOfW_swapP hp hrs hadj, pOf_perm hn σ]
  have hstep : circStep n σ τ := ⟨r, s, hrs, hsr, hτ_eq⟩
  refine ⟨τ, hstep, ?_⟩
  have hveq : valOf hn τ = vOfW (wOfP hp') := by
    have heq : swapP p r s = pOf hn τ := pOf_unique hn τ hp' rfl
    unfold valOf
    congr 1
    have hw_eq : ∀ q₁ q₂ (hq₁ : ValidP n q₁) (hq₂ : ValidP n q₂), q₁ = q₂ →
        wOfP hq₁ = wOfP hq₂ := by
      rintro q₁ _ hq₁ hq₂ rfl; rfl
    rw [hw_eq _ _ (pOf_valid hn τ) hp' heq.symm]
  rw [hveq, vOfW_swapP hp hrs hadj, hpi]
  rfl

private lemma reflTrans_of_game {n : ℕ} (hn : 1 ≤ n) {v w : ZMod (n + 1) → ℤ}
    (h : Relation.ReflTransGen (gameStep n) v w) :
    ∀ σ : CircPerm n, valOf hn σ = v →
      ∃ τ : CircPerm n, Relation.ReflTransGen (circStep n) σ τ ∧ valOf hn τ = w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro σ hσ
    exact ⟨σ, .refl, hσ⟩
  | @head x y hxy _ ih =>
    intro σ hσ
    rw [← hσ] at hxy
    obtain ⟨σ', hstep, hσ'⟩ := gameStep_to_circStep hn hxy
    obtain ⟨τ, hrest, hτ⟩ := ih σ' hσ'
    exact ⟨τ, .head hstep hrest, hτ⟩

private lemma reflTrans_iff {n : ℕ} (hn : 1 ≤ n) (σ τ : CircPerm n) :
    Relation.ReflTransGen (circStep n) σ τ ↔
      Relation.ReflTransGen (gameStep n) (valOf hn σ) (valOf hn τ) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail (circStep_to_gameStep hn hstep)
  · intro h
    obtain ⟨τ', hrest, hτ'⟩ := reflTrans_of_game hn h σ rfl
    have : τ' = τ := valOf_injective hn hτ'
    rwa [this] at hrest

private def p0 (n : ℕ) : Fin (n + 1) → ℤ :=
  fun a => if a.val < n then (a.val : ℤ) + 1 else 0

private lemma p0_valid {n : ℕ} (hn : 1 ≤ n) : ValidP n (p0 n) := by
  have hcast : ∀ a : Fin (n + 1), (p0 n a : ZMod (n + 1)) = (a.val : ZMod (n + 1)) + 1 := by
    intro a
    by_cases ha : a.val < n
    · simp [p0, ha]
    · have han : a.val = n := by have := a.isLt; omega
      simp only [p0, han, lt_irrefl, ↓reduceIte, Int.cast_zero]
      have : ((n : ℕ) : ZMod (n + 1)) + 1 = ((n + 1 : ℕ) : ZMod (n + 1)) := by push_cast; rfl
      rw [this, ZMod.natCast_self]
  have hbij : Function.Bijective (fun a : Fin (n + 1) => (p0 n a : ZMod (n + 1))) := by
    have hinj : Function.Injective (fun a : Fin (n + 1) => (p0 n a : ZMod (n + 1))) := by
      intro a b hab
      dsimp only at hab
      rw [hcast, hcast] at hab
      have h1 : (a.val : ZMod (n + 1)) = (b.val : ZMod (n + 1)) := add_right_cancel hab
      have := congr_arg ZMod.val h1
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt,
        Nat.mod_eq_of_lt b.isLt] at this
      exact Fin.ext this
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩
  have hsum : ∑ a : Fin (n + 1), p0 n a = (((n + 1) * n / 2 : ℕ) : ℤ) := by
    have : ∑ a : Fin (n + 1), p0 n a =
        ∑ k ∈ Finset.range (n + 1), (if k < n then (k : ℤ) + 1 else 0) := by
      exact Fin.sum_univ_eq_sum_range (fun k => if k < n then (k : ℤ) + 1 else 0) (n + 1)
    rw [this, Finset.sum_range_succ]
    simp only [lt_irrefl, ↓reduceIte, add_zero]
    have hlt : ∑ k ∈ Finset.range n, (if k < n then (k : ℤ) + 1 else 0) =
        ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℤ) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      simp [hk]
    rw [hlt, ← Nat.cast_sum]
    congr 1
    calc ∑ k ∈ Finset.range n, (k + 1)
        = (∑ k ∈ Finset.range n, k) + n := by rw [Finset.sum_add_distrib]; simp
      _ = n * (n - 1) / 2 + n := by rw [Finset.sum_range_id]
      _ = (n + 1) * n / 2 := by
        have := Finset.sum_range_id (n + 1)
        rw [Finset.sum_range_succ, Finset.sum_range_id] at this
        simpa [Nat.add_sub_cancel] using this
  have hstep : ∀ k : ℕ, (hk : k + 1 < n) →
      0 < p0 n ⟨k + 1, by omega⟩ - p0 n ⟨k, by omega⟩ ∧
      p0 n ⟨k + 1, by omega⟩ - p0 n ⟨k, by omega⟩ < (n + 1 : ℤ) := by
    intro k hk
    have h1 : k < n := by omega
    simp only [p0, hk, h1, ↓reduceIte]
    omega
  have hlast : 1 ≤ n →
      0 < p0 n ⟨n - 1, by omega⟩ - p0 n ⟨n, by omega⟩ ∧
      p0 n ⟨n - 1, by omega⟩ - p0 n ⟨n, by omega⟩ < (n + 1 : ℤ) := by
    intro _
    have h1 : n - 1 < n := by omega
    have h2 : ¬(n < n) := by omega
    simp only [p0, h1, h2, ↓reduceIte]
    omega
  exact ⟨hbij, hsum, hstep, hlast⟩

private noncomputable def baseCirc {n : ℕ} (hn : 1 ≤ n) : CircPerm n :=
  ⟨permOfW (wOfP (p0_valid hn)), permOfW_isCircPerm hn _⟩

private lemma valOf_baseCirc {n : ℕ} (hn : 1 ≤ n) : valOf hn (baseCirc hn) = start n := by
  have heq : p0 n = pOf hn (baseCirc hn) := pOf_unique hn (baseCirc hn) (p0_valid hn) rfl
  have hw0 : ∀ j : ZMod (n + 1),
      (wOfP (p0_valid hn) j).val = if j = 0 then n else j.val - 1 := by
    intro j
    by_cases hj : j = 0
    · subst hj
      have : wOfP (p0_valid hn) 0 = ⟨n, by omega⟩ := by
        apply (p0_valid hn).bij.1
        change (p0 n (wOfP (p0_valid hn) 0) : ZMod (n + 1)) = (p0 n ⟨n, by omega⟩ : ZMod (n + 1))
        rw [cast_wOfP]
        simp [p0]
      simp [this]
    · have hjpos : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h => hj ((ZMod.val_eq_zero _).mp h))
      have hjlt : j.val - 1 < n := by have := ZMod.val_lt j; omega
      have : wOfP (p0_valid hn) j = ⟨j.val - 1, by omega⟩ := by
        apply (p0_valid hn).bij.1
        change (p0 n (wOfP (p0_valid hn) j) : ZMod (n + 1)) =
          (p0 n ⟨j.val - 1, by omega⟩ : ZMod (n + 1))
        rw [cast_wOfP]
        simp only [p0, hjlt, ↓reduceIte]
        have : ((j.val - 1 : ℕ) : ℤ) + 1 = (j.val : ℤ) := by omega
        rw [this]
        simp
      simp [hj, this]
  have hveq : valOf hn (baseCirc hn) = vOfW (wOfP (p0_valid hn)) := by
    unfold valOf
    congr 1
    have hw_eq : ∀ q₁ q₂ (hq₁ : ValidP n q₁) (hq₂ : ValidP n q₂), q₁ = q₂ →
        wOfP hq₁ = wOfP hq₂ := by
      rintro q₁ _ hq₁ hq₂ rfl; rfl
    rw [hw_eq _ _ (pOf_valid hn (baseCirc hn)) (p0_valid hn) heq.symm]
  rw [hveq]
  funext j
  simp only [vOfW, start, hw0]
  have : Fact (1 < n + 1) := ⟨by omega⟩
  have hval1 : (1 : ZMod (n + 1)).val = 1 := ZMod.val_one (n + 1)
  by_cases hj : j = 0
  · subst hj
    have h1 : (1 : ZMod (n + 1)) ≠ 0 := by
      intro h
      have := congr_arg ZMod.val h
      rw [hval1, ZMod.val_zero] at this
      omega
    simp only [zero_add, h1, ↓reduceIte, hval1, Nat.sub_self, Nat.cast_zero]
    omega
  · simp only [hj, ↓reduceIte]
    have hjpos : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h => hj ((ZMod.val_eq_zero _).mp h))
    have hjlt : j.val < n + 1 := ZMod.val_lt j
    by_cases hjn : j.val = n
    · have hj1 : j + 1 = 0 := by
        apply ZMod.val_injective (n + 1)
        rw [ZMod.val_add, hval1, ZMod.val_zero, hjn]
        simp
      simp only [hj1, ↓reduceIte, hjn]
      omega
    · have hj1val : (j + 1).val = j.val + 1 := by
        rw [ZMod.val_add, hval1, Nat.mod_eq_of_lt (by omega)]
      have hj1 : j + 1 ≠ 0 := by
        intro h
        have := congr_arg ZMod.val h
        rw [hj1val, ZMod.val_zero] at this
        omega
      simp only [hj1, ↓reduceIte, hj1val]
      omega

private lemma baseCirc_apply_lt {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : k < n) :
    (baseCirc hn).1 ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ := by
  have hw_eq : ∀ j : ZMod (n + 1),
      wOfP (p0_valid hn) j = ⟨if j = 0 then n else j.val - 1, by
        by_cases h : j = 0
        · simp [h]
        · simp [h]; have := ZMod.val_lt j; omega⟩ := by
    intro j
    apply (p0_valid hn).bij.1
    change (p0 n (wOfP (p0_valid hn) j) : ZMod (n + 1)) =
      (p0 n ⟨if j = 0 then n else j.val - 1, _⟩ : ZMod (n + 1))
    rw [cast_wOfP]
    by_cases h : j = 0
    · subst h; simp [p0]
    · have hjpos : 1 ≤ j.val := Nat.pos_of_ne_zero (fun hz => h ((ZMod.val_eq_zero _).mp hz))
      have hjlt : j.val - 1 < n := by have := ZMod.val_lt j; omega
      simp only [h, ↓reduceIte, p0, hjlt]
      have : ((j.val - 1 : ℕ) : ℤ) + 1 = (j.val : ℤ) := by omega
      rw [this]; simp
  have h1 : wOfP (p0_valid hn) ((k + 1 : ℕ) : ZMod (n + 1)) = ⟨k, by omega⟩ := by
    rw [hw_eq]
    have hval : ((k + 1 : ℕ) : ZMod (n + 1)).val = k + 1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hne : ((k + 1 : ℕ) : ZMod (n + 1)) ≠ 0 := by
      intro h; have := congr_arg ZMod.val h; rw [hval, ZMod.val_zero] at this; omega
    apply Fin.ext
    change (if ((k + 1 : ℕ) : ZMod (n + 1)) = 0 then n else ((k + 1 : ℕ) : ZMod (n + 1)).val - 1) = k
    rw [if_neg hne, hval]
    omega
  have h2 : wOfP (p0_valid hn) (((k + 1 : ℕ) : ZMod (n + 1)) + 1) = ⟨k + 1, by omega⟩ := by
    rw [hw_eq]
    have hcast : ((k + 1 : ℕ) : ZMod (n + 1)) + 1 = ((k + 2 : ℕ) : ZMod (n + 1)) := by
      push_cast; ring
    rw [hcast]
    by_cases hlast : k + 1 = n
    · have h0 : ((k + 2 : ℕ) : ZMod (n + 1)) = 0 := by
        rw [show k + 2 = n + 1 by omega, ZMod.natCast_self]
      apply Fin.ext
      change (if ((k + 2 : ℕ) : ZMod (n + 1)) = 0 then n else ((k + 2 : ℕ) : ZMod (n + 1)).val - 1) = k + 1
      rw [if_pos h0]; omega
    · have hval : ((k + 2 : ℕ) : ZMod (n + 1)).val = k + 2 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hne : ((k + 2 : ℕ) : ZMod (n + 1)) ≠ 0 := by
        intro h; have := congr_arg ZMod.val h; rw [hval, ZMod.val_zero] at this; omega
      apply Fin.ext
      change (if ((k + 2 : ℕ) : ZMod (n + 1)) = 0 then n else ((k + 2 : ℕ) : ZMod (n + 1)).val - 1) = k + 1
      rw [if_neg hne, hval]; omega
  dsimp only [baseCirc]
  rw [← h1, permOfW_apply, h2]

private def energyP {n : ℕ} (p : Fin (n + 1) → ℤ) : ℤ :=
  ∑ a : Fin (n + 1), (a.val : ℤ) * p a

private lemma energyP_swapP {n : ℕ} (p : Fin (n + 1) → ℤ) {r s : Fin (n + 1)} (hrs : r ≠ s) :
    energyP (swapP p r s) = energyP p + ((s.val : ℤ) - (r.val : ℤ)) := by
  have hdiff : ∀ a : Fin (n + 1),
      (a.val : ℤ) * swapP p r s a - (a.val : ℤ) * p a =
      (if a = s then (s.val : ℤ) else 0) - (if a = r then (r.val : ℤ) else 0) := by
    intro a
    by_cases has : a = s
    · subst has; simp [swapP, hrs.symm]; ring
    · by_cases har : a = r
      · subst har; simp [swapP, hrs]; ring
      · simp [swapP, has, har]
  have : ∑ a : Fin (n + 1), ((a.val : ℤ) * swapP p r s a - (a.val : ℤ) * p a) =
      (s.val : ℤ) - (r.val : ℤ) := by
    simp_rw [hdiff]
    simp [Finset.sum_sub_distrib]
  simp only [energyP] at *
  linarith [Finset.sum_sub_distrib (s := Finset.univ)
    (f := fun a : Fin (n + 1) => (a.val : ℤ) * swapP p r s a)
    (g := fun a : Fin (n + 1) => (a.val : ℤ) * p a)]

private lemma circPerm_reach_all {n : ℕ} (hn : 1 ≤ n) :
    ∀ σ : CircPerm n, Relation.ReflTransGen (circStep n) (baseCirc hn) σ := by
  let B : ℤ := 2 * (n + 1 : ℤ) ^ 4
  have hbound : ∀ p : Fin (n + 1) → ℤ, ValidP n p → -B ≤ energyP p := by
    intro p hp
    have hstep_abs : ∀ k : ℕ, (hk : k < n) →
        |p ⟨k, by omega⟩ - p 0| ≤ (k : ℤ) * (n + 1 : ℤ) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hb := hp.step_bounds k hk
        have hih := ih (by omega)
        have htri : |p ⟨k + 1, by omega⟩ - p 0| ≤
            |p ⟨k + 1, by omega⟩ - p ⟨k, by omega⟩| + |p ⟨k, by omega⟩ - p 0| :=
          abs_sub_le _ _ _
        have habs : |p ⟨k + 1, by omega⟩ - p ⟨k, by omega⟩| ≤ (n + 1 : ℤ) := by
          rw [abs_le]; omega
        push_cast; linarith
    have hlast_abs : |p ⟨n, by omega⟩ - p 0| ≤ (n : ℤ) * (n + 1 : ℤ) := by
      have hb := hp.last_bounds hn
      have hih := hstep_abs (n - 1) (by omega)
      have htri : |p ⟨n, by omega⟩ - p 0| ≤
          |p ⟨n, by omega⟩ - p ⟨n - 1, by omega⟩| + |p ⟨n - 1, by omega⟩ - p 0| :=
        abs_sub_le _ _ _
      have habs : |p ⟨n, by omega⟩ - p ⟨n - 1, by omega⟩| ≤ (n + 1 : ℤ) := by
        rw [abs_le]; omega
      have hn1 : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by omega
      nlinarith
    have hall_abs : ∀ a : Fin (n + 1), |p a - p 0| ≤ (n : ℤ) * (n + 1 : ℤ) := by
      intro a
      by_cases ha : a.val < n
      · have := hstep_abs a.val ha
        have hle : (a.val : ℤ) ≤ (n : ℤ) := by omega
        nlinarith
      · have han : a = ⟨n, by omega⟩ := Fin.ext (by have := a.isLt; simp only; omega)
        rw [han]; exact hlast_abs
    have hp0_ge : -(n : ℤ) * (n + 1 : ℤ) ≤ p 0 := by
      have hsum_le : ∑ a : Fin (n + 1), p a ≤
          (n + 1 : ℤ) * (p 0 + (n : ℤ) * (n + 1 : ℤ)) := by
        calc ∑ a : Fin (n + 1), p a
            ≤ ∑ _a : Fin (n + 1), (p 0 + (n : ℤ) * (n + 1 : ℤ)) := by
              apply Finset.sum_le_sum; intro a _; have := (abs_le.mp (hall_abs a)).2; linarith
          _ = (n + 1 : ℤ) * (p 0 + (n : ℤ) * (n + 1 : ℤ)) := by simp
      have hsum_nn : 0 ≤ ∑ a : Fin (n + 1), p a := by rw [hp.sum_eq]; positivity
      nlinarith
    have hp_ge : ∀ a : Fin (n + 1), -2 * (n + 1 : ℤ) ^ 2 ≤ p a := by
      intro a
      have := (abs_le.mp (hall_abs a)).1
      nlinarith
    have hE_ge : ∑ a : Fin (n + 1), (a.val : ℤ) * (-2 * (n + 1 : ℤ) ^ 2) ≤ energyP p := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (hp_ge a) (by positivity)
    have hlower : -B ≤ ∑ a : Fin (n + 1), (a.val : ℤ) * (-2 * (n + 1 : ℤ) ^ 2) := by
      have hterm : ∑ a : Fin (n + 1), (a.val : ℤ) * (-2 * (n + 1 : ℤ) ^ 2) =
          (-2 * (n + 1 : ℤ) ^ 2) * ∑ a : Fin (n + 1), (a.val : ℤ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
      have hsum_le : ∑ a : Fin (n + 1), (a.val : ℤ) ≤ (n + 1 : ℤ) ^ 2 := by
        calc ∑ a : Fin (n + 1), (a.val : ℤ)
            ≤ ∑ _a : Fin (n + 1), (n + 1 : ℤ) := by
              apply Finset.sum_le_sum; intro a _; omega
          _ = (n + 1 : ℤ) ^ 2 := by simp [sq]
      rw [hterm]
      dsimp only [B]
      nlinarith
    exact hlower.trans hE_ge
  have hmain : ∀ m : ℕ, ∀ σ : CircPerm n, (energyP (pOf hn σ) + B).toNat = m →
      Relation.ReflTransGen (circStep n) (baseCirc hn) σ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro σ hm
      by_cases heq : σ = baseCirc hn
      · rw [heq]
      · -- There exists k < n such that σ k ≠ k + 1
        have hex : ∃ k : ℕ, ∃ hk : k < n, (σ.1 ⟨k, by omega⟩).val ≠ k + 1 := by
          by_contra hall
          push Not at hall
          apply heq
          apply Subtype.ext
          ext x
          by_cases hx : x.val < n
          · have h1 := hall x.val hx
            have h2 := baseCirc_apply_lt hn x.val hx
            have hx_eq : x = ⟨x.val, x.isLt⟩ := rfl
            rw [hx_eq, h2, h1]
          · have hxn : x = ⟨n, by omega⟩ := Fin.ext (by have := x.isLt; simp only; omega)
            have hne_lt : ∀ k : ℕ, (hk : k < n) → (σ.1 ⟨n, by omega⟩).val ≠ k + 1 := by
              intro k hk he
              have : σ.1 ⟨n, by omega⟩ = σ.1 ⟨k, by omega⟩ := Fin.ext (by rw [he, hall k hk])
              have := σ.1.injective this
              have : n = k := congr_arg Fin.val this
              omega
            have hσn : (σ.1 ⟨n, by omega⟩).val = 0 := by
              by_contra hz
              have hlt := (σ.1 ⟨n, by omega⟩).isLt
              exact hne_lt ((σ.1 ⟨n, by omega⟩).val - 1) (by omega) (by omega)
            have hbn : ((baseCirc hn).1 ⟨n, by omega⟩).val = 0 := by
              have hne_lt' : ∀ k : ℕ, (hk : k < n) → ((baseCirc hn).1 ⟨n, by omega⟩).val ≠ k + 1 := by
                intro k hk he
                have h2 := baseCirc_apply_lt hn k hk
                have : (baseCirc hn).1 ⟨n, by omega⟩ = (baseCirc hn).1 ⟨k, by omega⟩ :=
                  Fin.ext (by rw [he, h2])
                have := (baseCirc hn).1.injective this
                have : n = k := congr_arg Fin.val this
                omega
              by_contra hz
              have hlt := ((baseCirc hn).1 ⟨n, by omega⟩).isLt
              exact hne_lt' (((baseCirc hn).1 ⟨n, by omega⟩).val - 1) (by omega) (by omega)
            rw [hxn, hσn, hbn]
        let k := Nat.find hex
        have hk_spec := Nat.find_spec hex
        have hk_lt : k < n := hk_spec.1
        have hk_ne : (σ.1 ⟨k, by omega⟩).val ≠ k + 1 := hk_spec.2
        have hk_min : ∀ j : ℕ, (hj : j < k) → (σ.1 ⟨j, by omega⟩).val = j + 1 := by
          intro j hj
          have := Nat.find_min hex hj
          push Not at this
          exact this (by omega)
        have hiter : ∀ j : ℕ, (hj : j ≤ k) → σ.1^[j] 0 = ⟨j, by omega⟩ := by
          intro j
          induction j with
          | zero => intro _; rfl
          | succ j ihj =>
            intro hj
            rw [Function.iterate_succ_apply', ihj (by omega)]
            exact Fin.ext (hk_min j (by omega))
        have hσk_ne0 : (σ.1 ⟨k, by omega⟩).val ≠ 0 := by
          intro hz
          have hcyc : σ.1^[k + 1] 0 = 0 := by
            rw [Function.iterate_succ_apply', hiter k le_rfl]
            exact Fin.ext hz
          have hord : orderOf σ.1 = n + 1 := by
            rw [σ.2.1.orderOf, σ.2.2]; simp
          have hdvd : orderOf σ.1 ∣ k + 1 := by
            have hpow : ∀ t : Fin (n + 1), (σ.1 ^ (k + 1)) t = t := by
              intro t
              have h0 : (0 : Fin (n + 1)) ∈ σ.1.support := by rw [σ.2.2]; simp
              have ht : t ∈ σ.1.support := by rw [σ.2.2]; simp
              obtain ⟨z, hz_eq⟩ := σ.2.1.sameCycle
                (Equiv.Perm.mem_support.mp h0) (Equiv.Perm.mem_support.mp ht)
              rw [← hz_eq, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]
              rw [show ((k + 1 : ℕ) : ℤ) + z = z + ((k + 1 : ℕ) : ℤ) by ring, zpow_add,
                Equiv.Perm.mul_apply, zpow_natCast, Equiv.Perm.coe_pow, hcyc]
            have h1 : σ.1 ^ (k + 1) = 1 := Equiv.ext hpow
            exact orderOf_dvd_of_pow_eq_one h1
          rw [hord] at hdvd
          have := Nat.le_of_dvd (by omega) hdvd
          omega
        have hσk_gt : k + 2 ≤ (σ.1 ⟨k, by omega⟩).val := by
          by_contra hle
          have hlt : (σ.1 ⟨k, by omega⟩).val ≤ k := by omega
          have hpos : 1 ≤ (σ.1 ⟨k, by omega⟩).val := Nat.pos_of_ne_zero hσk_ne0
          let j := (σ.1 ⟨k, by omega⟩).val - 1
          have hj_lt : j < k := by omega
          have he : σ.1 ⟨k, by omega⟩ = σ.1 ⟨j, by omega⟩ := by
            apply Fin.ext; rw [hk_min j hj_lt]; omega
          have := σ.1.injective he
          simp [Fin.ext_iff] at this; omega
        set r : Fin (n + 1) := ⟨k, by omega⟩
        set s : Fin (n + 1) := σ.1 r
        have hrs : r.val + 2 ≤ s.val := hσk_gt
        have hτ_eq : (Equiv.swap r s * σ.1 * Equiv.swap r s) s = r := by
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
          exact Equiv.swap_apply_right r s
        have hτ_cyc : (Equiv.swap r s * σ.1 * Equiv.swap r s).IsCycle := by
          have : Equiv.swap r s * σ.1 * Equiv.swap r s =
              Equiv.swap r s * σ.1 * (Equiv.swap r s)⁻¹ := by
            simp [Equiv.swap_inv]
          rw [this]
          exact σ.2.1.conj
        have hτ_supp : (Equiv.swap r s * σ.1 * Equiv.swap r s).support = Finset.univ := by
          have : Equiv.swap r s * σ.1 * Equiv.swap r s =
              Equiv.swap r s * σ.1 * (Equiv.swap r s)⁻¹ := by
            simp [Equiv.swap_inv]
          rw [this, Equiv.Perm.support_conj, σ.2.2]
          simp
        let σ' : CircPerm n := ⟨Equiv.swap r s * σ.1 * Equiv.swap r s, hτ_cyc, hτ_supp⟩
        have hstep : circStep n σ' σ := by
          refine ⟨r, s, hrs, hτ_eq, ?_⟩
          dsimp only [σ']
          group
          simp [Equiv.swap_mul_self]
        -- Show energyP (pOf σ') < energyP (pOf σ)
        have hE_lt : energyP (pOf hn σ') < energyP (pOf hn σ) := by
          set p' := pOf hn σ'
          set hp' := pOf_valid hn σ'
          set i := (p' s : ZMod (n + 1))
          have hws : wOfP hp' i = s := wOfP_cast hp' s
          have hwr : wOfP hp' (i + 1) = r := by
            have := permOfW_apply (wOfP hp') i
            rw [pOf_perm hn σ', hws, hτ_eq] at this
            exact this.symm
          have hadj : (p' r : ZMod (n + 1)) = i + 1 := by rw [← hwr, cast_wOfP]
          have hp_swap := swapP_valid hp' hrs hadj
          have hperm_swap : permOfW (wOfP hp_swap) = σ.1 := by
            rw [permOfW_swapP hp' hrs hadj, pOf_perm hn σ']
            dsimp only [σ']
            have hsw : Equiv.swap r s * Equiv.swap r s = 1 := Equiv.swap_mul_self r s
            calc Equiv.swap r s * (Equiv.swap r s * σ.1 * Equiv.swap r s) * Equiv.swap r s
                = (Equiv.swap r s * Equiv.swap r s) * σ.1 * (Equiv.swap r s * Equiv.swap r s) := by
                  group
              _ = σ.1 := by simp [hsw]
          have heq_p : swapP p' r s = pOf hn σ := pOf_unique hn σ hp_swap hperm_swap
          have hrne : r ≠ s := by
            intro h
            have := congr_arg Fin.val h
            omega
          rw [← heq_p, energyP_swapP p' hrne]
          omega
        have hnn' : 0 ≤ energyP (pOf hn σ') + B := by linarith [hbound (pOf hn σ') (pOf_valid hn σ')]
        have hnn : 0 ≤ energyP (pOf hn σ) + B := by linarith [hbound (pOf hn σ) (pOf_valid hn σ)]
        have hlt_nat : (energyP (pOf hn σ') + B).toNat < m := by
          rw [← hm]; omega
        exact (ih _ hlt_nat σ' rfl).tail hstep
  intro σ
  exact hmain (energyP (pOf hn σ) + B).toNat σ rfl


end CircularNumbersGameIso

theorem OMA.solution : type_of% @OMA.S_circular_numbers_game_isomorphism.main := by
  intro n hn
  let val : OMA.S_circular_numbers_game_isomorphism.CircPerm n →
      OMA.S_circular_numbers_game_isomorphism.Reach n := fun σ =>
    ⟨CircularNumbersGameIso.valOf hn σ, by
      rw [← CircularNumbersGameIso.valOf_baseCirc hn]
      exact (CircularNumbersGameIso.reflTrans_iff hn (CircularNumbersGameIso.baseCirc hn) σ).mp
        (CircularNumbersGameIso.circPerm_reach_all hn σ)⟩
  have hbij : Function.Bijective val := by
    refine ⟨?_, ?_⟩
    · intro σ τ h
      exact CircularNumbersGameIso.valOf_injective hn (congr_arg Subtype.val h)
    · rintro ⟨v, hv⟩
      rw [← CircularNumbersGameIso.valOf_baseCirc hn] at hv
      obtain ⟨τ, _, hτ⟩ := CircularNumbersGameIso.reflTrans_of_game hn hv
        (CircularNumbersGameIso.baseCirc hn) rfl
      exact ⟨τ, Subtype.ext hτ⟩
  refine ⟨Equiv.ofBijective val hbij, ?_⟩
  intro σ τ
  exact CircularNumbersGameIso.reflTrans_iff hn σ τ
