import OMAStatements.S_oeis_a236243
import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic

-- Reduction oeis-a236243.R1 of the greedy Pythagorean path problem.
-- Credit: @samuelmichelich
/-! A dead end above four must come from a Pell equation. Even coverage implies odd coverage
because each odd integer is the least positive partner of the even leg in its standard triple. -/

namespace OMA.R_oeis_a236243_R1

open OMA.S_oeis_a236243

private theorem square_step (n : ℕ) (hn : 1 ≤ n) :
    n ^ 2 + 1 = (n - 1) ^ 2 + 2 * n := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

private theorem square_gap (n d : ℕ) (h : d ≤ n) :
    n ^ 2 + d ^ 2 = (n - d) ^ 2 + 2 * n * d := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + d := ⟨n - d, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

private theorem square_mod_eight (n : ℕ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  have h := (Nat.mod_modEq n 8).pow 2
  change (n % 8) ^ 2 % 8 = n ^ 2 % 8 at h
  rw [← h]
  have hn := Nat.mod_lt n (by decide : 0 < 8)
  interval_cases n % 8 <;> decide

private theorem not_square_plus_three (s w : ℕ) : w ^ 2 ≠ 2 * s ^ 2 + 3 := by
  intro h
  have hm := congrArg (· % 8) h
  rw [Nat.add_mod, Nat.mul_mod] at hm
  rcases square_mod_eight w with h1 | h1 | h1 <;>
    rcases square_mod_eight s with h2 | h2 | h2 <;>
    rw [h1, h2] at hm <;> norm_num at hm

private theorem not_square_minus_three (s w : ℕ) : w ^ 2 + 3 ≠ 2 * s ^ 2 := by
  intro h
  have hm := congrArg (· % 8) h
  rw [Nat.add_mod, Nat.mul_mod] at hm
  rcases square_mod_eight w with h1 | h1 | h1 <;>
    rcases square_mod_eight s with h2 | h2 | h2 <;>
    rw [h1, h2] at hm <;> norm_num at hm

private theorem smaller_partner_has_unit_gap {s t w : ℕ} (hs : 3 ≤ s)
    (ht : s ^ 2 ≤ t + 1) (hw : 0 < w) (hwlt : w < 2 * s) (h : PythPair t w) :
    w ^ 2 = 2 * t + 1 ∨ w ^ 2 + 1 = 2 * t := by
  have hs2 := Nat.pow_le_pow_left hs 2
  have ht2 : 2 * s ≤ t := by nlinarith only [ht, hs, Nat.mul_le_mul_left s hs]
  have hw2 := Nat.pow_lt_pow_left hwlt (by decide : (2 : ℕ) ≠ 0)
  obtain ⟨z, hz, he | he | he⟩ := h
  · left
    have hzt : t < z := by
      by_contra! hnot
      nlinarith only [Nat.pow_le_pow_left hnot 2, he, pow_pos hw 2]
    have htz : z < t + 2 := by
      by_contra! hnot
      nlinarith only [Nat.pow_le_pow_left hnot 2, he, hw2, ht]
    have heq : z = t + 1 := by omega
    rw [heq] at he
    nlinarith only [he]
  · exfalso
    have hwt : w ≤ t := by omega
    nlinarith only [Nat.pow_le_pow_left hwt 2, he, pow_pos hz 2]
  · right
    have htz : z < t := by
      by_contra! hnot
      nlinarith only [Nat.pow_le_pow_left hnot 2, he, pow_pos hw 2]
    have htz₃ : t - 3 < z := by
      by_contra! hnot
      have ht3 : 3 ≤ t := by omega
      nlinarith only [Nat.pow_le_pow_left hnot 2, square_gap t 3 ht3, he, ht, hw2, hs2]
    have htz₂ : z ≠ t - 2 := by
      intro heq
      have hw1 := Nat.pow_le_pow_left (show w ≤ 2 * s - 1 by omega) 2
      have hsx : 1 ≤ 2 * s := by omega
      have ht' : 2 ≤ t := by omega
      rw [heq] at he
      nlinarith only [hw1, square_step (2 * s) hsx, square_gap t 2 ht', he, ht, hs]
    have heq : z = t - 1 := by omega
    rw [heq] at he
    have hstep := square_step t (by omega)
    omega

private theorem even_standard_partners_minimal {s : ℕ} (hs : 3 ≤ s)
    (hpell : ¬ ∃ w : ℕ, w ^ 2 + 1 = 2 * s ^ 2 ∨ w ^ 2 = 2 * s ^ 2 + 1) :
    (∀ w, 0 < w → PythPair (s ^ 2 - 1) w → 2 * s ≤ w) ∧
    (∀ w, 0 < w → PythPair (s ^ 2 + 1) w → 2 * s ≤ w) := by
  have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ (by omega : 1 ≤ s)
  constructor <;> intro w hw h <;> by_contra! hwlt
  · rcases smaller_partner_has_unit_gap hs (by omega : s ^ 2 ≤ (s ^ 2 - 1) + 1) hw hwlt h with hp | hp
    · exact hpell ⟨w, Or.inl (by omega)⟩
    · exact not_square_minus_three s w (by omega)
  · rcases smaller_partner_has_unit_gap hs (by omega) hw hwlt h with hp | hp
    · exact not_square_plus_three s w (by omega)
    · exact hpell ⟨w, Or.inr (by omega)⟩

private theorem pair_min_of_square_gap {x v m : ℕ} (hx : 0 < x) (hxv : x ≤ v)
    (hgap : (x - 1) ^ 2 + 1 < 2 * v) (hm : 0 < m) (hpair : PythPair v m) : x ≤ m := by
  by_contra! hlt
  have hms := Nat.pow_le_pow_left (show m ≤ x - 1 by omega) 2
  obtain ⟨z, hz, he | he | he⟩ := hpair
  · have hlt' : v < z := by
      by_contra! hnot
      have hle := Nat.pow_le_pow_left hnot 2
      nlinarith only [hle, he, pow_pos hm 2]
    have hle := Nat.pow_le_pow_left (show v + 1 ≤ z by omega) 2
    nlinarith only [he, hgap, hms, hle]
  · have hle := Nat.pow_le_pow_left (show m ≤ v by omega) 2
    nlinarith only [hle, he, pow_pos hz 2]
  · have hlt' : z < v := by
      by_contra! hnot
      have hle := Nat.pow_le_pow_left hnot 2
      nlinarith only [hle, he, pow_pos hm 2]
    have hle := Nat.pow_le_pow_left (show z ≤ v - 1 by omega) 2
    have heq := square_step v (by omega)
    omega

private theorem predecessor_of_smallest_partner {a : ℕ → ℕ} {N v : ℕ}
    (hgreedy : (∀ i < N, IsLeast
      {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧ PythPair (a i) m}
      (a (i + 1)))) (hpos : 0 < a N)
    (hunique : ∀ i < N, a i ≠ a N) (hne : v ≠ a N)
    (hpair : PythPair v (a N)) (hmin : ∀ m, 0 < m → PythPair v m → a N ≤ m)
    {i : ℕ} (hi : i ≤ N) (he : a i = v) : i + 1 = N := by
  have hiN : i < N := by
    apply lt_of_le_of_ne hi
    intro hie
    subst i
    exact hne he.symm
  have hg := hgreedy i hiN
  have hx : a N ∈ {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧ PythPair (a i) m} := by
    exact ⟨hpos, fun j hj => hunique j (hj.trans_lt hiN), he.symm ▸ hpair⟩
  have hle : a (i + 1) ≤ a N := hg.2 hx
  have hmember := hg.1
  change 0 < a (i + 1) ∧ _ ∧ PythPair (a i) (a (i + 1)) at hmember
  have hge : a N ≤ a (i + 1) := hmin _ hmember.1 (he ▸ hmember.2.2)
  by_contra hno
  exact hunique (i + 1) (by omega) (hle.antisymm hge)

private theorem pair_symm {x y : ℕ} (h : PythPair x y) : PythPair y x := by
  obtain ⟨z, hz, h | h | h⟩ := h
  · exact ⟨z, hz, Or.inl (by simpa only [add_comm] using h)⟩
  · exact ⟨z, hz, Or.inr (Or.inr h)⟩
  · exact ⟨z, hz, Or.inr (Or.inl h)⟩

private theorem extend_of_two_minimal_partners {a : ℕ → ℕ} {N u v : ℕ}
    (hgreedy : (∀ i < N, IsLeast
      {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧ PythPair (a i) m}
      (a (i + 1)))) (hpos : 0 < a N) (hux : a N < u) (hvx : a N < v)
    (huv : u ≠ v) (hback_u : PythPair u (a N)) (hback_v : PythPair v (a N))
    (hmin_u : ∀ m, 0 < m → PythPair u m → a N ≤ m)
    (hmin_v : ∀ m, 0 < m → PythPair v m → a N ≤ m) :
    ∃ y : ℕ, 0 < y ∧ (∀ i ≤ N, a i ≠ y) ∧ PythPair (a N) y := by
  have hunique : ∀ i < N, a i ≠ a N := by
    cases N with
    | zero => omega
    | succ N =>
      intro i hi
      exact (hgreedy N (Nat.lt_succ_self _)).1.2.1 i (by omega)
  by_cases hf : ∀ i ≤ N, a i ≠ u
  · exact ⟨u, hpos.trans hux, hf, pair_symm hback_u⟩
  by_cases hg : ∀ i ≤ N, a i ≠ v
  · exact ⟨v, hpos.trans hvx, hg, pair_symm hback_v⟩
  push Not at hf hg
  obtain ⟨i, hi, hei⟩ := hf
  obtain ⟨j, hj, hej⟩ := hg
  have hip := predecessor_of_smallest_partner hgreedy hpos hunique (ne_of_gt hux)
    hback_u hmin_u hi hei
  have hjp := predecessor_of_smallest_partner hgreedy hpos hunique (ne_of_gt hvx)
    hback_v hmin_v hj hej
  have hij : i = j := by omega
  rw [hij, hej] at hei
  exact False.elim (huv hei.symm)

private theorem odd_minimal_partners {x : ℕ} (h3 : 3 ≤ x) (hodd : Odd x) :
    ∃ u v : ℕ, 4 ≤ u ∧ Even u ∧ x < u ∧ u < v ∧ PythPair u x ∧ PythPair v x ∧
      (∀ m, 0 < m → PythPair u m → x ≤ m) ∧
      (∀ m, 0 < m → PythPair v m → x ≤ m) := by
  obtain ⟨k, hk⟩ := hodd
  let u := 2 * k * k + 2 * k
  let v := u + 1
  have hk1 : 1 ≤ k := by omega
  have hu : x ^ 2 = 2 * u + 1 := by dsimp [u]; rw [hk]; ring
  have htri : x ^ 2 + u ^ 2 = v ^ 2 := by dsimp [v]; rw [hu]; ring
  have hux : x < u := by
    dsimp [u]
    rw [hk]
    nlinarith only [Nat.mul_pos hk1 hk1]
  have hvx : x < v := hux.trans (Nat.lt_succ_self _)
  have hu1 : 0 < u := by omega
  have hv1 : 0 < v := by omega
  have hback_u : PythPair u x := ⟨v, hv1, Or.inl (by rw [add_comm]; exact htri)⟩
  have hback_v : PythPair v x := ⟨u, hu1, Or.inr (Or.inr htri)⟩
  have hgap_u : (x - 1) ^ 2 + 1 < 2 * u := by
    have hx := square_step x (by omega)
    omega
  have hgap_v : (x - 1) ^ 2 + 1 < 2 * v := by dsimp [v]; omega
  have hEven : Even u := ⟨k * k + k, by dsimp [u]; ring⟩
  exact ⟨u, v, by omega, hEven, hux, Nat.lt_succ_self _, hback_u, hback_v,
    fun _ hm h => pair_min_of_square_gap (by omega) hux.le hgap_u hm h,
    fun _ hm h => pair_min_of_square_gap (by omega) hvx.le hgap_v hm h⟩

private theorem odd_endpoint_has_unused_partner {a : ℕ → ℕ} {N : ℕ}
    (hgreedy : (∀ i < N, IsLeast
      {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧ PythPair (a i) m}
      (a (i + 1)))) (h3 : 3 ≤ a N) (hodd : Odd (a N)) :
    ∃ y : ℕ, 0 < y ∧ (∀ i ≤ N, a i ≠ y) ∧ PythPair (a N) y := by
  obtain ⟨u, v, -, -, hxu, huv, hu, hv, hminu, hminv⟩ := odd_minimal_partners h3 hodd
  exact extend_of_two_minimal_partners hgreedy (by omega) hxu (hxu.trans huv) huv.ne hu hv hminu hminv

private theorem even_endpoint_has_unused_partner {a : ℕ → ℕ} {N s : ℕ}
    (hgreedy : (∀ i < N, IsLeast
      {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧ PythPair (a i) m}
      (a (i + 1)))) (hs : 3 ≤ s) (hN : a N = 2 * s)
    (hpell : ¬ ∃ w : ℕ, w ^ 2 + 1 = 2 * s ^ 2 ∨ w ^ 2 = 2 * s ^ 2 + 1) :
    ∃ y : ℕ, 0 < y ∧ (∀ i ≤ N, a i ≠ y) ∧ PythPair (a N) y := by
  let u := s ^ 2 - 1
  let v := s ^ 2 + 1
  have hs2 := Nat.pow_le_pow_left hs 2
  have hu : u + 1 = s ^ 2 := by dsimp [u]; omega
  have hv : v = u + 2 := by dsimp [v]; omega
  have hxu : a N < u := by nlinarith only [hN, hu, hs, Nat.mul_le_mul_left s hs]
  have huv : u < v := by omega
  have htri : (a N) ^ 2 + u ^ 2 = v ^ 2 := by
    rw [hN, hv]
    nlinarith only [hu]
  have hback_u : PythPair u (a N) := ⟨v, by omega, Or.inl (by rw [add_comm]; exact htri)⟩
  have hback_v : PythPair v (a N) := ⟨u, by omega, Or.inr (Or.inr htri)⟩
  obtain ⟨hminu, hminv⟩ := even_standard_partners_minimal hs hpell
  exact extend_of_two_minimal_partners hgreedy (by omega) hxu (hxu.trans huv) huv.ne hback_u hback_v
    (hN.symm ▸ hminu) (hN.symm ▸ hminv)

private theorem same_candidates {a b : ℕ → ℕ} {n : ℕ} (h : ∀ i ≤ n, a i = b i) :
    {m : ℕ | 0 < m ∧ (∀ i ≤ n, a i ≠ m) ∧ PythPair (a n) m} =
    {m : ℕ | 0 < m ∧ (∀ i ≤ n, b i ≠ m) ∧ PythPair (b n) m} := by
  ext m
  have hnot : (∀ i ≤ n, a i ≠ m) ↔ ∀ i ≤ n, b i ≠ m := by
    constructor <;> intro hn i hi <;> simpa only [h i hi] using hn i hi
  simp only [Set.mem_ofPred_eq, h n le_rfl, hnot]

private theorem greedy_exists_of_extensions
    (hext : ∀ (a : ℕ → ℕ) (n : ℕ), a 0 = 3 → (∀ i < n, IsLeast
      {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧ PythPair (a i) m}
      (a (i + 1))) →
      ∃ y : ℕ, 0 < y ∧ (∀ i ≤ n, a i ≠ y) ∧ PythPair (a n) y) :
    ∃ a : ℕ → ℕ, IsA235598 a := by
  classical
  let partialPath : ℕ → ℕ → ℕ := Nat.rec (fun _ => 3) (fun n f =>
    Function.update f (n + 1) (sInf {m : ℕ | 0 < m ∧ (∀ i ≤ n, f i ≠ m) ∧ PythPair (f n) m}))
  have hprev (n i : ℕ) (hi : i ≤ n) : partialPath (n + 1) i = partialPath n i := by
    change Function.update (partialPath n) (n + 1) _ i = _
    rw [Function.update_of_ne (by omega : i ≠ n + 1)]
  have hnext (n : ℕ) : partialPath (n + 1) (n + 1) =
      sInf {m : ℕ | 0 < m ∧ (∀ i ≤ n, partialPath n i ≠ m) ∧ PythPair (partialPath n n) m} := by
    change Function.update (partialPath n) (n + 1) _ (n + 1) = _
    rw [Function.update_self]
  have hzero (n : ℕ) : partialPath n 0 = 3 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hprev n 0 (Nat.zero_le _), ih]
  have hprefix (n : ℕ) : (∀ i < n, IsLeast
      {m : ℕ | 0 < m ∧ (∀ j ≤ i, (partialPath n) j ≠ m) ∧ PythPair ((partialPath n) i) m}
      ((partialPath n) (i + 1))) := by
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      have hi' : i ≤ n := by omega
      have hc := same_candidates (n := i) (fun j hj => hprev n j (hj.trans hi'))
      rw [hc]
      rcases eq_or_lt_of_le hi' with rfl | hlt
      · rw [hnext]
        exact isLeast_csInf (hext (partialPath i) i (hzero i) ih)
      · rw [hprev n (i + 1) (by omega)]
        exact ih i hlt
  let a : ℕ → ℕ := fun i => partialPath i i
  have hdiag (n i : ℕ) (hi : i ≤ n) : partialPath n i = a i := by
    induction n with
    | zero =>
      have : i = 0 := by omega
      subst i
      rfl
    | succ n ih =>
      rcases eq_or_lt_of_le hi with rfl | hlt
      · rfl
      · rw [hprev n i (by omega), ih (by omega)]
  refine ⟨a, hzero 0, fun n => ?_⟩
  have h := hprefix (n + 1) n (Nat.lt_succ_self n)
  rwa [same_candidates (n := n) (fun i hi => hdiag (n + 1) i (by omega)), hdiag (n + 1) (n + 1) le_rfl] at h

/-- Extend a finite greedy prefix at small endpoints and at the exceptional Pell endpoints. -/
def H1 : Prop := ∀ (a : ℕ → ℕ) (n : ℕ), a 0 = 3 → (∀ i < n, IsLeast
      {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧ PythPair (a i) m}
      (a (i + 1))) →
  (a n ≤ 4 ∨ ∃ s w : ℕ, a n = 2 * s ∧ (w ^ 2 + 1 = 2 * s ^ 2 ∨ w ^ 2 = 2 * s ^ 2 + 1)) →
  ∃ y : ℕ, 0 < y ∧ (∀ i ≤ n, a i ≠ y) ∧ PythPair (a n) y

/-- Every even target occurs in any infinite greedy path. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsA235598 a → ∀ k : ℕ, 4 ≤ k → Even k → ∃ n : ℕ, a n = k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236243.main := by
  intro h1 h2
  have hext (a : ℕ → ℕ) (n : ℕ) (h0 : a 0 = 3) (hprefix : (∀ i < n, IsLeast
      {m : ℕ | 0 < m ∧ (∀ j ≤ i, a j ≠ m) ∧ PythPair (a i) m}
      (a (i + 1)))) :
      ∃ y : ℕ, 0 < y ∧ (∀ i ≤ n, a i ≠ y) ∧ PythPair (a n) y := by
    by_cases hsmall : a n ≤ 4
    · exact h1 a n h0 hprefix (Or.inl hsmall)
    rcases Nat.even_or_odd (a n) with he | ho
    · obtain ⟨s, hs⟩ := he
      have hn : a n = 2 * s := by omega
      by_cases hpell : ∃ w : ℕ, w ^ 2 + 1 = 2 * s ^ 2 ∨ w ^ 2 = 2 * s ^ 2 + 1
      · obtain ⟨w, hw⟩ := hpell
        exact h1 a n h0 hprefix (Or.inr ⟨s, w, hn, hw⟩)
      · exact even_endpoint_has_unused_partner hprefix (by omega) hn hpell
    · exact odd_endpoint_has_unused_partner hprefix (by omega) ho
  obtain ⟨a, ha⟩ := greedy_exists_of_extensions hext
  refine ⟨a, ha, fun k hk => ?_⟩
  rcases Nat.even_or_odd k with he | ho
  · obtain ⟨s, hs⟩ := he
    exact h2 a ha k (by omega) ⟨s, hs⟩
  · by_contra! hmissing
    obtain ⟨u, _, hu4, hEven, -, -, hback, -, hmin, -⟩ := odd_minimal_partners hk ho
    obtain ⟨n, hn⟩ := h2 a ha u hu4 hEven
    have hleast := ha.2 n
    have hmem : k ∈ {m : ℕ | 0 < m ∧ (∀ i ≤ n, a i ≠ m) ∧ PythPair (a n) m} :=
      ⟨by omega, fun i _ => hmissing i, hn.symm ▸ hback⟩
    have hle : a (n + 1) ≤ k := hleast.2 hmem
    have hm := hleast.1
    change 0 < a (n + 1) ∧ _ ∧ PythPair (a n) (a (n + 1)) at hm
    have hge : k ≤ a (n + 1) := hmin _ hm.1 (hn ▸ hm.2.2)
    exact hmissing (n + 1) (hle.antisymm hge)

end OMA.R_oeis_a236243_R1
