import OMAReductions.R_oeis_a210452_R1
import Mathlib

/-! Step H1 of oeis-a210452.R1: for `4 < n ≤ 1000` some `k < n` has `k - 1`, `k + 1` prime and
`k`, `k n` practical. For each `n` the file gives `k`. Primality is checked by trial division
(`isPB`, sound by `Nat.prime_def_le_sqrt`). Practicality is checked with no data: the divisor list
of `q` is computed as the divisors up to `√q` followed by their cofactors above `√q` (`divList`,
complete since a divisor above `√q` has its cofactor below), and each divisor must be at most one
plus the sum of the earlier ones (`condOk`), which gives every `k ≤ σ(q)` as a sum of distinct
divisors (`reach_gen`). -/

namespace OMA.A210452H1

open OMA.S_oeis_a210452

def isPB (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (Nat.sqrt n - 1)).all (fun d => n % d != 0)

theorem isPB_sound (n : ℕ) (h : isPB n = true) : n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [isPB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    bne_iff_ne, ne_eq] at h
  obtain ⟨h2, h⟩ := h
  exact ⟨h2, fun m hm hms hdvd => h m ⟨hm, by omega⟩ (Nat.mod_eq_zero_of_dvd hdvd)⟩

def condOk : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: ds => decide (d ≤ S + 1) && condOk (S + d) ds

theorem reach_gen : ∀ (l : List ℕ) (S : ℕ) (T : Finset ℕ),
    (∀ k ≤ S, ∃ s ⊆ T, ∑ d ∈ s, d = k) → (∀ d ∈ l, d ∉ T) → l.Nodup → condOk S l = true →
    ∀ k ≤ S + l.sum, ∃ s ⊆ T ∪ l.toFinset, ∑ d ∈ s, d = k := by
  intro l
  induction l with
  | nil =>
    intro S T hT _ _ _ k hk
    obtain ⟨s, hs, hsum⟩ := hT k (by simpa using hk)
    exact ⟨s, by simpa using hs, hsum⟩
  | cons d ds ih =>
    intro S T hT hdis hnd hc k hk
    simp only [condOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hd, hc⟩ := hc
    rw [List.nodup_cons] at hnd
    have hT' : ∀ k ≤ S + d, ∃ s ⊆ insert d T, ∑ x ∈ s, x = k := by
      intro k hk
      by_cases hkS : k ≤ S
      · obtain ⟨s, hs, hsum⟩ := hT k hkS
        exact ⟨s, hs.trans (Finset.subset_insert _ _), hsum⟩
      · obtain ⟨s, hs, hsum⟩ := hT (k - d) (by omega)
        have hdn : d ∉ s := fun h => hdis d List.mem_cons_self (hs h)
        refine ⟨insert d s, Finset.insert_subset_insert _ hs, ?_⟩
        rw [Finset.sum_insert hdn, hsum]
        omega
    have hdis' : ∀ x ∈ ds, x ∉ insert d T := by
      intro x hx hxT
      rcases Finset.mem_insert.mp hxT with rfl | hxT
      · exact hnd.1 hx
      · exact hdis x (List.mem_cons_of_mem _ hx) hxT
    obtain ⟨s, hs, hsum⟩ := ih (S + d) (insert d T) hT' hdis' hnd.2 hc k
      (by simp only [List.sum_cons] at hk; omega)
    refine ⟨s, ?_, hsum⟩
    intro x hx
    have := hs hx
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons] at this ⊢
    tauto

/-- Divisors of `q` up to `√q`. -/
def small (q : ℕ) : List ℕ := (List.range' 1 (Nat.sqrt q)).filter (fun d => q % d == 0)

/-- All divisors of `q`: those up to `√q`, then their cofactors above `√q`. -/
def divList (q : ℕ) : List ℕ :=
  small q ++ ((small q).reverse.map (fun e => q / e)).filter (fun x => Nat.sqrt q < x)

theorem mem_small (q d : ℕ) : d ∈ small q ↔ 0 < d ∧ d ≤ Nat.sqrt q ∧ q % d = 0 := by
  simp only [small, List.mem_filter, List.mem_range'_1, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, by omega⟩, h3⟩

theorem mem_divList (q d : ℕ) (hq : 0 < q) : d ∈ divList q ↔ d ∣ q := by
  simp only [divList, List.mem_append, List.mem_filter, List.mem_map, List.mem_reverse,
    decide_eq_true_eq, mem_small]
  constructor
  · rintro (⟨_, _, h⟩ | ⟨⟨e, ⟨_, _, he⟩, rfl⟩, _⟩)
    · exact Nat.dvd_of_mod_eq_zero h
    · exact Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero he)
  · intro hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hq
    by_cases hds : d ≤ Nat.sqrt q
    · exact Or.inl ⟨hd0, hds, Nat.mod_eq_zero_of_dvd hd⟩
    · right
      obtain ⟨e, he⟩ := hd
      have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
      have hes : e ≤ Nat.sqrt q := by
        by_contra hc
        have h1 : q < (Nat.sqrt q + 1) * (Nat.sqrt q + 1) := Nat.lt_succ_sqrt q
        have h2 : (Nat.sqrt q + 1) * (Nat.sqrt q + 1) ≤ d * e :=
          Nat.mul_le_mul (by omega) (by omega)
        rw [← he] at h2
        omega
      refine ⟨⟨e, ⟨he0, hes, Nat.mod_eq_zero_of_dvd ⟨d, by rw [he, Nat.mul_comm]⟩⟩, ?_⟩, by omega⟩
      rw [he, Nat.mul_div_cancel _ he0]

/-- Practicality test with no data: the divisor list is computed. -/
def pc (q : ℕ) : Bool :=
  decide (0 < q) && decide (divList q).Nodup && condOk 0 (divList q)

theorem pc_sound (q : ℕ) (h : pc q = true) : Practical q := by
  simp only [pc, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hq, hnd⟩, hc⟩ := h
  have hdivs : (divList q).toFinset = q.divisors := by
    ext d
    simp only [List.mem_toFinset, Nat.mem_divisors]
    rw [mem_divList q d hq]
    exact ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩
  refine ⟨hq, fun k hk => ?_⟩
  rw [← hdivs] at hk ⊢
  rw [List.sum_toFinset _ hnd] at hk
  obtain ⟨s, hs, hsum⟩ := reach_gen (divList q) 0 ∅ (fun k hk => ⟨∅, by simp, by simp; omega⟩)
    (by simp) hnd hc k (by simpa using hk)
  exact ⟨s, by simpa using hs, hsum⟩

def ok (n k : ℕ) : Bool :=
  decide (k < n) && isPB (k - 1) && isPB (k + 1) && pc k && pc (k * n)

def chk : ℕ → List ℕ → Bool
  | _, [] => true
  | n, k :: ws => ok n k && chk (n + 1) ws

theorem ok_sound (n k : ℕ) (h : ok n k = true) : 0 < a n := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hlt, h1⟩, h2⟩, h3⟩, h4⟩ := h
  unfold a
  have hfin : Set.Finite {t : ℕ | P n t} := (Set.finite_Iio n).subset (fun x hx => hx.1)
  exact (Set.ncard_pos hfin).mpr
    ⟨k, hlt, isPB_sound _ h1, isPB_sound _ h2, pc_sound _ h3, pc_sound _ h4⟩

theorem chk_sound : ∀ (ws : List ℕ) (n : ℕ), chk n ws = true → ∀ m, n ≤ m →
    m < n + ws.length → 0 < a m := by
  intro ws
  induction ws with
  | nil => intro n _ m h1 h2; simp at h2; omega
  | cons w ws ih =>
    intro n h m h1 h2
    simp only [chk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e; exact ok_sound _ w h.1
    · exact ih (n + 1) h.2 m (by omega) (by simp at h2; omega)

set_option maxRecDepth 100000 in
def o0 : List ℕ :=
  [4, 4, 4, 4, 4, 4, 6, 4, 6, 4, 4, 4, 12, 4, 12, 4, 4, 4, 12, 4, 4, 4, 4, 4, 12, 4, 18, 4, 4, 6, 4, 4, 18, 6, 4, 4, 30, 4, 30, 4, 4, 6, 30, 4, 4, 4, 4, 4, 30, 4, 4, 4, 4, 6, 30, 4, 30, 12, 4, 4, 4, 4, 30, 4, 4, 4, 30, 4, 30, 12, 4, 4, 4, 4, 42, 4, 4, 12, 42, 4, 4, 12, 4, 4, 42, 4, 4, 4, 6, 12, 4, 4, 42, 4, 4, 4, 60, 4, 60, 4, 4, 12, 60, 4, 60, 4, 6, 4, 60, 4, 4, 4, 4, 12, 4, 4, 6, 12, 12, 4, 4, 4, 60, 4, 12, 4, 60, 4, 4, 18, 4, 4, 60, 4, 60, 4, 12, 18, 6, 4, 4, 18, 4, 6, 60, 4, 60, 4, 4, 4, 4, 4, 60, 18, 12, 4, 4, 4, 60, 6, 4, 18, 60, 4, 6, 4, 4, 6, 72, 4, 4, 4, 12, 18, 72, 4, 72, 4, 12, 4, 4, 4, 6, 6, 4, 4, 72, 4, 72, 30, 4, 4, 108, 4, 108, 4, 12, 30, 4, 4, 4, 30, 4, 4, 6, 4, 108, 6, 12, 30, 4, 4, 4, 30, 12, 4, 6, 4, 108, 4, 4, 30, 108, 4, 108, 4, 4, 4, 108, 4, 6, 6, 12, 4, 108, 4, 108, 4, 4, 6, 4, 4, 6, 4, 12, 4, 108, 4, 6, 30]

set_option maxRecDepth 100000 in
theorem len0 : o0.length = 250 := rfl

set_option maxRecDepth 100000 in
theorem k0 : chk 5 o0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o1 : List ℕ :=
  [4, 4, 108, 4, 4, 4, 4, 30, 108, 4, 6, 4, 12, 12, 108, 4, 108, 4, 4, 30, 4, 4, 108, 30, 4, 4, 108, 4, 150, 12, 4, 4, 4, 4, 12, 4, 18, 12, 150, 4, 6, 4, 4, 30, 6, 4, 4, 30, 18, 4, 6, 4, 150, 4, 18, 4, 150, 4, 150, 30, 4, 12, 150, 4, 6, 4, 18, 4, 12, 4, 4, 30, 18, 4, 4, 4, 150, 12, 4, 30, 6, 4, 150, 4, 18, 4, 6, 4, 4, 4, 4, 42, 150, 4, 150, 4, 4, 4, 150, 4, 6, 12, 4, 42, 150, 4, 12, 42, 4, 4, 6, 4, 150, 4, 4, 4, 4, 4, 150, 4, 4, 4, 6, 4, 180, 4, 30, 42, 180, 4, 4, 42, 4, 12, 180, 4, 12, 4, 30, 42, 12, 4, 180, 42, 4, 4, 180, 6, 6, 12, 4, 4, 6, 4, 180, 4, 30, 12, 6, 4, 12, 4, 30, 4, 180, 4, 180, 42, 4, 4, 4, 6, 6, 12, 4, 4, 180, 4, 180, 4, 4, 12, 12, 6, 180, 4, 4, 4, 180, 4, 12, 42, 30, 4, 180, 4, 6, 12, 30, 60, 4, 4, 180, 60, 4, 4, 180, 4, 180, 4, 4, 60, 180, 4, 6, 4, 30, 4, 6, 6, 4, 4, 4, 60, 180, 4, 6, 60, 4, 4, 12, 4, 180, 4, 30, 4, 180, 4, 12, 4, 4, 4, 6, 6, 180, 4, 30, 60, 180, 4]

set_option maxRecDepth 100000 in
theorem len1 : o1.length = 250 := rfl

set_option maxRecDepth 100000 in
theorem k1 : chk 255 o1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o2 : List ℕ :=
  [12, 4, 4, 18, 180, 4, 6, 4, 4, 60, 12, 4, 6, 4, 30, 4, 180, 4, 180, 18, 4, 60, 12, 4, 12, 4, 4, 4, 6, 6, 12, 6, 30, 60, 4, 4, 180, 60, 30, 4, 12, 4, 180, 18, 4, 4, 12, 4, 6, 60, 4, 18, 228, 4, 6, 4, 4, 60, 240, 4, 12, 60, 4, 6, 240, 4, 240, 4, 30, 4, 4, 4, 240, 6, 30, 4, 6, 12, 6, 6, 4, 60, 240, 4, 12, 4, 30, 4, 240, 4, 4, 18, 30, 4, 240, 4, 240, 4, 4, 18, 4, 12, 240, 4, 4, 4, 6, 4, 240, 60, 4, 4, 240, 12, 240, 4, 4, 60, 6, 4, 4, 60, 4, 18, 12, 4, 240, 6, 30, 60, 12, 4, 4, 4, 4, 4, 240, 12, 240, 4, 4, 6, 240, 4, 6, 4, 4, 18, 240, 12, 12, 4, 4, 4, 240, 4, 240, 60, 4, 6, 4, 4, 12, 18, 30, 4, 6, 4, 240, 60, 4, 4, 240, 12, 6, 4, 30, 4, 240, 4, 12, 4, 30, 4, 6, 4, 240, 18, 4, 60, 12, 4, 12, 60, 30, 4, 240, 4, 12, 4, 4, 60, 12, 4, 240, 4, 4, 6, 12, 4, 4, 18, 42, 60, 240, 4, 12, 6, 42, 18, 4, 4, 240, 4, 4, 4, 12, 4, 240, 72, 4, 4, 6, 4, 240, 4, 4, 4, 240, 4, 12, 72, 4, 4, 12, 4, 312, 4, 42, 4]

set_option maxRecDepth 100000 in
theorem len2 : o2.length = 250 := rfl

set_option maxRecDepth 100000 in
theorem k2 : chk 505 o2 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
def o3 : List ℕ :=
  [12, 4, 312, 72, 4, 4, 312, 12, 12, 18, 4, 72, 6, 4, 312, 4, 42, 18, 312, 4, 4, 6, 4, 72, 12, 4, 6, 6, 4, 4, 12, 12, 312, 30, 42, 4, 12, 4, 6, 72, 4, 30, 312, 4, 12, 4, 4, 72, 6, 4, 4, 4, 42, 6, 312, 4, 312, 4, 42, 4, 12, 4, 12, 108, 4, 4, 312, 12, 312, 6, 4, 4, 312, 4, 312, 4, 42, 4, 4, 12, 12, 4, 4, 108, 312, 4, 12, 108, 42, 30, 4, 4, 4, 4, 42, 4, 12, 4, 420, 4, 4, 6, 420, 4, 420, 4, 4, 108, 420, 4, 18, 108, 4, 4, 6, 4, 6, 6, 6, 6, 4, 4, 420, 108, 42, 4, 420, 4, 420, 4, 4, 108, 420, 4, 12, 4, 4, 30, 12, 12, 18, 4, 4, 108, 12, 4, 12, 4, 4, 6, 18, 12, 420, 30, 6, 4, 420, 4, 6, 108, 4, 30, 12, 4, 420, 4, 42, 108, 6, 4, 4, 108, 6, 4, 420, 4, 4, 30, 42, 108, 4, 4, 420, 4, 42, 4, 420, 12, 12, 4, 4, 4, 420, 4, 6, 4, 60, 4, 420, 4, 18, 30, 4, 108, 12, 4, 18, 4, 6, 30, 18, 4, 420, 4, 4, 6, 420, 4, 12, 108, 4, 4, 420, 12, 6, 4, 6, 108, 420, 4, 18, 6, 4, 4, 12, 4, 420, 4, 60, 4, 18, 4, 420, 108, 4, 4]

set_option maxRecDepth 100000 in
theorem len3 : o3.length = 246 := rfl

set_option maxRecDepth 100000 in
theorem k3 : chk 755 o3 = true := by
  decide +kernel

theorem step : OMA.R_oeis_a210452_R1.H1 := by
  intro n h1 h2
  by_cases e0 : n < 255
  · exact chk_sound o0 5 k0 n (by omega) (by rw [len0]; omega)
  by_cases e1 : n < 505
  · exact chk_sound o1 255 k1 n (by omega) (by rw [len1]; omega)
  by_cases e2 : n < 755
  · exact chk_sound o2 505 k2 n (by omega) (by rw [len2]; omega)
  by_cases e3 : n < 1001
  · exact chk_sound o3 755 k3 n (by omega) (by rw [len3]; omega)
  omega

end OMA.A210452H1

theorem OMA.solution : OMA.R_oeis_a210452_R1.H1 := OMA.A210452H1.step
