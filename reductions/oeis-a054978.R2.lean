import OMAStatements.S_oeis_a054978
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Function.Iterate

-- Alternative reduction of oeis-a054978 by @zebramaster.
-- Work away from the leading diagonal. The first assumption only checks
-- sparse column boundaries. The second counts odd bits in rectangles,
-- comparing with the original gaps, without any maximum over later rows.
namespace OMA.R_oeis_a054978_R2

open OMA.S_oeis_a054978
open Finset

/-- Check selected endpoints up to a depth strictly below the endpoint. -/
def H1 : Prop :=
  ∀ m lo : ℕ, let D := 2 ^ m;
    200 ≤ lo → D ∣ lo → 32 * D * D ≤ lo → lo < 128 * D * D →
    ∀ t, 24 * D ≤ t → t ≤ lo - lo / 16 → gilbreathRow t (lo - t) ≤ 2

/-- Parity mass to the left of each block dominates its initial gaps.
The summands can be computed by binary differencing from lucky j / 2. -/
def H2 : Prop :=
  ∀ m lo : ℕ, let D := 2 ^ m;
    200 ≤ lo → D ∣ lo → 32 * D * D ≤ lo → lo < 128 * D * D →
    ∀ i, lo + 1 - 24 * D ≤ i → i ≤ lo + D →
    3 ^ (m+1) * (gilbreathRow 1 (i-1) / 2 + D - 3) <
      ∑ r ∈ range D, ∑ t ∈ range (lo - lo / 16 - 24 * D - 2 * D),
        gilbreathRow (24 * D + t) (lo - r - (24 * D + t)) / 2 % 2

/- Trace a terminal value above B back to a parent of no smaller size.
The path only steps to the right in forward time. When it stays put, its
loss is exactly the previous entry in the same row. -/
theorem high_path (v : ℕ → ℕ → ℕ) (D T B : ℕ)
    (hstep : ∀ t < T, ∀ i < D,
      v (t+1) (i+1) = (v t (i+1) - v t i) + (v t i - v t (i+1)))
    (hb : ∀ t ≤ T, v t 0 ≤ B) (k : ℕ) (hk : k ≤ D) (hbig : B < v T k) :
    ∃ p : ℕ → ℕ, p T = k ∧
      (∀ t ≤ T, 0 < p t ∧ p t ≤ D) ∧
      (∀ t < T, p t ≤ p (t+1) ∧ p (t+1) ≤ p t + 1 ∧
        v (t+1) (p (t+1)) ≤ v t (p t) ∧
        (p t = p (t+1) → v (t+1) (p (t+1)) + v t (p t - 1) = v t (p t))) := by
  induction T generalizing k with
  | zero =>
    have hp : 0 < k := by
      by_contra! he
      have heq : k = 0 := by omega
      rw [heq] at hbig
      exact (Nat.not_lt_of_ge (hb 0 (Nat.le_refl _))) hbig
    exact ⟨fun _ => k, rfl, fun _ _ => ⟨hp, hk⟩, fun _ h => by omega⟩
  | succ T ih =>
    cases k with
    | zero => exact False.elim ((Nat.not_lt_of_ge (hb _ (Nat.le_refl _))) hbig)
    | succ i =>
      have h := hstep T (by omega) i (by omega)
      have pick : ∃ a, a ≤ i + 1 ∧ i + 1 ≤ a + 1 ∧ v (T+1) (i+1) ≤ v T a ∧
          (a = i + 1 → v (T+1) (i+1) + v T (a - 1) = v T a) := by
        by_cases hc : v T i ≤ v T (i+1)
        · exact ⟨i+1, by omega, by omega, by omega, fun _ => by
            rw [Nat.add_sub_cancel]
            omega⟩
        · exact ⟨i, by omega, by omega, by omega, fun he => by omega⟩
      obtain ⟨a, hlo, hhi, hl, hs⟩ := pick
      obtain ⟨p, hend, hc, ht⟩ := ih (fun t h => hstep t (by omega))
        (fun t h => hb t (by omega)) a (by omega) (by omega)
      let q : ℕ → ℕ := fun t => if t ≤ T then p t else i + 1
      have hsame (t : ℕ) (h : t ≤ T) : q t = p t := if_pos h
      have hlast : q (T+1) = i + 1 := if_neg (by omega)
      refine ⟨q, hlast, ?_, ?_⟩
      · intro t h
        by_cases he : t ≤ T
        · rw [hsame t he]
          exact hc t he
        · have heq : t = T + 1 := by omega
          rw [heq, hlast]
          omega
      · intro t h
        by_cases he : t < T
        · rw [hsame t (by omega), hsame (t+1) (by omega)]
          exact ht t he
        · have heq : t = T := by omega
          rw [heq, hsame T (by omega), hend, hlast]
          exact ⟨hlo, hhi, hl, hs⟩

/- Truncating to columns strictly left of the path creates a parity
defect only in the column immediately before its current position. -/
private theorem one_step (v F : ℕ → ℕ → ℕ) (D t p q : ℕ)
    (hstep : ∀ i < D,
      v (t+1) (i+1) = (v t (i+1) - v t i) + (v t i - v t (i+1)))
    (hp : 0 < p) (hpD : p ≤ D) (hlo : p ≤ q) (hhi : q ≤ p + 1)
    (hl : v (t+1) q ≤ v t p)
    (hs : p = q → v (t+1) q + v t (p - 1) = v t p)
    (hF : ∀ j, F t j = if j < p then v t j % 2 else 0)
    (hG : ∀ j, F (t+1) j = if j < q then v (t+1) j % 2 else 0) :
    (∑ j ∈ Finset.range D, (F t j + F t (j+1) + F (t+1) (j+1)) % 2)
      + v (t+1) q + p ≤ v t p + q := by
  rw [Finset.sum_eq_single (p-1)]
  · by_cases he : p = q
    · have h := hs he
      rw [hF, hF, hG, if_pos (by omega), if_neg (by omega), if_neg (by omega)]
      omega
    · omega
  · intro j hj hne
    have hjD := Finset.mem_range.mp hj
    rw [hF, hF, hG]
    by_cases he : j < p
    · rw [if_pos he, if_pos (by omega), if_pos (by omega)]
      have h := hstep j hjD
      omega
    · rw [if_neg he, if_neg (by omega), if_neg (by omega)]
      rfl
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

/-- A surviving high entry forces a sparse family of parity defects
whose traces reproduce the original boundary and vanish at width D. -/
theorem defects (v : ℕ → ℕ → ℕ) (D T B M : ℕ)
    (hstep : ∀ t < T, ∀ i < D,
      v (t+1) (i+1) = (v t (i+1) - v t i) + (v t i - v t (i+1)))
    (hb : ∀ t ≤ T, v t 0 ≤ B) (hm : ∀ k ≤ D, v 0 k ≤ M)
    (hbig : ∃ k ≤ D, B < v T k) :
    ∃ F : ℕ → ℕ → ℕ, (∀ t ≤ T, F t 0 = v t 0 % 2) ∧ (∀ t ≤ T, F t D = 0) ∧
      (∑ j ∈ Finset.range D, ∑ t ∈ Finset.range T,
        (F t j + F t (j+1) + F (t+1) (j+1)) % 2) + B + 2 ≤ M + D := by
  obtain ⟨k, hk, htop⟩ := hbig
  obtain ⟨p, hend, hcol, hpath⟩ := high_path v D T B hstep hb k hk htop
  let F : ℕ → ℕ → ℕ := fun t j => if j < p t then v t j % 2 else 0
  refine ⟨F, fun t ht => if_pos (hcol t ht).1,
    fun t ht => if_neg (Nat.not_lt_of_ge (hcol t ht).2), ?_⟩
  have total (n : ℕ) (hn : n ≤ T) :
      (∑ t ∈ Finset.range n, ∑ j ∈ Finset.range D,
        (F t j + F t (j+1) + F (t+1) (j+1)) % 2)
        + v n (p n) + p 0 ≤ v 0 (p 0) + p n := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨hp, hpD⟩ := hcol n (by omega)
      obtain ⟨hlo, hhi, hl, hs⟩ := hpath n (by omega)
      have localBound := one_step v F D n (p n) (p (n+1)) (hstep n (by omega))
        hp hpD hlo hhi hl hs (fun _ => rfl) (fun _ => rfl)
      have prev := ih (by omega)
      rw [Finset.sum_range_succ]
      omega
  rw [Finset.sum_comm]
  have h := total T (Nat.le_refl _)
  rw [hend] at h
  have hp := (hcol 0 (by omega)).1
  have h0 := hm (p 0) (hcol 0 (by omega)).2
  omega

/-- At a power of two, every interior contribution cancels in pairs. -/
theorem dyadic (f : ℕ → ℕ) (m t : ℕ) :
    ((fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2)^[2 ^ m]) f t = (f t + f (t + 2 ^ m)) % 2 := by
  induction m generalizing f t with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, Nat.mul_two, Function.iterate_add_apply, ih, ih, ih,
      Nat.add_assoc]
    omega

private theorem initial (g : ℕ → ℕ) (L T : ℕ) (h : L ≤ T) :
    (∑ t ∈ Finset.range L, g t) ≤ ∑ t ∈ Finset.range T, g t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add]
  exact Nat.le_add_right _ _

/-- The two halves of the time interval see at most three copies of the
mass on a single row of the smaller interval. -/
private theorem pair_bound (g : ℕ → ℕ) (m L : ℕ) :
    (∑ t ∈ Finset.range L, g t % 2) +
    (∑ t ∈ Finset.range L, ((fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2)^[2 ^ m]) g t % 2) ≤
    3 * (∑ t ∈ Finset.range (L + 2 ^ m), g t % 2) := by
  have h₀ := initial (fun t => g t % 2) L (L + 2 ^ m) (Nat.le_add_right _ _)
  have h₁ : (∑ t ∈ Finset.range L, g (2 ^ m + t) % 2) ≤
      ∑ t ∈ Finset.range (L + 2 ^ m), g t % 2 := by
    rw [Nat.add_comm L, Finset.sum_range_add]
    exact Nat.le_add_left _ _
  have h₂ : (∑ t ∈ Finset.range L, ((fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2)^[2 ^ m]) g t % 2) ≤
      (∑ t ∈ Finset.range L, g t % 2) +
      (∑ t ∈ Finset.range L, g (2 ^ m + t) % 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [dyadic, Nat.add_comm t]
    omega
  omega

/-- For an initial interval long enough to contain the dependence cone,
each doubling of the number of rows costs at most a factor of three. -/
theorem mass_sharp (f : ℕ → ℕ) (m L T : ℕ) (ht : L + 2 ^ m ≤ T + 1) :
    (∑ r ∈ Finset.range (2 ^ m), ∑ t ∈ Finset.range L, (((fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2)^[r]) f t) % 2) ≤
    3 ^ m * ∑ t ∈ Finset.range T, f t % 2 := by
  induction m generalizing L with
  | zero =>
    simp only [pow_zero, Finset.sum_range_one, Function.iterate_zero_apply, one_mul]
    exact initial (fun t => f t % 2) L T (by simpa using ht)
  | succ m ih =>
    rw [pow_succ, Nat.mul_two] at ht ⊢
    rw [Finset.sum_range_add, ← Finset.sum_add_distrib]
    have h := ih (L + 2 ^ m) (by omega)
    calc
      _ ≤ ∑ r ∈ Finset.range (2 ^ m),
            3 * (∑ t ∈ Finset.range (L + 2 ^ m), ((fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2)^[r]) f t % 2) := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [Function.iterate_add_apply]
        exact pair_bound (((fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2)^[r]) f) m L
      _ ≤ _ := by
        rw [← Finset.mul_sum, pow_succ, Nat.mul_comm (3 ^ m), Nat.mul_assoc]
        exact Nat.mul_le_mul_left 3 h

theorem mass (f : ℕ → ℕ) (m L T : ℕ) (ht : L + 2 ^ m ≤ T) :
    (∑ r ∈ Finset.range (2 ^ m), ∑ t ∈ Finset.range L, (((fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2)^[r]) f t) % 2) ≤
    3 ^ m * ∑ t ∈ Finset.range T, f t % 2 :=
  mass_sharp f m L T (by omega)

/-- One column of the truncated triangle differs from the derivative of
the next by a sparse error. The identity is linear at all higher orders. -/
theorem one (F : ℕ → ℕ → ℕ) (j r t : ℕ) :
    (((fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2)^[r]) (fun u => F u j) t) % 2 =
      ((((fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2)^[r]) (fun t => (F t j + F t (j+1) + F (t+1) (j+1)) % 2) t) + ((fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2)^[r+1]) (fun u => F u (j+1)) t) % 2 := by
  induction r generalizing t with
  | zero =>
    simp only [Nat.zero_add, Function.iterate_zero_apply, Function.iterate_one]
    omega
  | succ r ih =>
    have ha := ih t
    have hb := ih (t+1)
    rw [Function.iterate_succ_apply' (fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2) r, Function.iterate_succ_apply' (fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2) r,
      Function.iterate_succ_apply' (fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2) (r+1)]
    dsimp only
    omega

theorem local_eq (f g : ℕ → ℕ) (r t : ℕ)
    (h : ∀ i ≤ r, f (t+i) % 2 = g (t+i) % 2) :
    ((fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2)^[r]) f t % 2 = ((fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2)^[r]) g t % 2 := by
  induction r generalizing t with
  | zero => simpa using h 0 (by omega)
  | succ r ih =>
    have a := ih t (fun i hi => h i (by omega))
    have b := ih (t+1) (fun i hi => by
      simpa only [Nat.add_assoc, Nat.add_comm 1 i] using h (i+1) (by omega))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    omega

theorem reaching (F : ℕ → ℕ → ℕ) (n r t : ℕ) :
    ((fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2)^[r]) (fun u => F u 0) t % 2 ≤
      (∑ j ∈ range n, ((fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2)^[r+j]) (fun t => (F t j + F t (j+1) + F (t+1) (j+1)) % 2) t % 2) +
        ((fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2)^[r+n]) (fun u => F u n) t % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := one F n (r+n) t
    rw [sum_range_succ, ← Nat.add_assoc r n 1]
    omega

theorem col (F : ℕ → ℕ → ℕ) (D T : ℕ) (hD : ∀ t ≤ T, F t D = 0)
    (r t : ℕ) (ht : t + r + D ≤ T) :
    ((fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2)^[r]) (fun u => F u 0) t % 2 ≤
      ∑ j ∈ range D, ((fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2)^[r+j]) (fun t => (F t j + F t (j+1) + F (t+1) (j+1)) % 2) t % 2 := by
  have hz := local_eq (fun u => F u D) (fun _ => 0) (r+D) t
    (fun i hi => by rw [hD _ (by omega)])
  have hzero (n : ℕ) : ((fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2)^[n]) (fun _ => 0) = fun _ => 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
  rw [hzero] at hz
  have hn := reaching F D r t
  rw [hz] at hn
  exact hn

/-- A rectangle of the original triangle is supported on translated
Pascal triangles, one per nonzero defect. -/
theorem spread
    (F : ℕ → ℕ → ℕ) (D T m L : ℕ) (hD : ∀ t ≤ T, F t D = 0)
    (hd : D ≤ 2^m) (ht : L + 2^(m+1) ≤ T) :
    (∑ r ∈ range (2 ^ m), ∑ t ∈ range L, ((fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2)^[r]) (fun u => F u 0) t % 2) ≤
        3 ^ (m+1) * ∑ j ∈ range D, ∑ t ∈ range T, (F t j + F t (j+1) + F (t+1) (j+1)) % 2 := by
  have hx : 2^(m+1) = 2^m * 2 := Nat.pow_succ _ _
  calc
    _ ≤ ∑ r ∈ range (2^m), ∑ t ∈ range L, ∑ j ∈ range D,
          ((fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2)^[r+j]) (fun t => (F t j + F t (j+1) + F (t+1) (j+1)) % 2) t % 2 := by
      refine sum_le_sum fun r hr => sum_le_sum fun t h => col F D T hD r t ?_
      have := mem_range.mp hr
      have := mem_range.mp h
      omega
    _ = ∑ j ∈ range D, ∑ r ∈ range (2^m), ∑ t ∈ range L,
          ((fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2)^[r+j]) (fun t => (F t j + F t (j+1) + F (t+1) (j+1)) % 2) t % 2 := by
      rw [sum_comm (s := range D) (t := range (2^m))]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range.mp hj
      have h := mass (fun t => (F t j + F t (j+1) + F (t+1) (j+1)) % 2) (m+1) L T ht
      have he : ∀ t, (F t j + F t (j+1) + F (t+1) (j+1)) % 2 % 2 = (F t j + F t (j+1) + F (t+1) (j+1)) % 2 := fun t => Nat.mod_mod _ _
      simp only [he] at h
      refine le_trans ?_ h
      let a (r : ℕ) := ∑ t ∈ range L, ((fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2)^[r]) (fun t => (F t j + F t (j+1) + F (t+1) (j+1)) % 2) t % 2
      change (∑ r ∈ range (2^m), a (r+j)) ≤ ∑ r ∈ range (2^(m+1)), a r
      have hs : (∑ r ∈ range (2^m), a (r+j)) ≤ ∑ r ∈ range (j + 2^m), a r := by
        rw [sum_range_add]
        simp only [Nat.add_comm _ j]
        exact Nat.le_add_left _ _
      exact hs.trans (sum_le_sum_of_subset (range_mono (by omega)))

theorem left_trace (E : ℕ → ℕ → ℕ)
    (he : ∀ k t, t+1 ≤ k → E k (t+1) =
      (E k t - E (k-1) t) + (E (k-1) t - E k t)) (lo S r t : ℕ) (g : ℕ → ℕ)
    (h : S + t + r ≤ lo)
    (hg : ∀ i ≤ r, g (t+i) = E lo (S+(t+i)) % 2) :
    ((fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2)^[r]) g t % 2 = E (lo-r) (S+t) % 2 := by
  induction r generalizing t with
  | zero =>
    change g t % 2 = E lo (S+t) % 2
    have hh : g t = E lo (S+t) % 2 := hg 0 (Nat.le_refl _)
    rw [hh]
    exact Nat.mod_mod _ _
  | succ r ih =>
    have ha := ih t (by omega) (fun i hi => hg i (by omega))
    have hb := ih (t+1) (by omega) (fun i hi => by
      simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hg (i+1) (by omega))
    have hs := he (lo-r) (S+t) (by omega)
    rw [show lo-r-1 = lo-(r+1) by omega, Nat.add_assoc S t 1] at hs
    rw [Function.iterate_succ_apply']
    omega

/-- No uniform lower bound on individual columns or short windows is needed. -/
theorem strip (E : ℕ → ℕ → ℕ)
    (he : ∀ k t, t+1 ≤ k → E k (t+1) =
      (E k t - E (k-1) t) + (E (k-1) t - E k t)) (lo D S T B M m L : ℕ)
    (hEnd : S + T ≤ lo) (hd : D ≤ 2^m) (ht : L + 2^(m+1) ≤ T)
    (hb : ∀ u, S ≤ u → u ≤ S + T → E lo u ≤ B)
    (hm : ∀ k ≤ D, E (lo+k) S ≤ M)
    (hw : 3^(m+1) * (M + D - (B+2)) < (∑ r ∈ range (2^m), ∑ t ∈ range L, E (lo-r) (S+t) % 2)) :
    ∀ k ≤ D, E (lo+k) (S+T) ≤ B := by
  let v (t k : ℕ) := E (lo+k) (S+t)
  have hstep (t : ℕ) (h : t < T) (i : ℕ) (_hi : i < D) :
      v (t+1) (i+1) = (v t (i+1) - v t i) + (v t i - v t (i+1)) := by
    have eq := he (lo+(i+1)) (S+t) (by omega)
    rw [show lo+(i+1)-1 = lo+i by omega, Nat.add_assoc S t 1] at eq
    exact eq
  have hb' (t : ℕ) (h : t ≤ T) : v t 0 ≤ B := hb (S+t) (by omega) (by omega)
  have hm' (k : ℕ) (hk : k ≤ D) : v 0 k ≤ M := hm k hk
  intro k hk
  by_contra! hbad
  have hhigh : B < v T k := hbad
  obtain ⟨F, h0, hD, hevents⟩ := defects v D T B M hstep hb' hm' ⟨k,hk,hhigh⟩
  have hlim : (∑ j ∈ range D, ∑ t ∈ range T, (F t j + F t (j+1) + F (t+1) (j+1)) % 2) ≤ M + D - (B+2) := by
    omega
  have hs := spread F D T m L hD hd ht
  have hEq : (∑ r ∈ range (2^m), ∑ t ∈ range L, E (lo-r) (S+t) % 2) =
      ∑ r ∈ range (2 ^ m), ∑ t ∈ range L, ((fun (g : ℕ → ℕ) (i : ℕ) => (g i + g (i+1)) % 2)^[r]) (fun u => F u 0) t % 2 := by
    refine sum_congr rfl fun r hr => sum_congr rfl fun t hu => ?_
    have hr' := mem_range.mp hr
    have hu' := mem_range.mp hu
    rw [Nat.pow_succ] at ht
    symm
    refine left_trace E he lo S r t _ (by omega) ?_
    intro i hi
    rw [h0 (t+i) (by omega)]
    rfl
  rw [hEq] at hw
  exact (Nat.not_lt_of_ge (hs.trans (Nat.mul_le_mul_left _ hlim))) hw

private theorem odd_sieve (s j : ℕ) : luckySieve s j % 2 = 1 := by
  induction s generalizing j with
  | zero => simp [luckySieve]
  | succ s ih => exact ih _

private theorem uniform_parity (t j : ℕ) : gilbreathRow t j % 2 = if t = 0 then 1 else 0 := by
  induction t generalizing j with
  | zero => exact odd_sieve j j
  | succ t ih =>
    have hl := ih j
    have hr := ih (j+1)
    rw [gilbreathRow, if_neg (Nat.succ_ne_zero t)]
    have := Int.natAbs_eq_iff.mp (rfl :
      ((gilbreathRow t (j + 1) : ℤ) - gilbreathRow t j).natAbs = _)
    omega

private theorem step (k t : ℕ) (hk : t+1 ≤ k) :
    gilbreathRow (t+1) (k-(t+1)) / 2 =
      (gilbreathRow t (k-t) / 2 - gilbreathRow t (k-1-t) / 2) +
      (gilbreathRow t (k-1-t) / 2 - gilbreathRow t (k-t) / 2) := by
  have hl := uniform_parity t (k-t)
  have hr := uniform_parity t (k-1-t)
  rw [gilbreathRow, show k-(t+1)+1 = k-t by omega, show k-(t+1) = k-1-t by omega]
  have := Int.natAbs_eq_iff.mp (rfl :
    ((gilbreathRow t (k-t) : ℤ) - gilbreathRow t (k-1-t)).natAbs = _)
  omega

private theorem block_band (x : ℕ) (hx : 32 ≤ x) :
    ∃ m : ℕ, 32 * 4^m ≤ x ∧ x < 128 * 4^m := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases small : x < 128
    · exact ⟨0, hx, small⟩
    obtain ⟨m, h₁, h₂⟩ := ih (x / 4) (by omega) (by omega)
    refine ⟨m+1, ?_⟩
    rw [Nat.pow_succ]
    omega

/-- The widths double when the right endpoint passes a power of four
times 32. Each such transition is aligned with both adjacent widths. -/
theorem blocks (k : ℕ) (hk : 200 < k) :
    ∃ m lo : ℕ, let D := 2 ^ m
    200 ≤ lo ∧ D ∣ lo ∧ 32 * D * D ≤ lo ∧ lo < 128 * D * D ∧
    24 * D + 2 * D ≤ lo - lo / 16 ∧ lo < k ∧ k ≤ lo+D := by
  obtain ⟨m, a, b⟩ := block_band (k - 1) (by omega)
  let D := 2 ^ m
  let lo := D * ((k - 1) / D)
  have hpow : 4 ^ m = D * D := Nat.mul_pow 2 2 m
  rw [hpow, ← Nat.mul_assoc] at a b
  have hp : 0 < D := Nat.two_pow_pos _
  have hb : 32 * D * D ≤ lo := by
    have h := (Nat.le_div_iff_mul_le hp).mpr a
    have hh := Nat.mul_le_mul_right D h
    rw [Nat.mul_comm ((k - 1) / D)] at hh
    exact hh
  have he : (k - 1) % D + lo = k - 1 := Nat.mod_add_div _ _
  have hr := Nat.mod_lt (k - 1) hp
  have hc : 32 * D ≤ 32 * D * D := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (32 * D) (show 1 ≤ D by omega)
  have h200 : 200 ≤ lo := by
    by_cases h : D ≤ 2
    · obtain h₁ | h₂ : D = 1 ∨ D = 2 := by omega
      · simp [lo, h₁]; omega
      · dsimp only [lo]; rw [h₂]; omega
    · have h₃ := Nat.mul_le_mul_left (32 * D) (show 3 ≤ D by omega)
      omega
  have hu : lo < 128 * D * D := by omega
  exact ⟨m, lo, h200, ⟨(k - 1) / D, rfl⟩, hb, hu, by omega, by omega, by omega⟩

private theorem prefix_lower (s j : ℕ) : 2 * j + 1 ≤ luckySieve s j := by
  induction s generalizing j with
  | zero => exact Nat.le_refl _
  | succ s ih =>
    rw [luckySieve]
    exact Nat.le_trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)) 1)
      (ih _)

private theorem prefix_stable (s j : ℕ) (h : j ≤ s) : luckySieve s j = lucky j := by
  induction s with
  | zero =>
    obtain rfl : j = 0 := by omega
    rfl
  | succ s ih =>
    by_cases hj : j ≤ s
    · have hdiv : j < luckySieve s (s+1) - 1 := by
        have := prefix_lower s (s+1)
        omega
      rw [luckySieve, Nat.div_eq_of_lt hdiv, Nat.add_zero]
      exact ih hj
    · obtain rfl : j = s+1 := by omega
      rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem small_row : ∀ j : ℕ, j + 29 ≤ 200 → gilbreathRow 29 j ≤ 2 := by
  let decode := fun (ds : List ℕ) (k : ℕ) =>
    2 * ds.foldl (fun i r => i + i / (r - 1)) k + 1
  let pivots : ℕ → List ℕ := Nat.rec [] (fun s prior => decode prior (s+1) :: prior)
  have hdec (s j : ℕ) : decode (pivots s) j = luckySieve s j := by
    induction s generalizing j with
    | zero => rfl
    | succ s ih =>
      rw [luckySieve]
      change decode (pivots s) (j + j / (decode (pivots s) (s+1) - 1)) = _
      rw [ih, ih]
  let rows : ℕ → List ℕ := Nat.rec ((List.range 201).map (decode (pivots 200)))
    (fun _ prior => prior.zipWith (fun x y : ℕ => ((y : ℤ) - x).natAbs) prior.tail)
  have hlen (t : ℕ) : (rows t).length = 201 - t := by
    induction t with
    | zero => simp [rows]
    | succ t ih =>
      change ((rows t).zipWith (fun x y : ℕ => ((y : ℤ) - x).natAbs)
        (rows t).tail).length = _
      rw [List.length_zipWith, List.length_tail, Nat.min_eq_right (Nat.sub_le ..), ih]
      omega
  have hentry (t j : ℕ) (hj : j < (rows t).length) : (rows t)[j] = gilbreathRow t j := by
    induction t generalizing j with
    | zero =>
      change ((List.range 201).map (decode (pivots 200)))[j]'hj = _
      simp only [List.getElem_map, List.getElem_range, gilbreathRow]
      rw [hdec, prefix_stable]
      rw [hlen] at hj
      omega
    | succ t ih =>
      change ((rows t).zipWith (fun x y : ℕ => ((y : ℤ) - x).natAbs)
        (rows t).tail)[j]'hj = _
      simp only [List.getElem_zipWith, List.getElem_tail, gilbreathRow]
      rw [ih, ih]
  have checked : (rows 29).all (fun x => decide (x ≤ 2)) = true := by
    dsimp only [rows, pivots, decode]
    decide +kernel
  intro j hj
  have hlt : j < (rows 29).length := by rw [hlen]; omega
  have hmem := List.getElem_mem (l := rows 29) (n := j) hlt
  have h := List.all_eq_true.mp checked _ hmem
  rw [hentry] at h
  simpa using h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem early : ∀ k : ℕ, 1 ≤ k → k ≤ 200 →
    gilbreathRow (k-k/16) (k-(k-k/16)) / 2 ≤ 1 := by
  have first : ∀ i : Fin 31, 1 ≤ i.val →
      gilbreathRow (i.val-i.val/16) (i.val-(i.val-i.val/16)) / 2 ≤ 1 := by
    decide +kernel
  have later (t j : ℕ) (ht : 29 ≤ t) (h : j + t ≤ 200) : gilbreathRow t j ≤ 2 := by
    induction t generalizing j with
    | zero => omega
    | succ t ih =>
      by_cases he : t+1 = 29
      · rw [he]
        exact small_row j (by omega)
      have hl := ih j (by omega) (by omega)
      have hr := ih (j+1) (by omega) (by omega)
      rw [gilbreathRow]
      have := Int.natAbs_eq_iff.mp (rfl :
        ((gilbreathRow t (j+1) : ℤ) - gilbreathRow t j).natAbs = _)
      omega
  intro k hk h
  by_cases hsmall : k < 31
  · exact first ⟨k,hsmall⟩ hk
  have := later (k-k/16) (k-(k-k/16)) (by omega) (by omega)
  omega

private theorem attain (f : ℕ → ℕ) (D : ℕ) :
    ∃ j ≤ D, ∀ i ≤ D, f i ≤ f j := by
  induction D with
  | zero =>
    exact ⟨0, by omega, fun i hi => by rw [show i = 0 by omega]⟩
  | succ D ih =>
    obtain ⟨j,hj,hmax⟩ := ih
    by_cases h : f j ≤ f (D+1)
    · refine ⟨D+1, by omega, fun i hi => ?_⟩
      by_cases he : i = D+1
      · rw [he]
      · exact Nat.le_trans (hmax i (by omega)) h
    · refine ⟨j, by omega, fun i hi => ?_⟩
      by_cases he : i = D+1
      · rw [he]; omega
      · exact hmax i (by omega)

/-- Trace a seed value to one of the original gaps. -/
private theorem seed (E : ℕ → ℕ → ℕ)
    (he : ∀ k t, t+1 ≤ k → E k (t+1) =
      (E k t - E (k-1) t) + (E (k-1) t - E k t))
    (k S : ℕ) (hs : 1 ≤ S) (hk : S ≤ k) :
    ∃ i, k+1-S ≤ i ∧ i ≤ k ∧ E k S ≤ E i 1 := by
  induction S generalizing k with
  | zero => omega
  | succ S ih =>
    by_cases hz : S = 0
    · subst S
      exact ⟨k, by omega, by omega, Nat.le_refl _⟩
    rw [he k S hk]
    by_cases hc : E k S ≤ E (k-1) S
    · obtain ⟨i,h₁,h₂,h₃⟩ := ih (k-1) (by omega) (by omega)
      exact ⟨i, by omega, by omega, by omega⟩
    · obtain ⟨i,h₁,h₂,h₃⟩ := ih k (by omega) (by omega)
      exact ⟨i, by omega, by omega, by omega⟩

/-- Each column has a bounded entry before its own deadline. -/
private theorem capped (ha : H1) (hb : H2) (k : ℕ) (hk : 0 < k) :
    ∃ lo u, lo < k ∧ lo-lo/16 ≤ u ∧ u ≤ k-k/16 ∧ 0 < u ∧
      ∀ j, lo < j → j ≤ k → gilbreathRow u (j-u) / 2 ≤ 1 := by
  by_cases h : k ≤ 200
  · refine ⟨k-1, k-k/16, by omega, by omega, Nat.le_refl _, by omega, ?_⟩
    intro j hj hj'
    rw [show j = k by omega]
    exact early k hk h
  obtain ⟨m,lo,hlo,hdiv,hmin,hmax,ht,hl,hr⟩ := blocks k (by omega)
  let D := 2 ^ m
  let S := 24 * D
  let T := lo - lo / 16 - S
  let L := T - 2 * D
  let E (j t : ℕ) := gilbreathRow t (j-t) / 2
  have hp : 0 < D := Nat.two_pow_pos _
  have htime : S + 2 * D ≤ lo - lo / 16 := ht
  have hh : S+T = lo - lo / 16 := by dsimp only [T]; omega
  have htim : L + 2 ^ (m+1) ≤ T := by
    rw [Nat.pow_succ]
    change L + D * 2 ≤ T
    dsimp only [L]; omega
  have he : ∀ j t, t+1 ≤ j → E j (t+1) =
      (E j t - E (j-1) t) + (E (j-1) t - E j t) := step
  have hleft (u : ℕ) (hu : S ≤ u) (hv : u ≤ S+T) : E lo u ≤ 1 := by
    have := ha m lo hlo hdiv hmin hmax u hu (by omega)
    unfold E
    omega
  obtain ⟨j,hj,hatt⟩ := attain (fun i => E (lo+i) S) D
  obtain ⟨i,hlow,hup,hseed⟩ := seed E he (lo+j) S (by dsimp only [S]; omega) (by omega)
  have hm (r : ℕ) (hrr : r ≤ D) : E (lo+r) S ≤ E i 1 := Nat.le_trans (hatt r hrr) hseed
  have hi : lo+1-S ≤ i := by omega
  have hi' : i ≤ lo+D := by omega
  have hw := hb m lo hlo hdiv hmin hmax i hi hi'
  have hcover : k ≤ lo+D := hr
  refine ⟨lo, S+T, hl, by omega, by omega, by omega, ?_⟩
  intro z hz hz'
  have c := strip E he lo D S T 1 (E i 1) m L (by omega) (Nat.le_refl _) htim hleft hm hw
    (z-lo) (by omega)
  rw [Nat.add_sub_of_le (Nat.le_of_lt hz)] at c
  exact c

/-- Fill each block after its deadline. The previous endpoint is already
controlled by strong induction, because its deadline has passed. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a054978.main := by
  intro ha hb
  have allRows (k : ℕ) (hk : 0 < k) :
      ∀ t, t ≤ k → k-k/16 ≤ t → gilbreathRow t (k-t) / 2 ≤ 1 := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      obtain ⟨lo,u,hl,hlo,hu,hp,hbase⟩ := capped ha hb k hk
      have stable (s : ℕ) (hs : u ≤ s) :
          ∀ j, lo < j → j ≤ k → s ≤ j → gilbreathRow s (j-s) / 2 ≤ 1 := by
        induction s with
        | zero => omega
        | succ s iih =>
          intro j hj hj' hsj
          by_cases hx : u = s+1
          · rw [← hx]
            exact hbase j hj hj'
          have h₁ := iih (by omega) j hj hj' (by omega)
          have h₂ : gilbreathRow s (j-1-s) / 2 ≤ 1 := by
            by_cases he : j-1 = lo
            · rw [he]
              exact ih lo hl (by omega) s (by omega) (by omega)
            · exact iih (by omega) (j-1) (by omega) (by omega) (by omega)
          rw [step j s hsj]
          omega
      intro t ht ht'
      exact stable t (by omega) k hl (Nat.le_refl _) ht
  intro n hn
  have h := allRows n hn n (Nat.le_refl _) (by omega)
  rw [Nat.sub_self] at h
  have hp := uniform_parity n 0
  rw [if_neg (by omega)] at hp
  unfold a
  omega

end OMA.R_oeis_a054978_R2
