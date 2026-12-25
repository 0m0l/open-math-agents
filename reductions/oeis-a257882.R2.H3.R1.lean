import OMAReductions.R_oeis_a257882_R2
import Mathlib

/-!
# Kimberling's Rule 1. A finite set of starts for each positive difference

Credit: @pankajarm. Source: https://oeis.org/A257882, as formalized by
Sudharsan Rajendiran. We use @Brean0's structural lemmas from @hafidh561's
reduction #162411, with the same inclusive lower endpoint on back steps.

Fix a desired positive difference m and put B = m(m+2). For every start
a > (B+1)(B+2)/2, the initial descent uses -1 through -k, with k > B.
We prove that +m occurs in the next m+1 moves.

The first jump of at least m must come quickly. Before that jump each
fall costs more than k, and two falls would exhaust the available height.
There are only m-1 smaller positive moves. When this jump is made, +m
is available because the proposed landing lies below the initial descent
and cannot coincide with a point after it. Greediness gives equality.

A kernel computation settles all remaining starts for m = 1, 2, 3.
H4 remains open. It asks for a finite certificate for each m ≥ 4, with no
assumed quantitative bound on the time for the smaller starts.
-/

namespace OMA.R_oeis_a257882_R2_H3_R1
open OMA.S_oeis_a257882
open OMA.R_oeis_a257882_R2.Kimberling

def H1 : Prop :=
  ∀ (a : ℤ) (k : ℕ), (k : ℤ) * (k + 1) < 2 * a →
    (2 * x a 0 k = 2 * a - (k : ℤ) * (k + 1)) ∧
    (∀ j : ℕ, j ≤ k → y a 0 j = -(j : ℤ))

def H2 : Prop :=
  ∀ (f : ℕ → ℤ) (K M : ℤ), 0 < M → M * (M + 2) < K →
    ∀ i j : ℕ, i ≤ j → (j : ℤ) - i ≤ M + 1 →
      (∀ t : ℕ, i ≤ t → t < j → f (t+1) ≤ f t - K ∨
        (f t < f (t+1) ∧ f (t+1) ≤ f t + M)) → f i ≠ f j + M

def H3 : Prop :=
  ∀ (a : ℤ) (k m : ℕ), 0 ≤ a → 0 < m →
    (m : ℤ) * (m + 2) < k → x a 0 k ≤ k + 1 →
    (∀ i : ℕ, i ≤ k → y a 0 i = -(i : ℤ)) →
    ∃ j : ℕ, k ≤ j ∧ j ≤ k + m ∧ (m : ℤ) ≤ y a 0 (j+1)

def H4 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∃ N : ℕ, ∀ a : ℤ, 0 ≤ a →
    2 * a ≤ ((m:ℤ) * (m+2) + 1) * ((m:ℤ) * (m+2) + 2) →
    ∃ n : ℕ, n ≤ N ∧ y a 0 n = m

theorem after_descent (desc : H1) (strip : H2) (force : H3)
    (a : ℤ) (m k : ℕ) (ha : 0 ≤ a) (hm : 0 < m)
    (hk : (m : ℤ) * (m+2) < k)
    (left : (k:ℤ) * (k+1) < 2*a)
    (right : 2*a ≤ ((k:ℤ)+1) * (k+2)) :
    ∃ n : ℕ, k < n ∧ n ≤ k+m+1 ∧ y a 0 n = m := by
  obtain ⟨hx, hd⟩ := desc a k left
  have hb : x a 0 k ≤ k + 1 := by linarith
  have ex := force a k m ha hm hk hb hd
  let j := Nat.find ex
  obtain ⟨hkj, hj, hbig⟩ := Nat.find_spec ex
  change k ≤ j at hkj
  change j ≤ k + m at hj
  change (m : ℤ) ≤ y a 0 (j+1) at hbig
  have small (l : ℕ) (hl : l < j) : y a 0 (l+1) < m := by
    by_cases he : l < k
    · rw [hd _ he]
      omega
    by_contra! h
    have : j ≤ l := Nat.find_min' ex ⟨by omega, by omega, h⟩
    omega
  have fresh : ¬∃ i ≤ j, y a 0 i = m := by
    rintro ⟨i, hi, he⟩
    cases i with
    | zero => rw [hd 0 (by omega)] at he; omega
    | succ i => have := small i hi; omega
  have steps (l : ℕ) (hkl : k ≤ l) (hl : l < j) :
      x a 0 (l+1) ≤ x a 0 l - (k:ℤ) ∨
      (x a 0 l < x a 0 (l+1) ∧ x a 0 (l+1) ≤ x a 0 l + (m:ℤ)) := by
    rw [x_add]
    have := small l hl
    by_cases neg : y a 0 (l+1) ≤ 0
    · left
      by_contra! he
      have hh := hd (-y a 0 (l+1)).toNat (by omega)
      have := (basics a 0 ha).2.1 (show y a 0 (-y a 0 (l+1)).toNat = y a 0 (l+1) by omega)
      omega
    · right
      omega
  have newpos : ¬∃ i ≤ j, x a 0 i = x a 0 j + (m:ℤ) := by
    rintro ⟨i, hi, he⟩
    by_cases hki : k ≤ i
    · exact strip (x a 0) k m (by omega) hk i j hi (by omega)
        (fun t ht h => steps t (by omega) h) he
    have growth (l : ℕ) (hl : k ≤ l) (hu : l ≤ j) :
        x a 0 l ≤ x a 0 k + ((l:ℤ)-k)*m := by
      induction l, hl using Nat.le_induction with
      | base => simp
      | succ l hl ih =>
        have h := ih (by omega)
        have h' := small l hu
        rw [x_add]
        push_cast
        linarith
    have ht := growth j hkj le_rfl
    have hi' : (i:ℤ) + 1 ≤ k := by omega
    have hx' := (desc a i (by nlinarith)).1
    have hmul := mul_le_mul_of_nonneg_right
      (show (j:ℤ)-k ≤ m by omega) (Int.natCast_nonneg m)
    nlinarith [mul_le_mul_of_nonneg_right hi' (Int.natCast_nonneg i),
      mul_le_mul_of_nonneg_right hi' (Int.natCast_nonneg k)]
  refine ⟨j+1, by omega, by omega, le_antisymm ?_ hbig⟩
  rcases choices a 0 j with ⟨_,hneg,_⟩|⟨_,_,_,_,opt⟩
  · omega
  exact opt m (by omega) fresh newpos

theorem large_start (desc : H1) (strip : H2) (force : H3)
    (a : ℤ) (m : ℕ) (ha : 0 ≤ a) (hm : 0 < m)
    (h : ((m:ℤ) * (m+2) + 1) * ((m:ℤ) * (m+2) + 2) < 2*a) :
    ∃ n : ℕ, y a 0 n = m := by
  have ex : ∃ l : ℕ, 2*a ≤ (l:ℤ) * (l+1) := by
    refine ⟨(2*a).toNat, ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    nlinarith
  have hpos : 0 < Nat.find ex := by
    have he := Nat.find_spec ex
    by_contra! hle
    rw [show Nat.find ex = 0 by omega] at he
    norm_num at he
    exact (not_lt_of_ge he) (lt_trans (by positivity) h)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have right := Nat.find_spec ex
  rw [hk] at right
  push_cast at right
  have left := Nat.find_min ex (show k < Nat.find ex by omega)
  have hb : (m:ℤ) * (m+2) < k := by
    by_contra! hle
    nlinarith [mul_le_mul hle hle (Int.natCast_nonneg k) (by positivity)]
  obtain ⟨n, _, _, hn⟩ := after_descent desc strip force a m k ha hm hb
    (lt_of_not_ge left) (by linarith)
  exact ⟨n, hn⟩

-- Conversely, individual hits give a common horizon on the finite interval.
theorem finite_of_coverage (full : OMA.R_oeis_a257882_R2.H3) : H4 := by
  intro m hm
  let b := ((m:ℤ) * (m+2) + 1) * ((m:ℤ) * (m+2) + 2)
  let starts := Finset.Icc 0 b
  have find (a : ℤ) : ∃ n : ℕ, 0 ≤ a → y a 0 n = m := by
    by_cases ha : 0 ≤ a
    · obtain ⟨n, hn⟩ := full a ha m (by omega)
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose hit spec using find
  refine ⟨starts.sup hit, ?_⟩
  intro a ha hu
  change 2*a ≤ b at hu
  exact ⟨hit a, Finset.le_sup (f := hit) (show a ∈ starts from Finset.mem_Icc.mpr ⟨ha, by omega⟩),
    spec a ha⟩

-- Scan magnitudes in increasing order. Running out of fuel gives no certificate.
private def scan (p : ℕ → Bool) (i : ℕ) : ℕ → Option ℕ
  | 0 => none
  | n+1 => if p i then some i else scan p (i+1) n

private def pick (A D : List ℤ) : Option ℤ :=
  let a := A.headD 0
  let back := fun i : ℕ => decide (-(i:ℤ) ∉ D ∧ a + -(i:ℤ) ∉ A)
  let fwd := fun i : ℕ => decide ((i:ℤ) ∉ D ∧ a + (i:ℤ) ∉ A)
  match scan back 1 (a.toNat-1) with
  | some j => some (-(j:ℤ))
  | none => (scan fwd 1 24).map Int.ofNat

private def checkHit (m : ℤ) (A D : List ℤ) : ℕ → Bool
  | 0 => false
  | n+1 =>
    match pick A D with
    | none => false
    | some h => (h == m) || checkHit m ((A.headD 0+h)::A) (h::D) n

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private theorem checked :
    (List.range 137).all (fun a =>
      checkHit 1 [a] [0] 19 && checkHit 2 [a] [0] 19 && checkHit 3 [a] [0] 19) = true := by
  decide +kernel

private theorem scan_first (p : ℕ → Bool) (m : ℕ) (h : p m)
    (i n : ℕ) (hi : i ≤ m) (low : ∀ j, i ≤ j → j < m → ¬ p j) :
    scan p i n = if m < i+n then some m else none := by
  induction n generalizing i with
  | zero => simp [scan, Nat.not_lt.mpr hi]
  | succ n ih =>
    rcases eq_or_lt_of_le hi with rfl|lt
    · simp [scan,h]
    · rw [scan, if_neg (low i le_rfl lt), ih (i+1) lt (fun j hj => low j (by omega))]
      rw [show i + 1 + n = i + (n + 1) by omega]

private theorem scan_none (p : ℕ → Bool) (i n : ℕ)
    (h : ∀ j, i ≤ j → j < i+n → ¬ p j) : scan p i n = none := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [scan, if_neg (h i le_rfl (by omega))]
    exact ih _ (fun j hj hu => h j (by omega) (by omega))

private theorem pick_sound (A D : List ℤ) (v : ℤ) (h : pick A D = some v) :
    step A D = v := by
  let a := A.headD 0
  let b := fun i : ℕ => decide (-(i:ℤ) ∉ D ∧ a + -(i:ℤ) ∉ A)
  let f := fun i : ℕ => decide ((i:ℤ) ∉ D ∧ a + (i:ℤ) ∉ A)
  change (match scan b 1 (a.toNat-1) with
    | some j => some (-(j:ℤ))
    | none => (scan f 1 24).map Int.ofNat) = some v at h
  rcases step_cases A D with ⟨hlo,hneg,hd,hx,opt⟩|⟨hp,hd,hx,empty,opt⟩
  · change 1 - a ≤ step A D at hlo
    let m := (-step A D).toNat
    have e : -(m:ℤ) = step A D := by unfold m; omega
    have hb : b m := by unfold b; rw [e]; exact decide_eq_true ⟨hd,hx⟩
    have low (j : ℕ) (hl : 1 ≤ j) (hu : j < m) : ¬ b j := by
      intro hit
      obtain ⟨hd', hx'⟩ := of_decide_eq_true hit
      have := opt (-(j:ℤ)) (by omega) (by omega) hd' hx'
      omega
    rw [scan_first b m hb 1 _ (by omega) low, if_pos (by omega)] at h
    exact e.symm.trans (Option.some.inj h)
  · have hn : scan b 1 (a.toNat-1) = none := by
      apply scan_none
      intro j hl hu hit
      obtain ⟨hd', hx'⟩ := of_decide_eq_true hit
      exact empty (-(j:ℤ)) (by change 1-a ≤ _; omega) (by omega) hd' hx'
    let m := (step A D).toNat
    have e : (m:ℤ) = step A D := by unfold m; omega
    have hf : f m := by unfold f; rw [e]; exact decide_eq_true ⟨hd,hx⟩
    have low (j : ℕ) (hl : 1 ≤ j) (hu : j < m) : ¬ f j := by
      intro hit
      obtain ⟨hd', hx'⟩ := of_decide_eq_true hit
      have := opt (j:ℤ) (by omega) hd' hx'
      omega
    rw [hn] at h
    change (scan f 1 24).map Int.ofNat = some v at h
    rw [scan_first f m hf 1 _ (by omega) low] at h
    split at h
    · exact e.symm.trans (Option.some.inj h)
    · contradiction

private theorem hit_sound (a m : ℤ) (k n : ℕ)
    (h : checkHit m (state a 0 k).1 (state a 0 k).2 n = true) :
    ∃ j : ℕ, y a 0 j = m := by
  induction n generalizing k with
  | zero => simp [checkHit] at h
  | succ n ih =>
    rw [checkHit] at h
    split at h
    · contradiction
    · rename_i v he
      have hv := pick_sound _ _ v he
      rw [← hv] at h
      rcases Bool.or_eq_true_iff.mp h with h1|h2
      · exact ⟨k+1, eq_of_beq h1⟩
      · apply ih (k+1)
        rw [state]
        exact h2

private theorem initial_cases (a : ℤ) (m : ℕ) (ha : 0 ≤ a) (hm : 0 < m) (hu : m ≤ 3)
    (h : 2*a ≤ ((m:ℤ) * (m+2) + 1) * ((m:ℤ) * (m+2) + 2)) :
    ∃ n : ℕ, y a 0 n = m := by
  have ha' : a.toNat < 137 := by
    interval_cases m <;> norm_num at h <;> omega
  have hh := List.all_eq_true.mp checked a.toNat (List.mem_range.mpr ha')
  simp only [Bool.and_eq_true, Int.toNat_of_nonneg ha] at hh
  apply hit_sound a m 0 19
  change checkHit (m:ℤ) [a] [0] 19 = true
  interval_cases m <;> first | exact hh.1.1 | exact hh.1.2 | exact hh.2

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a257882_R2.H3 := by
  intro desc strip force finite a ha m hm
  obtain ⟨d,rfl⟩ : ∃ d : ℕ, m = d := ⟨m.toNat, (Int.toNat_of_nonneg hm.le).symm⟩
  have hd : 0 < d := by omega
  by_cases h : 2*a ≤ ((d:ℤ) * (d+2) + 1) * ((d:ℤ) * (d+2) + 2)
  · by_cases hu : d ≤ 3
    · exact initial_cases a d ha hd hu h
    obtain ⟨N, bound⟩ := finite d (by omega)
    obtain ⟨n, _, hn⟩ := bound a ha h
    exact ⟨n, hn⟩
  exact large_start desc strip force a d ha hd (lt_of_not_ge h)

end OMA.R_oeis_a257882_R2_H3_R1
