import OMAReductions.R_oeis_a269363_R2
import Mathlib

/-!
# A static sufficient condition for recurrence in A269363

In the absence of recurrence, each fixed positive number with odd
part 3 modulo 4 has only bounded visited neighbors. A visited number
forces a visit to its least compatible neighbor. At each increase
the predecessor also forces visits to all compatible numbers up to
its odd part. Combining these rules gives a test on three edges.

For the exceptional family 2^m + 3 the intermediate number is
2^(m-1) + 7, whose least neighbor is compatible with 7.
-/

namespace OMA.R_oeis_a269363_R2_H2_R1
open OMA.S_oeis_a269363
open OMA.R_oeis_a269363_R2

def H1 : Prop :=
  ∀ m : ℕ, 8 ≤ m →
    ∃ w z : ℕ, 0 < w ∧ w ≤ 2^m + 3 ∧ w % 4 = 3 ∧
      IsFibbinary ((2^m + 3)*w) ∧ 0 < z ∧ IsFibbinary (w*z) ∧
      (∀ y : ℕ, 0 < y → IsFibbinary (w*y) → z ≤ y) ∧ IsFibbinary (7*z)

def H2 : Prop :=
  ∃ C : ℕ, ∀ u : ℕ, C < u → u % 4 = 3 → (∀ m : ℕ, 8 ≤ m → u ≠ 2^m + 3) →
    ∃ w z c : ℕ, 0 < w ∧ w ≤ u ∧ IsFibbinary (u*w) ∧
      0 < z ∧ IsFibbinary (w*z) ∧
      (∀ y : ℕ, 0 < y → IsFibbinary (w*y) → z ≤ y) ∧
      0 < c ∧ c ≤ C ∧ IsFibbinary (c*z)

lemma bounded_values (P : ℕ → Prop)
    (h : ∃ N : ℕ, ∀ n ≥ N, ¬ P (a (n+1))) :
    ∃ B : ℕ, ∀ n : ℕ, P (a (n+1)) → a (n+1) ≤ B := by
  obtain ⟨N,hN⟩ := h
  refine ⟨(terms N).sum, fun n hn => ?_⟩
  have lt : n < N := by
    by_contra! e
    exact hN n e hn
  exact List.le_sum_of_mem ((mem_prefix _ _).mpr ⟨n,lt.le,rfl⟩)

lemma bounded_neighbors (no : ¬ OMA.R_oeis_a269363_R2.H2) (C : ℕ) :
    ∃ B : ℕ, ∀ n c : ℕ, 0 < c → c ≤ C →
      IsFibbinary (a (n+1)*c) → a (n+1) ≤ B := by
  induction C with
  | zero => exact ⟨0, fun _ _ _ _ => by omega⟩
  | succ C ih =>
    obtain ⟨B,hB⟩ := ih
    have cutoff : ∃ N : ℕ, ∀ n ≥ N, ¬ IsFibbinary (a (n+1)*(C+1)) := by
      by_contra! often
      have hc : oddPart (C+1) % 4 = 3 := by
        obtain ⟨n,_,h⟩ := often 0
        exact oddPart_step (head_invariant n).1.ne' (by omega) (head_invariant n).2.1 h
      apply no
      refine ⟨_,hc,often_of_all_powers hc ?_⟩
      intro e
      apply greedy_fair _ (Nat.mul_pos (by positivity) (show 0 < oddPart (C+1) by omega))
      intro N
      obtain ⟨n,hn,h⟩ := often N
      have f := fib_odd_core h
      rw [oddPart_mul] at f
      exact ⟨n,hn,fib_product_of_cores (by rwa [oddPart_dyadic hc])⟩
    obtain ⟨D,hD⟩ := bounded_values (fun x => IsFibbinary (x*(C+1))) cutoff
    refine ⟨max B D, fun n c hc hl hf => ?_⟩
    rcases Nat.eq_or_lt_of_le hl with rfl|lt
    · exact le_max_of_le_right (hD n hf)
    · exact le_max_of_le_left (hB n c hc (by omega) hf)

lemma force_visit (n w : ℕ) (hw : 0 < w) (hf : IsFibbinary (a (n+1)*w))
    (hl : w ≤ a (n+2)) : ∃ k : ℕ, a (k+1) = w := by
  by_cases hm : w ∈ terms n
  · obtain ⟨k,_,hk⟩ := (mem_prefix _ _).mp hm
    exact ⟨k,hk⟩
  have hu : a (n+2) ≤ w :=
    Nat.sInf_le (s := {t : ℕ | 0 < t ∧ t ∉ terms n ∧ IsFibbinary (a (n+1)*t)}) ⟨hw,hm,hf⟩
  exact ⟨n+1,le_antisymm hu hl⟩

theorem main : H1 → H2 → OMA.R_oeis_a269363_R2.H2 := by
  intro special general
  by_contra no
  obtain ⟨C,hC⟩ := general
  obtain ⟨D,hD⟩ := bounded_neighbors no (max C 7)
  obtain ⟨E,hE⟩ := bounded_neighbors no D
  obtain ⟨F,hF⟩ := bounded_neighbors no E
  obtain ⟨G,hG⟩ := bounded_neighbors no F
  have bound (n : ℕ) (rise : a (n+1) < a (n+2)) : a (n+2) ≤ max D G := by
    let u := oddPart (a (n+1))
    have hu : u % 4 = 3 := (head_invariant n).2.1
    have hu0 : 0 < u := by omega
    have hul : u ≤ a (n+1) :=
      (Nat.le_mul_of_pos_left u (show 0 < 2 ^ (a (n+1)).factorization 2 by positivity)).trans_eq
        (oddPart_spec _)
    have edge := (next_spec n).2.2
    by_cases small : u ≤ C
    · have h := fib_odd_core edge
      rw [oddPart_mul,mul_comm] at h
      have hy : oddPart u = u := oddPart_of_odd (by omega)
      exact le_max_of_le_left (hD (n+1) u hu0 (le_max_of_le_left small)
        (fib_product_of_cores (by rw [hy]; exact h)))
    have cert : ∃ w z c : ℕ, 0 < w ∧ w ≤ u ∧ IsFibbinary (u*w) ∧
        0 < z ∧ IsFibbinary (w*z) ∧
        (∀ y : ℕ, 0 < y → IsFibbinary (w*y) → z ≤ y) ∧
        0 < c ∧ c ≤ max C 7 ∧ IsFibbinary (c*z) := by
      by_cases exc : ∃ m : ℕ, 8 ≤ m ∧ u = 2^m + 3
      · obtain ⟨m,hm,he⟩ := exc
        obtain ⟨w,z,hw,l,_,fw,hz,fz,minz,f⟩ := special m hm
        rw [he]
        exact ⟨w,z,7,hw,l,fw,hz,fz,minz,by decide,le_max_right _ _,f⟩
      · obtain ⟨w,z,c,hw,l,fw,hz,fz,minz,hc,b,f⟩ := hC u (by omega) hu
          (fun m hm e => exc ⟨m,hm,e⟩)
        exact ⟨w,z,c,hw,l,fw,hz,fz,minz,hc,le_max_of_le_left b,f⟩
    obtain ⟨w,z,c,hw,l,fw,hz,fz,minz,hc,b,f⟩ := cert
    have fw' : IsFibbinary (a (n+1)*w) := by
      have hh := fib_mul_pow fw ((a (n+1)).factorization 2)
      unfold u at hh
      rwa [← mul_assoc,oddPart_spec] at hh
    obtain ⟨i,hi⟩ := force_visit n w hw fw' (by omega)
    have e := (next_spec i).2.2
    rw [hi] at e
    obtain ⟨j,hj⟩ := force_visit i z hz (by rwa [hi]) (minz _ (next_spec i).1 e)
    have bz : z ≤ D := by
      rw [← hj]
      exact hD j c hc b (by rw [hj,mul_comm]; exact f)
    have bw : w ≤ E := by
      rw [← hi]
      exact hE i z hz bz (by rwa [hi])
    have bx := hF n w hw bw fw'
    exact le_max_of_le_right (hG (n+1) _ (head_invariant n).1 bx (by rw [mul_comm]; exact edge))
  have allbound (n : ℕ) : a (n+1) ≤ max 3 (max D G) := by
    induction n with
    | zero => exact le_max_left 3 _
    | succ n ih =>
      rcases lt_or_ge (a (n+1)) (a (n+2)) with h|h
      · exact le_max_of_le_right (bound n h)
      · exact h.trans ih
  have fin := (Set.finite_Iic (max 3 (max D G))).preimage sequence_injective.injOn
  obtain ⟨M,hM⟩ := fin.bddAbove
  exact Nat.not_succ_le_self M (hM (show M+1 ∈ (fun n => a (n+1)) ⁻¹' Set.Iic
    (max 3 (max D G)) from allbound (M+1)))

end OMA.R_oeis_a269363_R2_H2_R1
