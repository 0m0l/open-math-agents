import OMAStatements.S_arxiv_1811_01541
import Mathlib

open OMA.S_arxiv_1811_01541

theorem OMA.aux_1811_01541_mulh.{v} {R : Type v} [CommRing R] (u : R) (hu : u * u = 1)
    (k : ℕ) : nEps u k * (1 + u) = (k : R) * (1 + u) := by
  have hh : ∀ i : ℕ, u ^ i * (1 + u) = 1 + u := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      calc u ^ (i + 1) * (1 + u) = u ^ i * (u + u * u) := by ring
        _ = u ^ i * (1 + u) := by rw [hu]; ring
        _ = 1 + u := ih
  unfold nEps
  rw [Finset.sum_mul]
  simp only [hh, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem OMA.aux_1811_01541_odd.{v} {R : Type v} [CommRing R] (u : R) (hu : u * u = 1)
    (n : ℕ) : nEps u (2 * n + 1) = 1 + (n : R) * (1 + u) := by
  induction n with
  | zero => simp [nEps]
  | succ n ih =>
    have e : 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 := by ring
    have h1 : u ^ (2 * n + 1) = u := by
      rw [pow_succ, pow_mul, sq, hu, one_pow, one_mul]
    have h2 : u ^ (2 * n + 1 + 1) = 1 := by
      rw [pow_succ, h1, hu]
    unfold nEps at ih ⊢
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih, h1, h2]
    push_cast
    ring

theorem OMA.aux_1811_01541_one.{v} {R : Type v} [CommRing R] (u : R) (hu : u * u = 1)
    (r s : ℕ) (hc : Nat.Coprime r s) (hr : Odd r) :
    Ideal.span ({nEps u r, nEps u s} : Set R) = ⊤ := by
  obtain ⟨n, rfl⟩ := hr
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair]
  have hg : ((Nat.gcd (2 * n + 1) s : ℕ) : ℤ) = (2 * n + 1 : ℕ) * Nat.gcdA (2 * n + 1) s
      + s * Nat.gcdB (2 * n + 1) s := Nat.gcd_eq_gcd_ab _ _
  rw [hc.gcd_eq_one] at hg
  set a : ℤ := n * Nat.gcdA (2 * n + 1) s
  set b : ℤ := n * Nat.gcdB (2 * n + 1) s
  have hab : ((2 * n + 1 : ℕ) : ℤ) * a + (s : ℤ) * b = n := by
    simp only [a, b]
    push_cast at hg ⊢
    linear_combination (-(n : ℤ)) * hg
  have habR : ((2 * n + 1 : ℕ) : R) * a + (s : R) * b = n := by
    have := congrArg (fun z : ℤ => (z : R)) hab
    simpa using this
  refine ⟨1 - (a : R) * (1 + u), -((b : R) * (1 + u)), ?_⟩
  have hr' := OMA.aux_1811_01541_mulh u hu (2 * n + 1)
  have hs' := OMA.aux_1811_01541_mulh u hu s
  have ho := OMA.aux_1811_01541_odd u hu n
  calc (1 - (a : R) * (1 + u)) * nEps u (2 * n + 1) + -((b : R) * (1 + u)) * nEps u s
      = nEps u (2 * n + 1) - (a : R) * (nEps u (2 * n + 1) * (1 + u))
          - (b : R) * (nEps u s * (1 + u)) := by ring
    _ = nEps u (2 * n + 1) - ((2 * n + 1 : ℕ) * a + s * b : R) * (1 + u) := by
          rw [hr', hs']; ring
    _ = 1 := by rw [habR, ho]; ring

theorem OMA.aux_1811_01541_main.{v} : ∀ (R : Type v) [CommRing R] (u : R), u * u = 1 →
    ∀ r s : ℕ, Nat.Coprime r s →
      Ideal.span ({nEps u r, nEps u s} : Set R) = ⊤ := by
  intro R _ u hu r s hc
  rcases Nat.even_or_odd r with hr | hr
  · rcases Nat.even_or_odd s with hs | hs
    · exfalso
      have h2 : 2 ∣ Nat.gcd r s := Nat.dvd_gcd (even_iff_two_dvd.mp hr) (even_iff_two_dvd.mp hs)
      rw [hc.gcd_eq_one] at h2
      omega
    · rw [Set.pair_comm]
      exact OMA.aux_1811_01541_one u hu s r hc.symm hs
  · exact OMA.aux_1811_01541_one u hu r s hc hr

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_01541.main :=
  fun R => OMA.aux_1811_01541_main R
