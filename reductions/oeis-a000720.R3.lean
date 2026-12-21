import OMAStatements.S_oeis_a000720

/-!
# Least-width prime patterns for the second Hardy–Littlewood conjecture

Credit: @teamwong111

The dividing width 3159 is where Engelsma exhibited an admissible set of
447 offsets, while the initial interval has only 446 primes. The first step is
a finite packing question on shorter intervals. The second concerns simultaneous
primality of translates of patterns whose proper subintervals satisfy the
initial prime-count bound.
-/

namespace OMA.R_oeis_a000720_R3

open scoped Nat.Prime

private theorem count_step (n : ℕ) :
    π (n + 1) = π n + if Nat.Prime (n + 1) then 1 else 0 :=
  Nat.count_succ Nat.Prime (n + 1)

private theorem width_two (n : ℕ) (hn : 2 ≤ n) : π (n + 2) ≤ π n + π 2 := by
  have htwo : π 2 = 1 := by decide
  have hs := count_step n
  have ht := count_step (n + 1)
  rw [show n + 1 + 1 = n + 2 by omega] at ht
  by_cases hp : Nat.Prime (n + 1) <;> by_cases hq : Nat.Prime (n + 2)
  · obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  all_goals simp [hp, hq] at hs ht; omega

/-- If the second Hardy–Littlewood inequality fails, it fails at a least width `w`.
The interval `(n,n+w]` there has prime endpoints `n+1` and `n+w` and exceeds the
benchmark by exactly one prime. Any split of `w` into two widths at least two
gives a strictly larger sum of prime counts. For the earliest such interval of
width `w`, every backwards comparison in the final clause is strict. -/
theorem least_width_witness
    (h : ¬ (∀ x y : ℕ, 2 ≤ x → 2 ≤ y → π (x + y) ≤ π x + π y)) :
    ∃ w n : ℕ, 2 < w ∧ w ≤ n ∧ w % 2 = 1 ∧ ¬ Nat.Prime w ∧ n % 2 = 0 ∧
      Nat.Prime (n + 1) ∧ Nat.Prime (n + w) ∧ π (n + w) = π n + π w + 1 ∧
      (∀ v m : ℕ, 2 ≤ v → v < w → 2 ≤ m → π (m + v) ≤ π m + π v) ∧
      (∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a + b = w → π w + 1 ≤ π a + π b) ∧
      (∀ t : ℕ, 1 ≤ t → t + 2 ≤ w →
        π w + 1 - π (w - t) ≤ π (n + t) - π n ∧
        π w + 1 - π (w - t) ≤ π (n + w) - π (n + (w - t))) ∧
      (∀ t : ℕ, 1 ≤ t → t + 2 ≤ n →
        π n - π (n - t) + 1 ≤ π (n + w) - π ((n - t) + w)) := by
  classical
  let F (w : ℕ) := 2 ≤ w ∧ ∃ n : ℕ, 2 ≤ n ∧ π n + π w < π (n + w)
  have hex : ∃ w, F w := by
    push Not at h
    obtain ⟨x, y, hx, hy, hxy⟩ := h
    exact ⟨y, hy, x, hx, hxy⟩
  let w := Nat.find hex
  obtain ⟨hw, hexn⟩ := Nat.find_spec hex
  change 2 ≤ w at hw
  change ∃ m : ℕ, 2 ≤ m ∧ π m + π w < π (m + w) at hexn
  let n := Nat.find hexn
  obtain ⟨hn, hbad⟩ := Nat.find_spec hexn
  change 2 ≤ n at hn
  change π n + π w < π (n + w) at hbad
  have hsmall (v m : ℕ) (hv : 2 ≤ v) (hvw : v < w) (hm : 2 ≤ m) :
      π (m + v) ≤ π m + π v := by
    by_contra! hf
    exact Nat.find_min hex hvw ⟨hv, m, hm, hf⟩
  have hwn : w ≤ n := by
    by_contra! hlt
    have hc := hsmall n w hn hlt hw
    rw [add_comm w n] at hc
    omega
  have hw3 : 2 < w := by
    by_contra! hlow
    have heq : w = 2 := by omega
    rw [heq] at hbad
    have := width_two n hn
    omega
  have hleft := hsmall (w - 1) n (by omega) (by omega) hn
  have hright := hsmall (w - 1) (n + 1) (by omega) (by omega) (by omega)
  rw [show n + 1 + (w - 1) = n + w by omega] at hright
  have hwstep := count_step (w - 1)
  rw [show w - 1 + 1 = w by omega] at hwstep
  have hnstep := count_step n
  have hlast := count_step (n + (w - 1))
  rw [show n + (w - 1) + 1 = n + w by omega] at hlast
  have facts : ¬ Nat.Prime w ∧ Nat.Prime (n + 1) ∧ Nat.Prime (n + w) ∧
      π (n + w) = π n + π w + 1 := by
    by_cases hp : Nat.Prime w <;> by_cases hq : Nat.Prime (n + 1) <;>
      by_cases hr : Nat.Prime (n + w) <;> simp_all <;> omega
  obtain ⟨hcomp, hfirst, hend, hcount⟩ := facts
  obtain ⟨a, ha⟩ := hfirst.odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := hend.odd_of_ne_two (by omega)
  refine ⟨w, n, hw3, hwn, by omega, hcomp, by omega, hfirst, hend, hcount, hsmall, ?_, ?_, ?_⟩
  · intro i j hi hj hij
    have hstart := hsmall i n hi (by omega) hn
    have hfinish := hsmall j (n + i) hj (by omega) (by omega)
    rw [show n + i + j = n + w by omega] at hfinish
    omega
  · intro t ht htw
    have hprefix := hsmall (w - t) (n + t) (by omega) (by omega) (by omega)
    rw [show n + t + (w - t) = n + w by omega] at hprefix
    have hsuffix := hsmall (w - t) n (by omega) (by omega) hn
    omega
  · intro t ht htn
    have hearlier : π ((n - t) + w) ≤ π (n - t) + π w := by
      by_contra! hf
      exact Nat.find_min hexn (show n - t < n by omega) ⟨by omega, hf⟩
    have hmono := Nat.monotone_primeCounting (show n - t ≤ n by omega)
    omega

private theorem count_offsets (n w : ℕ) :
    π (n + w) = π n + ((Finset.range w).filter (fun j => Nat.Prime (n + 1 + j))).card := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [show n + w + 1 = (n + 1) + w by omega, Nat.count_add, Nat.count_eq_card_filter_range (fun j => Nat.Prime (n + 1 + j))]

/-- The bounded packing problem. Every tested prime must have a shift making
every member of the pattern nonzero modulo that prime. -/
def H1 : Prop :=
  ∀ w : ℕ, 2 < w → w ≤ 3158 → w % 2 = 1 → ¬ Nat.Prime w →
    ∀ T : Finset ℕ, T ⊆ Finset.range w → 0 ∈ T → w - 1 ∈ T →
    (∀ q : ℕ, q.Prime → q ≤ w → ∃ r < q, ∀ j ∈ T, (r + j) % q ≠ 0) →
    (∀ a v : ℕ, 2 ≤ v → v < w → a + v ≤ w →
      ((Finset.range v).filter (fun j => a + j ∈ T)).card ≤ π v) →
    T.card ≤ π w

/-- The prime-translation question on the remaining critical patterns. The
arithmetic condition on splits of the width is independent of the translate. -/
def H2 : Prop :=
  ∀ w : ℕ, 3159 ≤ w → w % 2 = 1 → ¬ Nat.Prime w →
    (∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a + b = w → π w + 1 ≤ π a + π b) →
    ∀ T : Finset ℕ, T ⊆ Finset.range w → 0 ∈ T → w - 1 ∈ T → T.card = π w + 1 →
    (∀ a v : ℕ, 2 ≤ v → v < w → a + v ≤ w →
      ((Finset.range v).filter (fun j => a + j ∈ T)).card ≤ π v) →
    ∀ n : ℕ, w ≤ n → n % 2 = 0 → ∃ j ∈ T, ¬ Nat.Prime (n + 1 + j)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000720.main := by
  intro hpack htranslate
  by_contra hf
  obtain ⟨w, n, hw, hwn, hodd, hcomp, heven, hfirst, hlast, hexcess, hshort,
    hsplit, _, _⟩ := least_width_witness hf
  let T := (Finset.range w).filter (fun j => Nat.Prime (n + 1 + j))
  have hmem {j : ℕ} : j ∈ T ↔ j < w ∧ Nat.Prime (n + 1 + j) := by
    simp [T]
  have hsub : T ⊆ Finset.range w := Finset.filter_subset _ _
  have hzero : 0 ∈ T := hmem.mpr ⟨by omega, by simpa using hfirst⟩
  have hend : w - 1 ∈ T :=
    hmem.mpr ⟨by omega, by rwa [show n + 1 + (w - 1) = n + w by omega]⟩
  have hcard : T.card = π w + 1 := by
    have h := count_offsets n w
    change π (n + w) = π n + T.card at h
    omega
  have hlocal (a v : ℕ) (hv : 2 ≤ v) (hvw : v < w) (hav : a + v ≤ w) :
      ((Finset.range v).filter (fun j => a + j ∈ T)).card ≤ π v := by
    have heq : (Finset.range v).filter (fun j => a + j ∈ T) =
        (Finset.range v).filter (fun j => Nat.Prime (n + a + 1 + j)) := by
      apply Finset.filter_congr
      intro j hj
      have hjv := Finset.mem_range.mp hj
      rw [hmem, show n + 1 + (a + j) = n + a + 1 + j by omega]
      simp [show a + j < w by omega]
    rw [heq]
    have hb := hshort v (n + a) hv hvw (by omega)
    have hc := count_offsets (n + a) v
    omega
  by_cases hbound : w ≤ 3158
  · have hadm (q : ℕ) (hq : q.Prime) (hqw : q ≤ w) :
        ∃ r < q, ∀ j ∈ T, (r + j) % q ≠ 0 := by
      refine ⟨(n + 1) % q, Nat.mod_lt _ hq.pos, ?_⟩
      intro j hj hd
      rw [Nat.mod_add_mod] at hd
      have hp := (hmem.mp hj).2
      rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hd) with h | h
      · have := hq.two_le
        omega
      · omega
    have hb := hpack w hw hbound hodd hcomp T hsub hzero hend hadm hlocal
    omega
  · obtain ⟨j, hj, hjc⟩ :=
      htranslate w (by omega) hodd hcomp hsplit T hsub hzero hend hcard hlocal n hwn heven
    exact hjc (hmem.mp hj).2

end OMA.R_oeis_a000720_R3
