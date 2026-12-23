import OMAReductions.R_oeis_a401848_R1

/-!
After the square jump from a three-prime state, the orbit advances by one
until the first integer with other than two distinct prime factors. A sieve
modulo 72 puts this first exit within fourteen of the square, uniformly in
the starting point. Thus a nonterminating orbit from this class either has
an infinite chain of these short square gaps or leaves through a state with
at least four prime factors in such a gap.
-/
namespace OMA.R_oeis_a401848_R1_H1_R1

open OMA.S_oeis_a401848
open OMA.R_oeis_a401848_R1 (f_of_card_two reach_of_card_le_one)

private theorem third_factor {n t u : ℕ} (hn : n = t*u) (ht : t = 6 ∨ t = 12)
    (hu : 1 < u) (ho : u % 2 = 1) (hc : u % 3 ≠ 0) : 3 ≤ n.primeFactors.card := by
  have hp := Nat.minFac_prime (n := u) (by omega)
  have hd := Nat.minFac_dvd u
  have h2 : u.minFac ≠ 2 := by
    rintro h
    rw [h] at hd
    omega
  have h3 : u.minFac ≠ 3 := by
    rintro h
    rw [h] at hd
    omega
  have h0 : n ≠ 0 := by rcases ht with rfl | rfl <;> omega
  have hd2 : 2 ∣ n := by rcases ht with rfl | rfl <;> omega
  have hd3 : 3 ∣ n := by rcases ht with rfl | rfl <;> omega
  have hdp : u.minFac ∣ n := hn ▸ dvd_trans hd (dvd_mul_left u t)
  have hs : ({2,3,u.minFac} : Finset ℕ) ⊆ n.primeFactors := by
    intro p h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by decide, hd2, h0⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide, hd3, h0⟩
    · exact Nat.mem_primeFactors.mpr ⟨hp, hdp, h0⟩
  simpa [Ne.symm h2, Ne.symm h3] using Finset.card_le_card hs

private theorem good_card {n : ℕ} (hn : 12 < n) (h : (fun r : ℕ => r = 6 ∨ r = 12 ∨ r = 30 ∨ r = 42 ∨ r = 60 ∨ r = 66) (n%72)) :
    3 ≤ n.primeFactors.card := by
  rcases h with h|h|h|h|h|h
  · apply third_factor (t := 6) (u := 12*(n/72)+1) <;> omega
  · apply third_factor (t := 12) (u := 6*(n/72)+1) <;> omega
  · apply third_factor (t := 6) (u := 12*(n/72)+5) <;> omega
  · apply third_factor (t := 6) (u := 12*(n/72)+7) <;> omega
  · apply third_factor (t := 12) (u := 6*(n/72)+5) <;> omega
  · apply third_factor (t := 6) (u := 12*(n/72)+11) <;> omega

private theorem sieve (x : ℕ) (hx : x.primeFactors.card = 3) :
    ∃ j : ℕ, j < 14 ∧ (x^2+(j+1)).primeFactors.card ≠ 2 := by
  have hsmall : 4 ≤ x := by
    by_contra! h
    interval_cases x <;> simp [Nat.prime_two.primeFactors, Nat.prime_three.primeFactors] at hx
  have htable : ∀ r : Fin 72, ∃ j : Fin 14, (fun r : ℕ => r = 6 ∨ r = 12 ∨ r = 30 ∨ r = 42 ∨ r = 60 ∨ r = 66) ((r.val^2+(j.val+1))%72) := by decide
  obtain ⟨j,hj⟩ := htable ⟨x%72, Nat.mod_lt _ (by decide)⟩
  have he : (x^2+(j.val+1))%72 = ((x%72)^2+(j.val+1))%72 := by
    simp only [Nat.add_mod, Nat.pow_mod x 2 72, Nat.mod_mod]
  have hb := good_card (n := x^2+(j.val+1)) (by nlinarith) (he ▸ hj)
  exact ⟨j.val, j.isLt, by omega⟩

theorem first_exit (x : ℕ) (hx : x.primeFactors.card = 3) :
    ∃ d : ℕ, (1 ≤ d ∧ d ≤ 14 ∧ ∀ j : ℕ, 1 ≤ j → j < d → (x^2+j).primeFactors.card = 2) ∧
      (x^2+d).primeFactors.card ≠ 2 := by
  let j := Nat.find (sieve x hx)
  have hs := Nat.find_spec (sieve x hx)
  refine ⟨j+1, ?_⟩
  change j < 14 ∧ (x^2+(j+1)).primeFactors.card ≠ 2 at hs
  refine ⟨⟨by omega,by omega,?_⟩,hs.2⟩
  intro i hi hij
  by_contra hn
  have he : i-1+1=i := by omega
  have hh : i-1 < 14 ∧ (x^2+(i-1+1)).primeFactors.card ≠ 2 := ⟨by omega, he ▸ hn⟩
  have hm := Nat.find_min' (sieve x hx) hh
  change j ≤ i-1 at hm
  omega

private theorem run (x t : ℕ) (hx : x.primeFactors.card = 3)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ t → (x^2+j).primeFactors.card = 2) :
    f^[t+1] x = x^2+(t+1) := by
  induction t with
  | zero => simp [f,hx]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (fun j hj ht => h j hj (by omega)),
      f_of_card_two _ (h (t+1) (by omega) (by omega))]
    omega

/-- There is no infinite chain of three-prime integers at consecutive first exits. -/
def H1 : Prop := ¬ ∃ a : ℕ → ℕ, ∀ i : ℕ, (a i).primeFactors.card = 3 ∧
  ∃ d : ℕ, 1 ≤ d ∧ d ≤ 14 ∧ (∀ j : ℕ, 1 ≤ j → j < d → ((a i)^2+j).primeFactors.card = 2) ∧ a (i+1) = (a i)^2 + d

/-- Only high-cardinality exits within fourteen of a three-prime square need be treated. -/
def H2 : Prop := ∀ x d : ℕ, x.primeFactors.card = 3 → 1 ≤ d → d ≤ 14 → (∀ j : ℕ, 1 ≤ j → j < d → (x^2+j).primeFactors.card = 2) →
  4 ≤ (x^2+d).primeFactors.card → ∃ k : ℕ, f^[k] (x^2+d) = 2

theorem main : H1 → H2 → OMA.R_oeis_a401848_R1.H1 := by
  classical
  intro h1 h2 x hx
  by_contra hn
  let offset := fun y : ℕ => if hy : y.primeFactors.card = 3 then (first_exit y hy).choose else 1
  have spec (y : ℕ) (hy : y.primeFactors.card = 3) :
      (1 ≤ offset y ∧ offset y ≤ 14 ∧ ∀ j : ℕ, 1 ≤ j → j < offset y → (y^2+j).primeFactors.card = 2) ∧
        (y^2+offset y).primeFactors.card ≠ 2 := by simpa [offset,hy] using (first_exit y hy).choose_spec
  let jump := fun y : ℕ => y^2+offset y
  let bad := fun y : ℕ => y.primeFactors.card = 3 ∧ ¬ ∃ k : ℕ, f^[k] y = 2
  have step : ∀ y : ℕ, bad y → bad (jump y) := by
    intro y ⟨hy,hybad⟩
    obtain ⟨gap,hne⟩ := spec y hy
    have hpos := gap.1
    have he : offset y - 1 + 1 = offset y := by omega
    have hr := run y (offset y-1) hy (fun j hj ht => gap.2.2 j hj (by omega))
    rw [he] at hr
    have hb : ¬ ∃ k : ℕ, f^[k] (jump y) = 2 := by
      rintro ⟨k,hk⟩
      exact hybad ⟨k+offset y, by rw [Function.iterate_add_apply,hr]; exact hk⟩
    refine ⟨?_,hb⟩
    change (y^2+offset y).primeFactors.card = 3
    by_contra hc
    rcases lt_or_ge (y^2+offset y).primeFactors.card 2 with hl | hl
    · exact hb (reach_of_card_le_one (y^2+offset y) (by omega))
    · exact hb (h2 y (offset y) hy gap.1 gap.2.1 gap.2.2 (by omega))
  have allbad : ∀ i : ℕ, bad (jump^[i] x) := by
    intro i
    induction i with
    | zero => exact ⟨hx,hn⟩
    | succ i ih => rw [Function.iterate_succ_apply']; exact step _ ih
  apply h1
  refine ⟨fun i => jump^[i] x, fun i => ⟨(allbad i).1, offset (jump^[i] x),
    (spec _ (allbad i).1).1.1, (spec _ (allbad i).1).1.2.1, (spec _ (allbad i).1).1.2.2, ?_⟩⟩
  exact Function.iterate_succ_apply' jump i x

end OMA.R_oeis_a401848_R1_H1_R1
