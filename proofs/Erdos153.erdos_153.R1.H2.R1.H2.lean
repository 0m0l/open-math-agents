import OMAReductions.R_Erdos153_erdos_153_R1_H2_R1

/-!
Wide case of the gap-energy bound for the sorted sumset `A + A`.

Write `m = n (n + 1) / 2` and `D = max A - min A`. The sumset `A + A` is the image of
`A.sym2` under addition, so it has at most `m` elements. Its consecutive gaps telescope to
`max (A + A) - min (A + A) ≥ 2 D`. By Cauchy–Schwarz, `(2 D) ^ 2 ≤ m * Σ gap ^ 2`. The
hypothesis gives `K m ≤ 2 D`, hence `K ^ 2 m ≤ Σ gap ^ 2`, and `M ≤ K ^ 2` finishes.
The Sidon hypothesis is not used.
-/

open Finset
open scoped Pointwise

namespace OMA.E153W

/-- Telescoping for a sequence that is monotone on an initial segment. -/
theorem tele (f : ℕ → ℕ) :
    ∀ k : ℕ, (∀ j < k, f j ≤ f (j + 1)) →
      (∑ j ∈ range k, (f (j + 1) - f j)) = f k - f 0 ∧ f 0 ≤ f k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hmono
    obtain ⟨h1, h2⟩ := ih (fun j hj => hmono j (by omega))
    have h3 := hmono k (by omega)
    rw [sum_range_succ, h1]
    omega

/-- The sumset of a finite set of naturals has at most `n (n + 1) / 2` elements. -/
theorem card_add_self_le (A : Finset ℕ) :
    (A + A).card ≤ A.card * (A.card + 1) / 2 := by
  classical
  let f : Sym2 ℕ → ℕ := Sym2.lift ⟨fun a b => a + b, fun a b => Nat.add_comm a b⟩
  have hsub : A + A ⊆ A.sym2.image f := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    exact Finset.mem_image.mpr ⟨s(a, b), Finset.mk_mem_sym2_iff.mpr ⟨ha, hb⟩, by simp [f]⟩
  calc (A + A).card ≤ (A.sym2.image f).card := card_le_card hsub
    _ ≤ A.sym2.card := card_image_le
    _ = (A.card + 1).choose 2 := Finset.card_sym2 A
    _ = A.card * (A.card + 1) / 2 := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

end OMA.E153W

open OMA.E153W in
theorem OMA.solution : OMA.R_Erdos153_erdos_153_R1_H2_R1.H2 := by
  intro M K n A hA hcard _hS hMK hwide
  classical
  set S : Finset ℕ := A + A with hSdef
  set t : ℕ := S.card with ht
  have hSne : S.Nonempty := hA.add hA
  have htpos : 0 < t := card_pos.mpr hSne
  -- the sorted sumset as a function on `ℕ`
  let g : ℕ → ℕ := fun j => if h : j < t then ((S.orderIsoOfFin rfl ⟨j, h⟩ : S) : ℕ) else 0
  have hg : ∀ j (h : j < t), g j = ((S.orderIsoOfFin rfl ⟨j, h⟩ : S) : ℕ) := by
    intro j h; simp only [g, dif_pos h]
  have hmono : ∀ j < t - 1, g j ≤ g (j + 1) := by
    intro j hj
    rw [hg j (by omega), hg (j + 1) (by omega)]
    have : (⟨j, by omega⟩ : Fin t) ≤ ⟨j + 1, by omega⟩ := by
      simp [Fin.le_def]
    exact (S.orderIsoOfFin rfl).monotone this
  -- rewrite the target sum as a sum over `range`
  have hsum : (∑ i : Fin (S.card - 1),
        (((S.orderIsoOfFin rfl ⟨i.1 + 1, by omega⟩ : S) : ℕ) -
         ((S.orderIsoOfFin rfl ⟨i.1, by omega⟩ : S) : ℕ)) ^ 2) =
      ∑ j ∈ range (t - 1), (g (j + 1) - g j) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (g (j + 1) - g j) ^ 2) (t - 1)]
    refine Fintype.sum_congr _ _ (fun i => ?_)
    have hi := i.2
    rw [hg i.1 (by omega), hg (i.1 + 1) (by omega)]
  rw [hsum]
  -- endpoints of the sorted sumset
  have hlast : g (t - 1) = S.max' hSne := by
    rw [hg (t - 1) (by omega), Finset.coe_orderIsoOfFin_apply]
    exact Finset.orderEmbOfFin_last rfl htpos
  have hfirst : g 0 = S.min' hSne := by
    rw [hg 0 htpos, Finset.coe_orderIsoOfFin_apply]
    exact Finset.orderEmbOfFin_zero rfl htpos
  obtain ⟨htel, -⟩ := tele g (t - 1) hmono
  rw [hlast, hfirst] at htel
  have hmax : A.max' hA + A.max' hA ≤ S.max' hSne :=
    S.le_max' _ (Finset.add_mem_add (A.max'_mem hA) (A.max'_mem hA))
  have hmin : S.min' hSne ≤ A.min' hA + A.min' hA :=
    S.min'_le _ (Finset.add_mem_add (A.min'_mem hA) (A.min'_mem hA))
  have hAle : A.min' hA ≤ A.max' hA := A.min'_le _ (A.max'_mem hA)
  set D : ℕ := A.max' hA - A.min' hA with hD
  set P : ℕ := ∑ j ∈ range (t - 1), (g (j + 1) - g j) with hP
  set Q : ℕ := ∑ j ∈ range (t - 1), (g (j + 1) - g j) ^ 2 with hQ
  have hPD : 2 * D ≤ P := by omega
  -- Cauchy–Schwarz
  have hCS : P ^ 2 ≤ (t - 1) * Q := by
    have := sq_sum_le_card_mul_sum_sq (s := range (t - 1))
      (f := fun j => g (j + 1) - g j)
    simpa [hP, hQ] using this
  -- size of the sumset
  set m : ℕ := n * (n + 1) / 2 with hm
  have htm : t ≤ m := by
    have := card_add_self_le A
    rw [hcard] at this
    exact this
  have h2m : n * (n + 1) = 2 * m := by
    rw [hm, Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self n)]
  have hKm : K * m ≤ 2 * D := by
    have h4 : K * (2 * m) ≤ 4 * D := by rw [← h2m, ← Nat.mul_assoc]; exact hwide
    have e1 : K * (2 * m) = 2 * (K * m) := by ring
    have e2 : 4 * D = 2 * (2 * D) := by ring
    rw [e1, e2] at h4
    exact Nat.le_of_mul_le_mul_left h4 (by norm_num)
  -- combine
  have hchain : m * (K ^ 2 * m) ≤ m * Q := by
    calc m * (K ^ 2 * m) = (K * m) ^ 2 := by ring
      _ ≤ (2 * D) ^ 2 := Nat.pow_le_pow_left hKm 2
      _ ≤ P ^ 2 := Nat.pow_le_pow_left hPD 2
      _ ≤ (t - 1) * Q := hCS
      _ ≤ m * Q := Nat.mul_le_mul_right Q (by omega)
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · rw [h0, Nat.mul_zero]; exact Nat.zero_le _
  · have hKQ : K ^ 2 * m ≤ Q := Nat.le_of_mul_le_mul_left hchain hpos
    calc M * m ≤ K ^ 2 * m := Nat.mul_le_mul_right m hMK
      _ ≤ Q := hKQ
