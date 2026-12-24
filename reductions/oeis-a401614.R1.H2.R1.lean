-- Credit: @MBimrose
import OMAReductions.R_oeis_a401614_R1

/-!
# Reduction of `oeis-a401614.R1.H2`

This file splits the endpoint-envelope repair target `OMA.R_oeis_a401614_R1.H2`
into three explicit hypotheses, `H1`, `H2`, and `H3`, and derives the target from them.

* `H1`: for every length `9 ≤ k ≤ 60`, there is a valid skyline of total height at
  most `4k - 14` (defect `D = 4k - sum ≥ 14`).
* `H2`: for every source length `m = n + 2`, a valid endpoint-high skyline
  whose shortened degree vector is invalid and whose total height is at most
  `4m - 18` admits a strictly lighter valid skyline of length `m - 1`.
* `H3`: for every source length `m = n + 2 ≥ 62`, a valid endpoint-high
  skyline whose shortened degree vector is invalid automatically has total
  height at most `4m - 18`.

The proof uses the reconstruction of a valid skyline from the H2 data, the
all-equal dense branch, the valid shortened-degree branch, a kernel-decided
small-length compression for target lengths below 9, and the three hypotheses
above in the remaining invalid branch.
-/

namespace OMA.R_oeis_a401614_R1_H2_R1

open OMA.S_oeis_a401614 Skyline401614 Classical

/-! ## Endpoint deletion degree operator and its valid branch -/

section Tpref

variable {n : ℕ}

/-- The pref of `s : Fin (m+1) → ℕ`, dropping its last vertex. -/
private def pref {m : ℕ} (s : Fin (m+1) → ℕ) : Fin m → ℕ :=
  fun i => s i.castSucc


/-- The degree (visibility-count) operator on skylines.  `T g i` is the number
of vertices seen by `i` in the visibility graph of `g`. -/
private noncomputable def T {m : ℕ} (g : Fin m → ℕ) : Fin m → ℕ :=
  fun i => Nat.card {j : Fin m // Sees g i j}

theorem T_apply {m : ℕ} (g : Fin m → ℕ) (i : Fin m) :
    T g i = Nat.card {j : Fin m // Sees g i j} := rfl

/-- The set of pref vertices that see the deleted last vertex. -/
private noncomputable def lastVisible {m : ℕ} (s : Fin (m+1) → ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i => Sees s i.castSucc (Fin.last m))

/-- **Prefix degree identity.**  In a valid skyline `s`, the height of the
pref vertex `i` equals its degree inside the pref plus the indicator of
whether `i` sees the deleted last vertex. -/
theorem pref_T_eq (s : Fin (n+2) → ℕ) (hs : Valid s) (i : Fin (n+1)) :
    pref s i = T (pref s) i +
      (if Sees s i.castSucc (Fin.last (n+1)) then 1 else 0) := by
  have h := Skyline401614.deletion_degree s hs i
  unfold T
  exact h.symm

/-- Subtractive form of `pref_T_eq`: `T (pref s)` is `pref s` lowered by
one exactly at the vertices seeing the deleted last vertex. -/
theorem T_pref_eq_sub (s : Fin (n+2) → ℕ) (hs : Valid s) (i : Fin (n+1)) :
    T (pref s) i =
      s i.castSucc -
        (if Sees s i.castSucc (Fin.last (n+1)) then 1 else 0) := by
  have h := pref_T_eq s hs i
  have hp : pref s i = s i.castSucc := rfl
  rw [hp] at h
  by_cases hv : Sees s i.castSucc (Fin.last (n+1))
  · rw [if_pos hv] at h ⊢
    omega
  · rw [if_neg hv] at h ⊢
    omega

theorem T_pref_eq_indicator (s : Fin (n+2) → ℕ) (hs : Valid s) :
    T (pref s) =
      fun i => pref s i - (if i ∈ lastVisible s then 1 else 0) := by
  funext i
  rw [T_pref_eq_sub s hs i]
  simp [pref, lastVisible]

/-- The last row of a valid skyline counts the pref vertices that see it. -/
theorem lastVisible_card_eq_last (s : Fin (n+2) → ℕ) (hs : Valid s) :
    (lastVisible s).card = s (Fin.last (n+1)) := by
  classical
  rw [← hs (Fin.last (n+1)), visibility_count, card_sum, Fin.sum_univ_castSucc]
  have diag : ¬ Sees s (Fin.last (n+1)) (Fin.last (n+1)) := fun h => h.1 rfl
  rw [if_neg diag, add_zero]
  have hsum : (∑ i : Fin (n+1),
        (if Sees s (Fin.last (n+1)) i.castSucc then 1 else 0)) =
      ∑ i : Fin (n+1), (if i ∈ lastVisible s then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hv : i ∈ lastVisible s
    · have hv' : Sees s i.castSucc (Fin.last (n+1)) := by
        simpa [lastVisible] using hv
      rw [if_pos (sees_symm hv'), if_pos hv]
    · have hv' : ¬ Sees s i.castSucc (Fin.last (n+1)) := by
        simpa [lastVisible] using hv
      rw [if_neg (fun v => hv' (sees_symm v)), if_neg hv]
  rw [hsum]
  simp

/-- Sum of degrees of the pref: deleting the last vertex removes exactly
`|lastVisible s| = s_last` from the total height. -/
theorem sum_T_pref_eq (s : Fin (n+2) → ℕ) (hs : Valid s) :
    (∑ i : Fin (n+1), T (pref s) i) =
      (∑ i : Fin (n+1), pref s i) - (lastVisible s).card := by
  classical
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin (n+1))),
      (if i ∈ lastVisible s then (1 : ℕ) else 0) ≤ pref s i := by
    intro i _
    by_cases hv : i ∈ lastVisible s
    · rw [if_pos hv]
      have hv' : Sees s i.castSucc (Fin.last (n+1)) := by
        simpa [lastVisible] using hv
      have h := Skyline401614.deletion_degree s hs i
      rw [if_pos hv'] at h
      simp only [pref]
      omega
    · rw [if_neg hv]
      exact Nat.zero_le _
  calc
    (∑ i : Fin (n+1), T (pref s) i)
        = ∑ i : Fin (n+1),
            (pref s i - (if i ∈ lastVisible s then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact congrFun (T_pref_eq_indicator s hs) i
    _ = (∑ i : Fin (n+1), pref s i) -
          ∑ i : Fin (n+1), (if i ∈ lastVisible s then (1 : ℕ) else 0) := by
          rw [Finset.sum_tsub_distrib (s := Finset.univ) hle]
    _ = (∑ i : Fin (n+1), pref s i) - (lastVisible s).card := by
          congr 1
          simp

theorem sum_T_pref_eq_sub_last (s : Fin (n+2) → ℕ) (hs : Valid s) :
    (∑ i : Fin (n+1), T (pref s) i) =
      (∑ i : Fin (n+1), s i.castSucc) - s (Fin.last (n+1)) := by
  rw [sum_T_pref_eq s hs, lastVisible_card_eq_last s hs]
  rfl

/-! ### (C) Strict decrease of the total height -/

/-- **Strict decrease.**  If the last height is at least `2`, then the degree
map of the pref has strictly smaller total height than `s`. -/
theorem sum_T_lt (s : Fin (n+2) → ℕ) (hs : Valid s)
    (hlast : 2 ≤ s (Fin.last (n+1))) :
    (∑ i : Fin (n+1), T (pref s) i) < ∑ i : Fin (n+2), s i := by
  rw [sum_T_pref_eq_sub_last s hs, Fin.sum_univ_castSucc s]
  omega

/-! ### (D) Discharging the valid `T (pref s)` branch -/

/-- **Endpoint-compression core, `T(pref)` valid branch.**  If `s` is valid
with last height at least `2`, and `T (pref s)` is itself valid, then
`T (pref s)` is a strictly lighter valid skyline of length `n+1`. -/
theorem compress_of_Tpref_valid (s : Fin (n+2) → ℕ) (hs : Valid s)
    (hlast : 2 ≤ s (Fin.last (n+1)))
    (hvalid : Valid (T (pref s))) :
    ∃ h : Fin (n+1) → ℕ, Valid h ∧ (∑ i, h i) < ∑ i, s i :=
  ⟨T (pref s), hvalid, sum_T_lt s hs hlast⟩

end Tpref

/-! ## Reconstruction of the valid skyline from the H2 data -/

namespace A401614H2Work
open OMA.S_oeis_a401614 Skyline401614 Classical

variable {n : ℕ}

/-! ### `Fin.snoc` bookkeeping -/

/-- The new skyline agrees with `g` on the `castSucc` part. -/
theorem snoc_val_castSucc (g : Fin (n + 1) → ℕ) (c : ℕ) (i : Fin (n + 1)) :
    (Fin.snoc g c : Fin (n + 2) → ℕ) i.castSucc = g i := by
  simp

/-- The new skyline has height `c` at its last index. -/
theorem snoc_val_last (g : Fin (n + 1) → ℕ) (c : ℕ) :
    (Fin.snoc g c : Fin (n + 2) → ℕ) (Fin.last (n + 1)) = c := by
  simp

/-- The total height of the reconstructed skyline. -/
theorem sum_snoc (g : Fin (n + 1) → ℕ) (c : ℕ) :
    (∑ i : Fin (n + 2), (Fin.snoc g c : Fin (n + 2) → ℕ) i) =
      (∑ i : Fin (n + 1), g i) + c := by
  rw [Fin.sum_univ_castSucc]
  simp

/-! ### Visibility to the new last storey is the H2 envelope -/

/-- The exact converse of the reduction's `endpoint_binary` envelope step: in the skyline
`Fin.snoc g c`, building `i.castSucc` sees the new last storey iff the heights satisfy the
H2 linear inequality against every later building `k`.  (The indices strictly between
`i.castSucc` and the last index are exactly the `k.castSucc` with `i < k`, and the three
position distances are nonnegative there.) -/
theorem sees_snoc_last_iff (g : Fin (n + 1) → ℕ) (c : ℕ) (i : Fin (n + 1)) :
    Sees (Fin.snoc g c : Fin (n + 2) → ℕ) i.castSucc (Fin.last (n + 1)) ↔
      ∀ k : Fin (n + 1), i < k →
        (g k : ℤ) * ((n + 1 : ℕ) - (i : ℤ)) ≤
          (g i : ℤ) * ((n + 1 : ℕ) - (k : ℤ)) + (c : ℤ) * ((k : ℤ) - (i : ℤ)) := by
  constructor
  · intro h k ik
    have btw : i.castSucc < k.castSucc ∧ k.castSucc < Fin.last (n + 1) :=
      ⟨Fin.castSucc_lt_castSucc_iff.mpr ik, Fin.castSucc_lt_last k⟩
    have w := h.2 k.castSucc (Or.inl btw)
    rw [snoc_val_castSucc, snoc_val_castSucc, snoc_val_last] at w
    change (g k : ℤ) * |(((n + 1 : ℕ) : ℤ)) - (i : ℤ)| ≤
      (g i : ℤ) * |(((n + 1 : ℕ) : ℤ)) - (k : ℤ)| + (c : ℤ) * |(k : ℤ) - (i : ℤ)| at w
    push_cast at w ⊢
    simpa [abs_of_nonneg (show (0 : ℤ) ≤ n + 1 - (i : ℤ) by omega),
      abs_of_nonneg (show (0 : ℤ) ≤ n + 1 - (k : ℤ) by omega),
      abs_of_nonneg (show (0 : ℤ) ≤ (k : ℤ) - (i : ℤ) by omega)] using w
  · intro h
    refine ⟨Fin.castSucc_ne_last i, fun k hk => ?_⟩
    rcases hk with ⟨a, b⟩ | ⟨a, b⟩
    · -- `k` is a `castSucc` index corresponding to some `m > i`
      have kn : (k : ℕ) < n + 1 := b
      let m : Fin (n + 1) := ⟨k.val, kn⟩
      have km : k = m.castSucc := Fin.ext rfl
      have im : i < m := by
        rw [← Fin.castSucc_lt_castSucc_iff, ← km]
        exact a
      have w := h m im
      rw [km, snoc_val_castSucc, snoc_val_castSucc, snoc_val_last]
      change (g m : ℤ) * |(((n + 1 : ℕ) : ℤ)) - (i : ℤ)| ≤
        (g i : ℤ) * |(((n + 1 : ℕ) : ℤ)) - (m : ℤ)| + (c : ℤ) * |(m : ℤ) - (i : ℤ)|
      push_cast at w ⊢
      simpa [abs_of_nonneg (show (0 : ℤ) ≤ n + 1 - (i : ℤ) by omega),
        abs_of_nonneg (show (0 : ℤ) ≤ n + 1 - (m : ℤ) by omega),
        abs_of_nonneg (show (0 : ℤ) ≤ (m : ℤ) - (i : ℤ) by omega)] using w
    · exact absurd a (not_lt_of_ge (Fin.le_last k))

/-- The H2 envelope inequality supplies the new edge at each index of `L`. -/
theorem sees_snoc_last_of_mem (g : Fin (n + 1) → ℕ) (L : Finset (Fin (n + 1)))
    (hline : ∀ i, i ∈ L ↔ ∀ k, i < k →
      (g k : ℤ) * ((n + 1 : ℕ) - (i : ℤ)) ≤
        (g i : ℤ) * ((n + 1 : ℕ) - (k : ℤ)) + (L.card : ℤ) * ((k : ℤ) - (i : ℤ)))
    {i : Fin (n + 1)} (hi : i ∈ L) :
    Sees (Fin.snoc g L.card : Fin (n + 2) → ℕ) i.castSucc (Fin.last (n + 1)) :=
  (sees_snoc_last_iff (g := g) (c := L.card) i).2 ((hline i).1 hi)

/-- Conversely, the new edge is absent outside `L`. -/
theorem sees_snoc_last_of_not_mem (g : Fin (n + 1) → ℕ) (L : Finset (Fin (n + 1)))
    (hline : ∀ i, i ∈ L ↔ ∀ k, i < k →
      (g k : ℤ) * ((n + 1 : ℕ) - (i : ℤ)) ≤
        (g i : ℤ) * ((n + 1 : ℕ) - (k : ℤ)) + (L.card : ℤ) * ((k : ℤ) - (i : ℤ)))
    {i : Fin (n + 1)} (hi : i ∉ L) :
    ¬ Sees (Fin.snoc g L.card : Fin (n + 2) → ℕ) i.castSucc (Fin.last (n + 1)) :=
  fun v => hi ((hline i).2 ((sees_snoc_last_iff (g := g) (c := L.card) i).1 v))

/-! ### The two families of rows -/

/-- `castSucc` rows: deletion-style splitting of the visibility count.  The row of
`i.castSucc` in `Fin.snoc g L.card` is the row of `i` in `g` plus the new edge, which
exists exactly when `i ∈ L`; the degree hypothesis then says this sum is `g i`. -/
theorem card_vis_castSucc (g : Fin (n + 1) → ℕ) (L : Finset (Fin (n + 1)))
    (hdeg : ∀ i, g i = Nat.card {j // Sees g i j} + (if i ∈ L then 1 else 0))
    (hline : ∀ i, i ∈ L ↔ ∀ k, i < k →
      (g k : ℤ) * ((n + 1 : ℕ) - (i : ℤ)) ≤
        (g i : ℤ) * ((n + 1 : ℕ) - (k : ℤ)) + (L.card : ℤ) * ((k : ℤ) - (i : ℤ)))
    (i : Fin (n + 1)) :
    Nat.card {j : Fin (n + 2) //
      Sees (Fin.snoc g L.card : Fin (n + 2) → ℕ) i.castSucc j} = g i := by
  classical
  have htrunc : (fun k : Fin (n + 1) => (Fin.snoc g L.card : Fin (n + 2) → ℕ) k.castSucc)
      = g := by
    funext k
    exact snoc_val_castSucc g L.card k
  have t := truncated_count (Fin.snoc g L.card : Fin (n + 2) → ℕ) i
  rw [htrunc] at t
  have hd := hdeg i
  by_cases h : i ∈ L
  · have hs := sees_snoc_last_of_mem g L hline h
    rw [if_pos hs] at t
    rw [if_pos h] at hd
    exact t.symm.trans hd.symm
  · have hs := sees_snoc_last_of_not_mem g L hline h
    rw [if_neg hs] at t
    rw [if_neg h] at hd
    exact t.symm.trans hd.symm

/-- The last row of any skyline on `Fin (n+2)`, written as a sum over the `castSucc` part
(diagonal excluded, symmetry of `Sees` used to count incoming edges). -/
theorem card_vis_last_eq_sum (u : Fin (n + 2) → ℕ) :
    Nat.card {j : Fin (n + 2) // Sees u (Fin.last (n + 1)) j} =
      ∑ i : Fin (n + 1), (if Sees u i.castSucc (Fin.last (n + 1)) then 1 else 0) := by
  classical
  rw [visibility_count, card_sum, Fin.sum_univ_castSucc]
  have diag : ¬ Sees u (Fin.last (n + 1)) (Fin.last (n + 1)) := fun v => v.1 rfl
  simp only [diag, if_false, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  by_cases a : Sees u i.castSucc (Fin.last (n + 1))
  · simp [a, sees_symm a]
  · have nv : ¬ Sees u (Fin.last (n + 1)) i.castSucc := fun e => a (sees_symm e)
    simp [a, nv]

/-- Last row: the appended storey sees exactly the indices of `L`. -/
theorem card_vis_last (g : Fin (n + 1) → ℕ) (L : Finset (Fin (n + 1)))
    (hline : ∀ i, i ∈ L ↔ ∀ k, i < k →
      (g k : ℤ) * ((n + 1 : ℕ) - (i : ℤ)) ≤
        (g i : ℤ) * ((n + 1 : ℕ) - (k : ℤ)) + (L.card : ℤ) * ((k : ℤ) - (i : ℤ))) :
    Nat.card {j : Fin (n + 2) //
      Sees (Fin.snoc g L.card : Fin (n + 2) → ℕ) (Fin.last (n + 1)) j} = L.card := by
  classical
  rw [card_vis_last_eq_sum]
  have hsum : (∑ i : Fin (n + 1),
        (if Sees (Fin.snoc g L.card : Fin (n + 2) → ℕ) i.castSucc
          (Fin.last (n + 1)) then 1 else 0)) =
      ∑ i : Fin (n + 1), (if i ∈ L then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ L
    · rw [if_pos (sees_snoc_last_of_mem g L hline h), if_pos h]
    · rw [if_neg (sees_snoc_last_of_not_mem g L hline h), if_neg h]
  rw [hsum, Finset.sum_ite_mem]
  simp

/-! ### The reconstructed skyline is valid -/

/-- **Reconstruction half of H2.**  If `g` has one missing incidence at each index of `L`
(and none elsewhere), and `L` is exactly the right visibility envelope of the skyline
`Fin.snoc g L.card`, then that skyline is valid: the converse of `endpoint_binary`. -/
theorem valid_snoc (g : Fin (n + 1) → ℕ) (L : Finset (Fin (n + 1)))
    (_hlast : Fin.last n ∈ L) (_hcard : 2 ≤ L.card)
    (hdeg : ∀ i, g i = Nat.card {j // Sees g i j} + (if i ∈ L then 1 else 0))
    (hline : ∀ i, i ∈ L ↔ ∀ k, i < k →
      (g k : ℤ) * ((n + 1 : ℕ) - (i : ℤ)) ≤
        (g i : ℤ) * ((n + 1 : ℕ) - (k : ℤ)) + (L.card : ℤ) * ((k : ℤ) - (i : ℤ))) :
    Valid (Fin.snoc g L.card : Fin (n + 2) → ℕ) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [snoc_val_last]
    exact card_vis_last g L hline
  · rw [snoc_val_castSucc]
    exact card_vis_castSucc g L hdeg hline j

/-- **The target form**, matching `Reconstruct` of the H2 bridge exactly: the H2 data
produces a valid skyline `Fin.snoc g L.card`, whose total height is `(∑ i, g i) + L.card`
by `sum_snoc`.  Neither the budget inequality nor the bounds `Fin.last n ∈ L` and
`2 ≤ L.card` are needed for the reconstruction itself. -/
theorem reconstruct :
    ∀ (n : ℕ) (g : Fin (n + 1) → ℕ) (L : Finset (Fin (n + 1))),
      Fin.last n ∈ L → 2 ≤ L.card →
      (∀ i, g i = Nat.card {j // Sees g i j} + (if i ∈ L then 1 else 0)) →
      (∀ i, i ∈ L ↔ ∀ k, i < k →
        (g k : ℤ) * ((n + 1 : ℕ) - (i : ℤ)) ≤
          (g i : ℤ) * ((n + 1 : ℕ) - (k : ℤ)) + (L.card : ℤ) * ((k : ℤ) - (i : ℤ))) →
      Valid (Fin.snoc g L.card : Fin (n + 2) → ℕ) := by
  intro n g L hlast hcard hdeg hline
  exact valid_snoc g L hlast hcard hdeg hline

end A401614H2Work

namespace A401614H2

open OMA.S_oeis_a401614 Skyline401614 Classical

/-- Adding the cardinality of the right-visibility set as a new last roof
reconstructs a valid skyline from the equations in H2. -/
lemma valid_snoc (n : ℕ) (g : Fin (n + 1) → ℕ) (L : Finset (Fin (n + 1)))
    (hlast : Fin.last n ∈ L) (hcard : 2 ≤ L.card)
    (hdefect : ∀ i, g i = Nat.card {j // Sees g i j} +
      (if i ∈ L then 1 else 0))
    (henv : ∀ i, i ∈ L ↔ ∀ k, i < k →
      (g k : ℤ) * ((n + 1 : ℕ) - (i : ℤ)) ≤
        (g i : ℤ) * ((n + 1 : ℕ) - (k : ℤ)) +
          (L.card : ℤ) * ((k : ℤ) - i)) :
    Valid (Fin.snoc g L.card) := by
  exact A401614H2Work.valid_snoc g L hlast hcard hdefect henv

/-- The sum of the reconstructed skyline. -/
lemma sum_snoc (n : ℕ) (g : Fin (n + 1) → ℕ) (L : Finset (Fin (n + 1))) :
    (∑ i, Fin.snoc g L.card i) = (∑ i, g i) + L.card := by
  rw [Fin.sum_univ_castSucc]
  simp

/-- The all-equal skyline discharges every budget strictly above its sum. -/
lemma all_equal_repair (n B : ℕ) (hB : (n + 1) * n < B) :
    ∃ h : Fin (n + 1) → ℕ, Valid h ∧ (∑ i, h i) < B := by
  refine ⟨fun _ => n, ?_, ?_⟩
  · simpa using Skyline401614.all_equal_valid (n + 1)
  · simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hB

end A401614H2

/-! ## Small-length compression, decided in the kernel -/



/-- All excess vectors `e : Fin L → ℕ` of total at most `E`. -/
private def enumExcess : (L : ℕ) → (E : ℕ) → List (Fin L → ℕ)
  | 0, _ => [fun i => Fin.elim0 i]
  | L + 1, E =>
      (List.range (E + 1)).flatMap fun x =>
        (enumExcess L (E - x)).map fun v => Fin.cons x v

/-- Baseline height vector with first height `1` and all other heights `2`. -/
private def baseHeight (L : ℕ) (i : Fin L) : ℕ :=
  if i.val = 0 then 1 else 2

private def baseVec (L : ℕ) (e : Fin L → ℕ) : Fin L → ℕ :=
  fun i => baseHeight L i + e i

/-- Computable visibility predicate matching `Sees`. -/
private def seesBool {n : ℕ} (h : Fin n → ℕ) (i j : Fin n) : Bool :=
  if i = j then false else
    (List.finRange n).all fun k =>
      if i < k ∧ k < j ∨ j < k ∧ k < i then
        decide ((h k : ℤ) * |(j : ℤ) - i| ≤
          (h i : ℤ) * |(j : ℤ) - k| + (h j : ℤ) * |(k : ℤ) - i|)
      else true

/-- Computable visibility degree. -/
private def degreeBool {n : ℕ} (h : Fin n → ℕ) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n => seesBool h i j).card

private def validBool {n : ℕ} (h : Fin n → ℕ) : Bool :=
  (List.finRange n).all fun i => decide (degreeBool h i = h i)

private def noValidCandidates (L E : ℕ) : Bool :=
  (enumExcess L E).all fun e => !(validBool (baseVec L e))

lemma seesBool_eq_true {n : ℕ} (h : Fin n → ℕ) (i j : Fin n) :
    seesBool h i j = true ↔ Sees h i j := by
  unfold seesBool Sees
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    rw [List.all_eq_true]
    constructor
    · intro H
      refine ⟨hij, ?_⟩
      intro k hk
      have hk' : (if i < k ∧ k < j ∨ j < k ∧ k < i then
          decide ((h k : ℤ) * |(j : ℤ) - i| ≤
            (h i : ℤ) * |(j : ℤ) - k| + (h j : ℤ) * |(k : ℤ) - i|)
          else true) = true := by
        simpa using H k
      rw [if_pos hk] at hk'
      exact of_decide_eq_true hk'
    · intro H k _
      by_cases hk : i < k ∧ k < j ∨ j < k ∧ k < i
      · rw [if_pos hk]
        exact decide_eq_true (H.2 k hk)
      · rw [if_neg hk]

lemma degreeBool_eq_card {n : ℕ} (h : Fin n → ℕ) (i : Fin n) :
    degreeBool h i = Nat.card {j : Fin n // Sees h i j} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold degreeBool
  congr 1
  ext j
  simp [seesBool_eq_true]

lemma validBool_eq_true {n : ℕ} (h : Fin n → ℕ) :
    validBool h = true ↔ Valid h := by
  unfold validBool Valid
  rw [List.all_eq_true]
  constructor
  · intro H i
    have hi : decide (degreeBool h i = h i) = true := by
      simpa using H i
    rw [← degreeBool_eq_card]
    exact of_decide_eq_true hi
  · intro H i _
    have hi : degreeBool h i = h i := by
      rw [degreeBool_eq_card]
      exact H i
    simp [hi]

lemma mem_enumExcess : ∀ (L E : ℕ) (e : Fin L → ℕ),
    e ∈ enumExcess L E ↔ (∑ i, e i) ≤ E := by
  intro L
  induction L with
  | zero =>
      intro E e
      have he : e = fun i => Fin.elim0 i := by funext i; exact Fin.elim0 i
      subst he
      simp [enumExcess]
  | succ L ih =>
      intro E e
      simp only [enumExcess, List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨x, hx, v, hv, rfl⟩
        have hsum : (∑ i : Fin (L + 1), Fin.cons x v i) = x + ∑ i : Fin L, v i := by
          rw [Fin.sum_univ_succ]
          simp
        have hvle := (ih (E - x) v).mp hv
        omega
      · intro he
        refine ⟨e 0, ?_, (fun i : Fin L => e i.succ), ?_, ?_⟩
        · have h0 : e 0 ≤ ∑ i : Fin (L + 1), e i :=
            Finset.single_le_sum (fun i _ => Nat.zero_le (e i)) (Finset.mem_univ 0)
          omega
        · apply (ih (E - e 0) (fun i : Fin L => e i.succ)).mpr
          have hsum : (∑ i : Fin (L + 1), e i) = e 0 + ∑ i : Fin L, e i.succ := by
            rw [Fin.sum_univ_succ]
          omega
        · ext i
          cases i using Fin.cases <;> simp

lemma sees_adj {n : ℕ} (h : Fin n → ℕ) {i j : Fin n}
    (hij : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) : Sees h i j := by
  refine ⟨?_, ?_⟩
  · intro hEq; subst hEq; omega
  · intro k hk
    omega

lemma one_le_card_of_sees {n : ℕ} (h : Fin n → ℕ) (i j : Fin n)
    (hj : Sees h i j) :
    1 ≤ Nat.card {j' : Fin n // Sees h i j'} := by
  classical
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_pos_iff.mpr ⟨⟨j, hj⟩⟩

lemma two_le_card_of_sees {n : ℕ} (h : Fin n → ℕ) (i j1 j2 : Fin n)
    (h1 : Sees h i j1) (h2 : Sees h i j2) (hne : j1 ≠ j2) :
    2 ≤ Nat.card {j : Fin n // Sees h i j} := by
  classical
  rw [Nat.card_eq_fintype_card]
  let f : Fin 2 → {j : Fin n // Sees h i j} := fun a =>
    if a = 0 then ⟨j1, h1⟩ else ⟨j2, h2⟩
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · change (⟨j1, h1⟩ : {j : Fin n // Sees h i j}) = ⟨j2, h2⟩ at hab
      have hv : j1 = j2 := congrArg (fun x : {j : Fin n // Sees h i j} => x.val) hab
      exact absurd hv hne
    · change (⟨j2, h2⟩ : {j : Fin n // Sees h i j}) = ⟨j1, h1⟩ at hab
      have hv : j2 = j1 := congrArg (fun x : {j : Fin n // Sees h i j} => x.val) hab
      exact absurd hv.symm hne
    · rfl
  have hle := Fintype.card_le_of_injective f hf
  simpa using hle

lemma sum_baseHeight (L : ℕ) (hL : 1 ≤ L) :
    (∑ i : Fin L, baseHeight L i) = 2 * L - 1 := by
  cases L with
  | zero => omega
  | succ L =>
      rw [Fin.sum_univ_succ]
      simp [baseHeight]
      omega


lemma baseHeight_le_of_valid {k : ℕ} (hk : 1 ≤ k) {s : Fin (k + 1) → ℕ}
    (hs : Valid s) (hlast : 2 ≤ s (Fin.last k)) :
    ∀ i : Fin (k + 1), baseHeight (k + 1) i ≤ s i := by
  intro i
  by_cases h0 : i.val = 0
  · have hbase : baseHeight (k + 1) i = 1 := by simp [baseHeight, h0]
    rw [hbase]
    let j : Fin (k + 1) := ⟨1, by omega⟩
    have hadj : (i : ℕ) + 1 = j := by
      have hi : (i : ℕ) = 0 := h0
      simp [j, hi]
    have hsee : Sees s i j := sees_adj s (Or.inl hadj)
    have hcard := one_le_card_of_sees s i j hsee
    rw [← hs i]
    exact hcard
  · have hbase : baseHeight (k + 1) i = 2 := by simp [baseHeight, h0]
    rw [hbase]
    by_cases hlast_i : i = Fin.last k
    · subst hlast_i
      simpa using hlast
    · have hilt : i.val < k := by
        have hne : i.val ≠ k := by
          intro h
          apply hlast_i
          apply Fin.ext
          simpa [Fin.last] using h
        have := i.isLt
        omega
      let jl : Fin (k + 1) := ⟨i.val - 1, by omega⟩
      let jr : Fin (k + 1) := ⟨i.val + 1, by omega⟩
      have hleft : Sees s i jl := by
        apply sees_adj s
        right
        simp [jl]
        omega
      have hright : Sees s i jr := by
        apply sees_adj s
        left
        simp [jr]
      have hne : jl ≠ jr := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [jl, jr] at hv
        omega
      have hcard := two_le_card_of_sees s i jl jr hleft hright hne
      rw [← hs i]
      exact hcard

private def minimizer : (k : ℕ) → Fin k → ℕ
  | 0 => fun i => Fin.elim0 i
  | 1 => fun _ => 0
  | 2 => ![1, 1]
  | 3 => ![1, 2, 1]
  | 4 => ![1, 2, 2, 1]
  | 5 => ![1, 3, 2, 3, 1]
  | 6 => ![1, 3, 2, 4, 2, 2]
  | 7 => ![1, 3, 2, 4, 2, 3, 1]
  | 8 => ![1, 3, 2, 4, 2, 4, 2, 2]
  | _ => fun _ => 0

private def minSum : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 4
  | 4 => 6
  | 5 => 10
  | 6 => 14
  | 7 => 16
  | 8 => 20
  | _ => 0

set_option maxRecDepth 100000 in
lemma minimizer_valid : ∀ k, k < 9 → Valid (minimizer k) := by
  intro k hk
  interval_cases k <;> rw [← validBool_eq_true] <;> decide

set_option maxRecDepth 100000 in
lemma minimizer_sum : ∀ k, k < 9 →
    (∑ i, minimizer k i) = minSum k := by
  intro k hk
  interval_cases k <;> decide

set_option maxRecDepth 100000 in
lemma candidates_clear : ∀ k, 1 ≤ k → k ≤ 8 →
    noValidCandidates (k + 1) (minSum k - (2 * (k + 1) - 1)) = true := by
  intro k hk1 hk8
  interval_cases k <;> decide

lemma no_small_counterexample (k : ℕ) (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (s : Fin (k + 1) → ℕ) (hs : Valid s)
    (hlast : 2 ≤ s (Fin.last k))
    (hle : (∑ i, s i) ≤ minSum k) : False := by
  let e : Fin (k + 1) → ℕ := fun i => s i - baseHeight (k + 1) i
  have hb : ∀ i : Fin (k + 1), baseHeight (k + 1) i ≤ s i :=
    baseHeight_le_of_valid hk1 hs hlast
  have heq : baseVec (k + 1) e = s := by
    funext i
    simp only [baseVec, e]
    have := hb i
    omega
  have hsum_s : (∑ i : Fin (k + 1), s i) =
      (∑ i : Fin (k + 1), baseHeight (k + 1) i) + ∑ i : Fin (k + 1), e i := by
    calc (∑ i : Fin (k + 1), s i) = ∑ i : Fin (k + 1), baseVec (k + 1) e i := by
          rw [heq]
      _ = ∑ i : Fin (k + 1), (baseHeight (k + 1) i + e i) := rfl
      _ = _ := Finset.sum_add_distrib
  have hsum_b : (∑ i : Fin (k + 1), baseHeight (k + 1) i) = 2 * (k + 1) - 1 :=
    sum_baseHeight (k + 1) (by omega)
  have hE : (∑ i : Fin (k + 1), e i) ≤ minSum k - (2 * (k + 1) - 1) := by
    omega
  have hmem : e ∈ enumExcess (k + 1) (minSum k - (2 * (k + 1) - 1)) :=
    (mem_enumExcess (k + 1) (minSum k - (2 * (k + 1) - 1)) e).mpr hE
  have hcheck := candidates_clear k hk1 hk8
  unfold noValidCandidates at hcheck
  rw [List.all_eq_true] at hcheck
  have hfalse : validBool (baseVec (k + 1) e) = false := by
    have h := hcheck e hmem
    simpa using h
  have htrue : validBool (baseVec (k + 1) e) = true := by
    rw [validBool_eq_true]
    rw [heq]
    exact hs
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

lemma H_small_aux (k : ℕ) (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (s : Fin (k + 1) → ℕ) (hs : Valid s)
    (hlast : 2 ≤ s (Fin.last k)) :
    ∃ h : Fin k → ℕ, Valid h ∧ (∑ i, h i) < ∑ i, s i := by
  have hklt : k < 9 := by omega
  by_cases hgt : minSum k < ∑ i, s i
  · refine ⟨minimizer k, minimizer_valid k hklt, ?_⟩
    rw [minimizer_sum k hklt]
    exact hgt
  · exfalso
    exact no_small_counterexample k hk1 hk8 s hs hlast (by omega)

lemma h_small_proved :
    ∀ (k : ℕ), k < 9 → ∀ (s : Fin (k + 1) → ℕ), Valid s →
      2 ≤ s (Fin.last k) →
      ∃ h : Fin k → ℕ, Valid h ∧ (∑ i, h i) < ∑ i, s i := by
  intro k hk s hs hlast
  by_cases hk0 : k = 0
  · subst hk0
    exfalso
    have h0 : s 0 = 0 := by
      rw [← hs 0]
      classical
      rw [Nat.card_eq_fintype_card]
      have hempty : IsEmpty {j : Fin 1 // Sees s 0 j} :=
        ⟨fun ⟨j, hj⟩ => by
          fin_cases j
          exact hj.1 rfl⟩
      exact Fintype.card_eq_zero_iff.mpr hempty
    have hlast' : 2 ≤ s 0 := by simpa [Fin.last] using hlast
    omega
  · have hk1 : 1 ≤ k := by omega
    have hk8 : k ≤ 8 := by omega
    exact H_small_aux k hk1 hk8 s hs hlast


/-! ## The hypotheses and the reduction theorem -/

/-- Finite-range skyline family: every length `9 ≤ k ≤ 60` admits a valid
skyline with total height at most `4k - 14`. -/
def H1 : Prop :=
  ∀ (k : ℕ), 9 ≤ k → k ≤ 60 →
    ∃ h : Fin k → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * k - 14

/-- Invalid-shortened-degree compression below the `4(n+2) - 18` threshold:
a valid endpoint-high skyline with invalid shortened degree vector and
`sum s ≤ 4(n+2) - 18` has a strictly lighter valid skyline of length `n + 1`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (s : Fin (n + 2) → ℕ), Valid s →
    2 ≤ s (Fin.last (n + 1)) →
    ¬ Valid (T (pref s)) →
    (∑ i, s i) ≤ 4 * (n + 2) - 18 →
    ∃ h : Fin (n + 1) → ℕ, Valid h ∧ (∑ i, h i) < ∑ i, s i

/-- Confinement: for source length `m = n + 2 ≥ 62`, a valid endpoint-high
skyline whose shortened degree vector is invalid automatically has sum at most
`4(n+2) - 18`. -/
def H3 : Prop :=
  ∀ (n : ℕ) (s : Fin (n + 2) → ℕ), Valid s →
    2 ≤ s (Fin.last (n + 1)) →
    ¬ Valid (T (pref s)) →
    62 ≤ n + 2 →
    (∑ i, s i) ≤ 4 * (n + 2) - 18

theorem main : H1 → H2 → H3 → OMA.R_oeis_a401614_R1.H2 := by
  intro h1 h2 h3 n g L hlast hcard hdefect henv _hlo _hhi
  let B := (∑ i, g i) + L.card
  by_cases hdense : (n + 1) * n < B
  · exact A401614H2.all_equal_repair n B hdense
  · have hsum : B ≤ (n + 1) * n := by omega
    let s : Fin (n + 2) → ℕ := Fin.snoc g L.card
    have hs : Valid s := A401614H2.valid_snoc n g L hlast hcard hdefect henv
    have hslast : 2 ≤ s (Fin.last (n + 1)) := by simpa [s] using hcard
    have hstot : (∑ i, s i) = B := A401614H2.sum_snoc n g L
    by_cases hk : n + 1 < 9
    · obtain ⟨h, hh, hlt⟩ := h_small_proved (n + 1) hk s hs hslast
      exact ⟨h, hh, by simpa [hstot] using hlt⟩
    · have hk9 : 9 ≤ n + 1 := by omega
      by_cases hv : Valid (T (pref s))
      · obtain ⟨h, hh, hlt⟩ := compress_of_Tpref_valid s hs hslast hv
        exact ⟨h, hh, by simpa [hstot] using hlt⟩
      · by_cases hD : (∑ i, s i) ≤ 4 * (n + 2) - 18
        · obtain ⟨h, hh, hlt⟩ := h2 n s hs hslast hv hD
          exact ⟨h, hh, by simpa [hstot] using hlt⟩
        · have hltD : 4 * (n + 2) - 18 < ∑ i, s i := Nat.lt_of_not_ge hD
          by_cases hbig : 62 ≤ n + 2
          · have hle := h3 n s hs hslast hv hbig
            omega
          · have hk60 : n + 1 ≤ 60 := by omega
            have heq : 4 * (n + 2) - 18 = 4 * (n + 1) - 14 := by omega
            have hgtsum : 4 * (n + 1) - 14 < ∑ i, s i := by rwa [heq] at hltD
            obtain ⟨h, hh, hle⟩ := h1 (n + 1) hk9 hk60
            exact ⟨h, hh, by simpa [hstot] using lt_of_le_of_lt hle hgtsum⟩

end OMA.R_oeis_a401614_R1_H2_R1
