import OMAStatements.S_mo_342881

/-!
# Mesh-independent derivative bounds for Type II spline interpolation

Source: https://mathoverflow.net/questions/342881
Statement by @matteson. The Rolle transfer, the linear case and the final
downward induction are adapted from @treybeathard-jpg, PR 260355.
https://github.com/lefttosolve2/open-math-agents/pull/260355

For m = p + 1, the proof uses an even-degree null spline, inspired by
A. Yu. Shadrin, Acta Math. 187 (2001), 59–137, doi:10.1007/BF02392832,
especially the comparison spline and its invariant in sections 1.4–1.8.

* The paths below encode exterior powers of Taylor translation using prefix
  counts of subsets. The cut at a knot moves a particle from 0 to 2p.
  The depth comparison couples positive terms in two path sums. After at
  most p + 1 cuts the paired profiles agree. All subsequent factors can
  be shared, regardless of the lengths of the intervals.
* The resulting spline S has alternating sign, a lower bound on the mass
  in each cell and a uniform bound on scaled jets of orders p through 2p.
* If E is the interpolation error, taking p derivatives of S + w E'
  produces at least n - p ordered alternating samples of definite size.
  The primitive of E' vanishes at the knots. Taylor blossoms and insertion
  of knots transfer the samples to distinct windows of the padded mesh.
* For each sufficiently small w at most 2p windows can be missed. A finite
  cover of the possible multipliers now bounds the number of cells in
  which the desired estimate can fail. Odd reflection replicates any
  violation arbitrarily often with exactly the same bounds. This yields
  the estimate at order m. The Rolle argument gives all remaining orders.
-/

namespace Lidstone
open OMA.S_mo_342881 Set

private theorem mo342881_piece_deriv (m n : ℕ) (hn : 0 < n)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ (2 * m) f (interval x)) (p : Fin n → Polynomial ℝ) :
    ∀ k < 2 * m, ∀ (i : Fin n) (t : ℝ), t ∈ Icc (x i.castSucc) (x i.succ) →
      HasDerivWithinAt (fun z => iteratedDerivWithin k f (interval x) z - polyJet k (p i) z)
        (iteratedDerivWithin (k + 1) f (interval x) t - polyJet (k + 1) (p i) t)
        (Icc (x i.castSucc) (x i.succ)) t := by
  intro k hk i t ht
  have hab : x 0 < x (Fin.last n) := hx (show (0 : Fin (n + 1)) < Fin.last n from hn)
  have hsub : Icc (x i.castSucc) (x i.succ) ⊆ interval x :=
    Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
  have hf' : HasDerivWithinAt (iteratedDerivWithin k f (interval x))
      (iteratedDerivWithin (k + 1) f (interval x) t) (interval x) t := by
    rw [iteratedDerivWithin_succ]
    exact (hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk)
      (uniqueDiffOn_Icc hab) t (hsub ht)).hasDerivWithinAt
  have hp : HasDerivWithinAt (fun z => polyJet k (p i) z) (polyJet (k + 1) (p i) t)
      (Icc (x i.castSucc) (x i.succ)) t := by
    simpa only [polyJet, Function.iterate_succ_apply'] using
      (((Polynomial.derivative : Polynomial ℝ → Polynomial ℝ)^[k]) (p i)).hasDerivWithinAt t
        (Icc (x i.castSucc) (x i.succ))
  exact (hf'.mono hsub).sub hp

/-- Closed pieces agree on overlaps for every jet order required to match at knots. -/
private theorem typeII_polyJet_eqOn_overlap {m n : ℕ} {x : Fin (n + 1) → ℝ}
    {f : ℝ → ℝ} {p : Fin n → Polynomial ℝ}
    (hx : StrictMono x) (hp : IsTypeIIInterpolant m x f p)
    {k : ℕ} (hk : k ≤ 2 * m - 2)
    {i j : Fin n} {t : ℝ}
    (hi : t ∈ Set.Icc (x i.castSucc) (x i.succ))
    (hj : t ∈ Set.Icc (x j.castSucc) (x j.succ)) :
    polyJet k (p i) t = polyJet k (p j) t := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi (le_of_not_ge hij)).symm
  rcases eq_or_lt_of_le hij with rfl | hij
  · rfl
  have hindex : i.succ ≤ j.castSucc := by
    change i.val + 1 ≤ j.val
    exact Nat.succ_le_of_lt hij
  have hback : j.castSucc ≤ i.succ :=
    hx.le_iff_le.mp (hj.1.trans hi.2)
  have hsame := le_antisymm hindex hback
  have hval : i.val + 1 = j.val := congrArg Fin.val hsame
  have ht : t = x i.succ :=
    le_antisymm hi.2 (le_trans (hx.monotone hindex) hj.1)
  rw [ht]
  exact hp.2.2.1 i j hval k hk

/-- In the range m ≥ 2, matching covers all jets through order m. -/
private theorem typeII_polyJet_eqOn_overlap_of_le_m {m n : ℕ} {x : Fin (n + 1) → ℝ}
    {f : ℝ → ℝ} {p : Fin n → Polynomial ℝ}
    (hm : 2 ≤ m) (hx : StrictMono x) (hp : IsTypeIIInterpolant m x f p)
    {k : ℕ} (hk : k ≤ m)
    {i j : Fin n} {t : ℝ}
    (hi : t ∈ Set.Icc (x i.castSucc) (x i.succ))
    (hj : t ∈ Set.Icc (x j.castSucc) (x j.succ)) :
    polyJet k (p i) t = polyJet k (p j) t :=
  typeII_polyJet_eqOn_overlap hx hp (by omega) hi hj

private theorem spline_mesh_cover {n : ℕ} (hn : 0 < n) (x : Fin (n+1) → ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (x 0) (x (Fin.last n))) :
    ∃ i : Fin n, t ∈ Set.Icc (x i.castSucc) (x i.succ) := by
  by_contra none
  have hnext (i : Fin n) (hi : x i.castSucc ≤ t) : x i.succ < t :=
    lt_of_not_ge fun h => none ⟨i, hi, h⟩
  have hleft : ∀ (k : ℕ) (hk : k < n+1), x ⟨k,hk⟩ ≤ t := by
    intro k
    induction k with
    | zero => exact fun _ => ht.1
    | succ k ih =>
      intro hk
      exact (hnext ⟨k, by omega⟩ (ih (by omega))).le
  have last : (⟨n-1, by omega⟩ : Fin n).succ = Fin.last n :=
    Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
  have h := hnext ⟨n-1, by omega⟩ (hleft (n-1) (by omega))
  rw [last] at h
  exact (not_lt.mpr ht.2) h

private theorem spline_mesh_zeros {n : ℕ} (hn : 0 < n) (x : Fin (n+1) → ℝ)
    {h : ℝ} (hg : ∀ i : Fin n, x i.succ - x i.castSucc ≤ h)
    (F : ℝ → ℝ) (hz : ∀ i : Fin (n+1), F (x i) = 0)
    (t : ℝ) (ht : t ∈ Set.Icc (x 0) (x (Fin.last n)))
    (hx : StrictMono x) :
    ∃ y ∈ Set.Icc (x 0) (x (Fin.last n)), F y = 0 ∧ |t-y| ≤ h := by
  obtain ⟨i, hl, hu⟩ := spline_mesh_cover hn x ht
  refine ⟨x i.castSucc, ⟨hx.monotone (Fin.zero_le _), hx.monotone (Fin.le_last _)⟩, hz _, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  exact by linarith [hg i]

private theorem spline_mesh_deriv {n : ℕ} (hn : 0 < n) (x : Fin (n+1) → ℝ)
    {F : ℝ → ℝ} {z d : ℝ}
    (hp : ∀ i : Fin n, z ∈ Set.Icc (x i.castSucc) (x i.succ) →
      HasDerivWithinAt F d (Set.Icc (x i.castSucc) (x i.succ)) z) :
    HasDerivWithinAt F d (Set.Icc (x 0) (x (Fin.last n))) z := by
  have outside (s : Set ℝ) (hs : IsClosed s) (hz : z ∉ s) :
      HasDerivWithinAt F d s z := by
    rw [hasDerivWithinAt_iff_tendsto_slope' hz,
      notMem_closure_iff_nhdsWithin_eq_bot.mp (by rwa [hs.closure_eq])]
    exact Filter.tendsto_bot
  let I (i : Fin n) := Set.Icc (x i.castSucc) (x i.succ)
  have hpiece (i : Fin n) : HasDerivWithinAt F d (I i) z := by
    by_cases h : z ∈ I i
    · exact hp i h
    · exact outside _ isClosed_Icc h
  have hfin (s : Finset (Fin n)) : HasDerivWithinAt F d (⋃ i ∈ (s : Set (Fin n)), I i) z := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.coe_empty, Set.biUnion_empty]
      exact outside _ isClosed_empty (Set.notMem_empty _)
    | @insert i s _ ih =>
      rw [Finset.coe_insert, Set.biUnion_insert]
      exact (hpiece i).union ih
  apply (hfin Finset.univ).mono
  intro t ht
  obtain ⟨i, hi⟩ := spline_mesh_cover hn x ht
  exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, hi⟩

private theorem spline_glue_jets {m n : ℕ} (hn : 0 < n) (x : Fin (n+1) → ℝ)
    (J : ℕ → Fin n → ℝ → ℝ)
    (hglue : ∀ k ≤ m, ∀ i j : Fin n, ∀ t ∈ Set.Icc (x i.castSucc) (x i.succ),
      t ∈ Set.Icc (x j.castSucc) (x j.succ) → J k i t = J k j t)
    (hd : ∀ k < m, ∀ i : Fin n, ∀ t ∈ Set.Icc (x i.castSucc) (x i.succ),
      HasDerivWithinAt (J k i) (J (k+1) i t) (Set.Icc (x i.castSucc) (x i.succ)) t) :
    ∃ E : ℕ → ℝ → ℝ,
      (∀ k ≤ m, ∀ i : Fin n, ∀ t ∈ Set.Icc (x i.castSucc) (x i.succ), E k t = J k i t) ∧
      (∀ k < m, ContinuousOn (E k) (Set.Icc (x 0) (x (Fin.last n)))) ∧
      (∀ k < m, ∀ t ∈ Set.Ioo (x 0) (x (Fin.last n)), HasDerivAt (E k) (E (k+1) t) t) := by
  classical
  let E (k : ℕ) (t : ℝ) := if h : ∃ i : Fin n, t ∈ Set.Icc (x i.castSucc) (x i.succ)
    then J k h.choose t else 0
  have eqn (k : ℕ) (hk : k ≤ m) (i : Fin n) (t : ℝ)
      (ht : t ∈ Set.Icc (x i.castSucc) (x i.succ)) : E k t = J k i t := by
    have h : ∃ j : Fin n, t ∈ Set.Icc (x j.castSucc) (x j.succ) := ⟨i,ht⟩
    dsimp only [E]
    rw [dif_pos h]
    exact hglue k hk _ _ t h.choose_spec ht
  have der (k : ℕ) (hk : k < m) (t : ℝ) :
      HasDerivWithinAt (E k) (E (k+1) t) (Set.Icc (x 0) (x (Fin.last n))) t := by
    apply spline_mesh_deriv hn x
    intro i hi
    rw [eqn (k+1) hk i t hi]
    exact (hd k hk i t hi).congr_of_mem (eqn k hk.le i) hi
  exact ⟨E, eqn, fun k hk t _ => (der k hk t).continuousWithinAt,
    fun k hk t ht => (der k hk t).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

private theorem spline_error_jets (m : ℕ) (hm : 2 ≤ m)
    (n : ℕ) (hn : 0 < n) (x : Fin (n+1) → ℝ) (hx : StrictMono x)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ (2*m) f (interval x))
    (p : Fin n → Polynomial ℝ) (hp : IsTypeIIInterpolant m x f p) :
    ∃ E : ℕ → ℝ → ℝ,
      (∀ k ≤ m, ∀ i : Fin n, ∀ t ∈ Set.Icc (x i.castSucc) (x i.succ),
        E k t = iteratedDerivWithin k f (interval x) t - polyJet k (p i) t) ∧
      (∀ k < m, ContinuousOn (E k) (interval x)) ∧
      (∀ k < m, ∀ t ∈ Set.Ioo (x 0) (x (Fin.last n)), HasDerivAt (E k) (E (k+1) t) t) := by
  apply spline_glue_jets (m := m) hn x
    (fun k i t => iteratedDerivWithin k f (interval x) t - polyJet k (p i) t)
  · intro k hk i j t hi hj
    exact congrArg (fun y => iteratedDerivWithin k f (interval x) t - y)
      (typeII_polyJet_eqOn_overlap_of_le_m hm hx hp hk hi hj)
  · intro k hk
    exact mo342881_piece_deriv m n hn x hx f hf p k (by omega)
/-- A zero within distance `h` of every point of a closed interval gives the analogous
bound `3^r * h` for the rth jet, when the even jets vanish at both endpoints. -/
private theorem mo342881_rolle_cover (F : ℕ → ℝ → ℝ) (a b h : ℝ) (r : ℕ)
    (hab : a < b) (hh : 0 < h)
    (hc : ∀ k ≤ r, ContinuousOn (F k) (Icc a b))
    (hd : ∀ k < r, ∀ x ∈ Ioo a b, HasDerivAt (F k) (F (k + 1) x) x)
    (he : ∀ k ≤ r, Even k → F k a = 0 ∧ F k b = 0)
    (hzero : ∀ t ∈ Icc a b, ∃ z ∈ Icc a b, F 0 z = 0 ∧ |z - t| ≤ h) :
    ∀ t ∈ Icc a b, ∃ z ∈ Icc a b, F r z = 0 ∧ |z - t| ≤ (3 : ℝ)^r * h := by
  have cover : ∀ k ≤ r, ∀ t ∈ Icc a b,
      ∃ z ∈ Icc a b, F k z = 0 ∧ |z - t| ≤ (3 : ℝ)^k * h := by
    intro k
    induction k with
    | zero => simpa using fun (_ : 0 ≤ r) => hzero
    | succ k ih =>
      intro hk t ht
      let D := (3 : ℝ)^k * h
      have hD : 0 < D := mul_pos (pow_pos (by norm_num) _) hh
      have hkr : k < r := by omega
      have hbound : (3 : ℝ)^(k + 1) * h = 3 * D := by
        dsimp [D]
        rw [pow_succ]
        ring
      rw [hbound]
      change a ≤ t ∧ t ≤ b at ht
      have make_zero (l u : ℝ) (hl : a ≤ l) (hu : u ≤ b) (hlu : l < u)
          (hl0 : F k l = 0) (hu0 : F k u = 0)
          (hldist : t - 3 * D ≤ l) (hudist : u ≤ t + 3 * D) :
          ∃ z ∈ Icc a b, F (k + 1) z = 0 ∧ |z - t| ≤ 3 * D := by
        obtain ⟨z, hz, hz0⟩ := exists_hasDerivAt_eq_zero hlu
          ((hc k hkr.le).mono (Icc_subset_Icc hl hu)) (hl0.trans hu0.symm)
          (fun x hx => hd k hkr x ((Ioo_subset_Ioo hl hu) hx))
        exact ⟨z, ⟨hl.trans hz.1.le, hz.2.le.trans hu⟩, hz0,
          abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
      have left_zero (hleft : a ≤ t - 2 * D) :
          ∃ l ∈ Icc a b, F k l = 0 ∧ t - 3 * D ≤ l ∧ l < t := by
        obtain ⟨l, hl, hl0, hdist⟩ := ih hkr.le (t - 2 * D)
          ⟨hleft, by linarith [ht.2]⟩
        change |l - (t - 2 * D)| ≤ D at hdist
        exact ⟨l, hl, hl0, by linarith [(abs_le.mp hdist).1],
          by linarith [(abs_le.mp hdist).2]⟩
      have right_zero (hright : t + 2 * D ≤ b) :
          ∃ u ∈ Icc a b, F k u = 0 ∧ u ≤ t + 3 * D ∧ t < u := by
        obtain ⟨u, hu, hu0, hdist⟩ := ih hkr.le (t + 2 * D)
          ⟨by linarith [ht.1], hright⟩
        change |u - (t + 2 * D)| ≤ D at hdist
        exact ⟨u, hu, hu0, by linarith [(abs_le.mp hdist).2],
          by linarith [(abs_le.mp hdist).1]⟩
      rcases Nat.even_or_odd k with hEven | hOdd
      · obtain ⟨ha0, hb0⟩ := he k hkr.le hEven
        have hL : ∃ l ∈ Icc a b, F k l = 0 ∧ t - 3 * D ≤ l ∧
            l ≤ t ∧ (l < t ∨ l = a) := by
          by_cases hl : a ≤ t - 2 * D
          · obtain ⟨l, hlab, hl0, hld, hlt⟩ := left_zero hl
            exact ⟨l, hlab, hl0, hld, hlt.le, Or.inl hlt⟩
          · exact ⟨a, ⟨le_rfl, hab.le⟩, ha0, by linarith, ht.1, Or.inr rfl⟩
        have hU : ∃ u ∈ Icc a b, F k u = 0 ∧ u ≤ t + 3 * D ∧
            t ≤ u ∧ (t < u ∨ u = b) := by
          by_cases hu : t + 2 * D ≤ b
          · obtain ⟨u, huab, hu0, hud, htu⟩ := right_zero hu
            exact ⟨u, huab, hu0, hud, htu.le, Or.inl htu⟩
          · exact ⟨b, ⟨hab.le, le_rfl⟩, hb0, by linarith, ht.2, Or.inr rfl⟩
        obtain ⟨l, hl, hl0, hld, hlt, hlcase⟩ := hL
        obtain ⟨u, hu, hu0, hud, htu, hucase⟩ := hU
        have hlu : l < u := by
          rcases hlcase with hl' | rfl
          · exact hl'.trans_le htu
          rcases hucase with hu' | rfl
          · exact hlt.trans_lt hu'
          · exact hab
        exact make_zero l u hl.1 hu.2 hlu hl0 hu0 hld hud
      · have hNextEven : Even (k + 1) := by
          obtain ⟨j, hj⟩ := hOdd
          exact ⟨j + 1, by omega⟩
        obtain ⟨ha0, hb0⟩ := he (k + 1) hk hNextEven
        by_cases hl : a ≤ t - 2 * D
        · by_cases hu : t + 2 * D ≤ b
          · obtain ⟨l, hlab, hl0, hld, hlt⟩ := left_zero hl
            obtain ⟨u, huab, hu0, hud, htu⟩ := right_zero hu
            exact make_zero l u hlab.1 huab.2 (hlt.trans htu) hl0 hu0 hld hud
          · exact ⟨b, ⟨hab.le, le_rfl⟩, hb0, abs_le.mpr ⟨by linarith [ht.2], by linarith⟩⟩
        · exact ⟨a, ⟨le_rfl, hab.le⟩, ha0, abs_le.mpr ⟨by linarith, by linarith [ht.1]⟩⟩
  exact cover r le_rfl

/-- A derivative bound on an open interval gives the same Lipschitz bound
up to its endpoints when the function is continuous there. -/
private theorem abs_sub_le_of_deriv_bound {f : ℝ → ℝ} {a b D u v : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (hbound : ∀ w ∈ Ioo a b, |deriv f w| ≤ D)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    |f v - f u| ≤ |v - u| * D := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm (f v) (f u), abs_sub_comm v u]
    exact this hv hu (le_of_not_ge huv)
  rcases eq_or_lt_of_le huv with rfl | huv
  · simp
  have hc : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
  have hi : Ioo u v ⊆ Ioo a b := Ioo_subset_Ioo hu.1 hv.2
  obtain ⟨w, hw, hs⟩ := exists_deriv_eq_slope f huv (hcont.mono hc) (hdiff.mono hi)
  have hb := hbound w (hi hw)
  rw [hs, abs_div, abs_of_pos (sub_pos.mpr huv)] at hb
  rw [abs_of_pos (sub_pos.mpr huv), mul_comm]
  exact (div_le_iff₀ (sub_pos.mpr huv)).mp hb

/-- A nearby zero and a derivative bound control the value at a point of a
closed interval, including at either endpoint. -/
private theorem abs_le_of_near_zero {f : ℝ → ℝ} {a b D u v R : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (hbound : ∀ w ∈ Ioo a b, |deriv f w| ≤ D) (hD : 0 ≤ D)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (hzero : f u = 0)
    (hnear : |v - u| ≤ R) :
    |f v| ≤ R * D := by
  have hb := abs_sub_le_of_deriv_bound hcont hdiff hbound hu hv
  rw [hzero, sub_zero] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hnear hD)

private theorem abs_le_of_near_zero_within {F F' : ℝ → ℝ} {a b D u v R : ℝ}
    (hderiv : ∀ w ∈ Icc a b, HasDerivWithinAt F (F' w) (Icc a b) w)
    (hbound : ∀ w ∈ Ioo a b, |F' w| ≤ D) (hD : 0 ≤ D)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (hzero : F u = 0)
    (hnear : |v - u| ≤ R) :
    |F v| ≤ R * D := by
  have hAt : ∀ w ∈ Ioo a b, HasDerivAt F (F' w) w := by
    intro w hw
    exact (hderiv w (mem_Icc_of_Ioo hw)).hasDerivAt (Icc_mem_nhds hw.1 hw.2)
  apply abs_le_of_near_zero
    (fun w hw => (hderiv w hw).continuousWithinAt)
    (fun w hw => (hAt w hw).differentiableAt.differentiableWithinAt) _ hD hu hv hzero hnear
  intro w hw
  rw [(hAt w hw).deriv]
  exact hbound w hw

private theorem exists_derivative_zero_of_endpoint_zeros {F F' : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hderiv : ∀ w ∈ Icc a b, HasDerivWithinAt F (F' w) (Icc a b) w)
    (ha : F a = 0) (hb : F b = 0) :
    ∃ u ∈ Ioo a b, F' u = 0 := by
  have hAt : ∀ w ∈ Ioo a b, HasDerivAt F (F' w) w := by
    intro w hw
    exact (hderiv w (mem_Icc_of_Ioo hw)).hasDerivAt (Icc_mem_nhds hw.1 hw.2)
  obtain ⟨u, hu, hz⟩ := exists_deriv_eq_slope F hab
    (fun w hw => (hderiv w hw).continuousWithinAt)
    (fun w hw => (hAt w hw).differentiableAt.differentiableWithinAt)
  refine ⟨u, hu, ?_⟩
  simpa only [(hAt u hu).deriv, hb, ha, sub_self, zero_div] using hz

/-- At m = 1, the first-derivative error has constant C = 1 in the highest-order bound. -/
private theorem typeII_order_one_bound {n : ℕ} (hn : 0 < n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * (1 : ℕ)) f (interval x))
    {p : Fin n → Polynomial ℝ} (hp : IsTypeIIInterpolant 1 x f p)
    {h : ℝ} (hmesh : ∀ i : Fin n, x i.succ - x i.castSucc ≤ h)
    {B : ℝ} (hB : 0 ≤ B)
    (hBTop : ∀ t ∈ interval x, |iteratedDerivWithin 2 f (interval x) t| ≤ B)
    {i : Fin n} {t : ℝ} (ht : t ∈ Icc (x i.castSucc) (x i.succ)) :
    |iteratedDerivWithin 1 f (interval x) t - polyJet 1 (p i) t| ≤ h * B := by
  let a := x i.castSucc
  let b := x i.succ
  let E (k : ℕ) (z : ℝ) := iteratedDerivWithin k f (interval x) z - polyJet k (p i) z
  have hab : a < b := hx i.castSucc_lt_succ
  have hderiv (k : ℕ) (hk : k < 2) (z : ℝ) (hz : z ∈ Icc a b) :
      HasDerivWithinAt (E k) (E (k + 1) z) (Icc a b) z :=
    mo342881_piece_deriv 1 n hn x hx f hf p k hk i z hz
  have hstart : E 0 a = 0 := by
    simpa only [E, a, iteratedDerivWithin_zero, polyJet, Function.iterate_zero_apply, sub_eq_zero] using
      (hp.2.1 i).1.symm
  have hend : E 0 b = 0 := by
    simpa only [E, b, iteratedDerivWithin_zero, polyJet, Function.iterate_zero_apply, sub_eq_zero] using
      (hp.2.1 i).2.symm
  obtain ⟨u, hu, hzero⟩ := exists_derivative_zero_of_endpoint_zeros hab
    (hderiv 0 (by decide)) hstart hend
  have hsub : Icc a b ⊆ interval x :=
    Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
  have hpoly (w : ℝ) : polyJet 2 (p i) w = 0 := by
    have hdegree : (p i).natDegree < 2 := by have := hp.1 i; omega
    simp [polyJet, Polynomial.iterate_derivative_eq_zero hdegree]
  have hbound (w : ℝ) (hw : w ∈ Ioo a b) : |E (1 + 1) w| ≤ B := by
    change |iteratedDerivWithin 2 f (interval x) w - polyJet 2 (p i) w| ≤ B
    rw [hpoly, sub_zero]
    exact hBTop w (hsub (mem_Icc_of_Ioo hw))
  have hnear : |t - u| ≤ h := by
    have ht' : t ∈ Icc a b := ht
    have habh : b - a ≤ h := hmesh i
    exact abs_le.mpr ⟨by linarith [ht'.1, hu.2], by linarith [ht'.2, hu.1]⟩
  change |E 1 t| ≤ h * B
  exact abs_le_of_near_zero_within (hderiv 1 (by decide)) hbound hB (mem_Icc_of_Ioo hu) ht hzero hnear

/-- At order zero, each piece has its own interpolation zero at its left endpoint. -/
private theorem typeII_order_zero_transfer {m n : ℕ} (hm : 1 ≤ m) (hn : 0 < n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * m) f (interval x))
    {p : Fin n → Polynomial ℝ} (hp : IsTypeIIInterpolant m x f p)
    {h : ℝ} (hmesh : ∀ i : Fin n, x i.succ - x i.castSucc ≤ h)
    {D : ℝ} (hD : 0 ≤ D)
    (hbound : ∀ (i : Fin n) (w : ℝ), w ∈ Icc (x i.castSucc) (x i.succ) →
      |iteratedDerivWithin 1 f (interval x) w - polyJet 1 (p i) w| ≤ D)
    {i : Fin n} {t : ℝ} (ht : t ∈ Icc (x i.castSucc) (x i.succ)) :
    |iteratedDerivWithin 0 f (interval x) t - polyJet 0 (p i) t| ≤ h * D := by
  let a := x i.castSucc
  let b := x i.succ
  let E (k : ℕ) (z : ℝ) := iteratedDerivWithin k f (interval x) z - polyJet k (p i) z
  have hab : a < b := hx i.castSucc_lt_succ
  have hderiv (z : ℝ) (hz : z ∈ Icc a b) :
      HasDerivWithinAt (E 0) (E 1 z) (Icc a b) z :=
    mo342881_piece_deriv m n hn x hx f hf p 0 (by omega) i z hz
  have hstart : E 0 a = 0 := by
    simpa only [E, a, iteratedDerivWithin_zero, polyJet, Function.iterate_zero_apply, sub_eq_zero] using
      (hp.2.1 i).1.symm
  have ht' : t ∈ Icc a b := ht
  have hnear : |t - a| ≤ h := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht'.1)]
    exact (sub_le_sub_right ht'.2 a).trans (hmesh i)
  change |E 0 t| ≤ h * D
  exact abs_le_of_near_zero_within hderiv (fun w hw => hbound i w (mem_Icc_of_Ioo hw)) hD
    (left_mem_Icc.mpr hab.le) ht hstart hnear

private theorem transfer_error_bound (m : ℕ) (hm : 1 ≤ m) (r : ℕ) (hr : r < m)
    (n : ℕ) (hn : 0 < n) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ (2 * m) f (interval x))
    (p : Fin n → Polynomial ℝ) (hp : IsTypeIIInterpolant m x f p)
    (h : ℝ) (hh : 0 < h) (mesh : ∀ i : Fin n, x i.succ - x i.castSucc ≤ h)
    (D : ℝ) (hD : 0 ≤ D)
    (bound : ∀ i : Fin n, ∀ t ∈ Icc (x i.castSucc) (x i.succ),
      |iteratedDerivWithin (r + 1) f (interval x) t - polyJet (r + 1) (p i) t| ≤ D)
    (i : Fin n) (t : ℝ) (ht : t ∈ Icc (x i.castSucc) (x i.succ)) :
    |iteratedDerivWithin r f (interval x) t - polyJet r (p i) t| ≤
      (3 : ℝ) ^ r * h * D := by
  have sub : ∀ j : Fin n, Icc (x j.castSucc) (x j.succ) ⊆ interval x :=
    fun _ => Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
  by_cases hm₂ : 2 ≤ m
  · obtain ⟨E, piece, cont, jetDeriv⟩ := spline_error_jets m hm₂ n hn x hx f hf p hp
    let first : Fin n := ⟨0, hn⟩
    let last : Fin n := ⟨n - 1, by omega⟩
    have hfirst : first.castSucc = 0 := Fin.ext rfl
    have hlast : last.succ = Fin.last n := Fin.ext (by simp [last]; omega)
    have hlocal (j : Fin n) : x j.castSucc ≤ x j.succ :=
      hx.monotone j.castSucc_lt_succ.le
    have hab : x 0 < x (Fin.last n) := hx (show (0 : Fin (n + 1)) < Fin.last n from hn)
    have hend (k : ℕ) (hk : k ≤ r) (he : Even k) :
        E k (x 0) = 0 ∧ E k (x (Fin.last n)) = 0 := by
      obtain ⟨d, hd⟩ := he
      have hkd : k = 2 * d := by omega
      have hdlt : d < m := by omega
      have hleft :
          E k (x first.castSucc) = iteratedDerivWithin k f (interval x) (x first.castSucc)
            - polyJet k (p first) (x first.castSucc) :=
        piece k (by omega) first _ ⟨le_rfl, hlocal first⟩
      have hright :
          E k (x last.succ) = iteratedDerivWithin k f (interval x) (x last.succ)
            - polyJet k (p last) (x last.succ) :=
        piece k (by omega) last _ ⟨hlocal last, le_rfl⟩
      rw [hfirst] at hleft
      rw [hlast] at hright
      rw [hkd, (hp.2.2.2 first d hdlt).1 rfl, sub_self] at hleft
      rw [hkd, (hp.2.2.2 last d hdlt).2 (by dsimp [last]; omega), sub_self] at hright
      rw [← hkd] at hleft hright
      exact ⟨hleft, hright⟩
    have knotZeros : ∀ j : Fin (n + 1), E 0 (x j) = 0 := by
      intro j
      refine Fin.lastCases ?_ (fun l => ?_) j
      · exact (hend 0 (Nat.zero_le _) (by decide)).2
      · rw [piece 0 (Nat.zero_le _) l _ ⟨le_rfl, hlocal l⟩]
        simp [iteratedDerivWithin_zero, polyJet, (hp.2.1 l).1]
    have baseCover : ∀ z ∈ interval x, ∃ w ∈ interval x, E 0 w = 0 ∧ |w - z| ≤ h := by
      intro z hz
      obtain ⟨w, hw, hw0, hdist⟩ := spline_mesh_zeros hn x mesh (E 0) knotZeros z hz hx
      exact ⟨w, hw, hw0, by rwa [abs_sub_comm]⟩
    obtain ⟨z, hz, hz0, hdist⟩ := mo342881_rolle_cover E (x 0) (x (Fin.last n)) h r
      hab hh (fun k hk => cont k (hk.trans_lt hr))
      (fun k hk => jetDeriv k (hk.trans hr)) hend baseCover t (sub i ht)
    have hderBound : ∀ u ∈ Ioo (x 0) (x (Fin.last n)), |deriv (E r) u| ≤ D := by
      intro u hu
      obtain ⟨j, hj⟩ := spline_mesh_cover hn x (Ioo_subset_Icc_self hu)
      rw [(jetDeriv r hr u hu).deriv, piece (r + 1) hr j u hj]
      exact bound j u hj
    rw [← piece r hr.le i t ht]
    exact abs_le_of_near_zero (cont r hr) (fun u hu => (jetDeriv r hr u hu).differentiableAt.differentiableWithinAt)
      hderBound hD hz (sub i ht) hz0 (by rwa [abs_sub_comm])
  · have hm₁ : m = 1 := by omega
    have hr₀ : r = 0 := by omega
    subst m
    subst r
    simpa using typeII_order_zero_transfer hm hn hx hf hp mesh hD bound ht

end Lidstone

/-!
## Error jets on a closed mesh
-/

namespace Lidstone
open OMA.S_mo_342881 Set

/-- A finite mesh and an array of jets, with the last two orders kept piecewise. -/
structure Chain (m n : ℕ) (x : Fin (n + 1) → ℝ) (E : ℕ → Fin n → ℝ → ℝ) : Prop where
  mono : StrictMono x
  pos : 0 < n
  deriv : ∀ k < 2 * m, ∀ i : Fin n, ∀ t ∈ Icc (x i.castSucc) (x i.succ),
    HasDerivWithinAt (E k i) (E (k+1) i t) (Icc (x i.castSucc) (x i.succ)) t
  cont : ∀ k ≤ 2 * m, ∀ i : Fin n, ContinuousOn (E k i) (Icc (x i.castSucc) (x i.succ))
  zero : ∀ i : Fin n, E 0 i (x i.castSucc) = 0 ∧ E 0 i (x i.succ) = 0
  matchAt : ∀ k ≤ 2*m-2, ∀ i j : Fin n, i.val + 1 = j.val →
    E k i (x i.succ) = E k j (x j.castSucc)
  boundary : ∀ k < 2*m, Even k → ∀ i : Fin n,
    (i.val = 0 → E k i (x i.castSucc) = 0) ∧ (i.val+1 = n → E k i (x i.succ) = 0)

theorem error_chain {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (2 * m) f (interval x)) {p : Fin n → Polynomial ℝ}
    (hp : IsTypeIIInterpolant m x f p) :
    Chain m n x (fun k i t => iteratedDerivWithin k f (interval x) t - polyJet k (p i) t) := by
  refine ⟨hx, hn, mo342881_piece_deriv m n hn x hx f hf p, ?_, ?_, ?_, ?_⟩
  · intro k hk i
    have hab : x 0 < x (Fin.last n) := hx (show (0 : Fin (n+1)) < Fin.last n from hn)
    have hs : Icc (x i.castSucc) (x i.succ) ⊆ interval x :=
      Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
    apply ContinuousOn.sub ((hf.continuousOn_iteratedDerivWithin
      (by exact_mod_cast hk) (uniqueDiffOn_Icc hab)).mono hs)
    exact (((Polynomial.derivative : Polynomial ℝ → Polynomial ℝ)^[k]) (p i)).continuous.continuousOn
  · intro i
    simp [polyJet, (hp.2.1 i).1, (hp.2.1 i).2]
  · intro k hk i j hij
    have he : j.castSucc = i.succ := Fin.ext hij.symm
    rw [he, hp.2.2.1 i j hij k hk]
  · intro k hk he i
    obtain ⟨d, hd⟩ := he
    have hkd : k = 2*d := by omega
    have hx' := hp.2.2.2 i d (by omega)
    rw [hkd]
    constructor
    · intro hi
      rw [show i.castSucc = 0 from Fin.ext hi, hx'.1 hi, sub_self]
    · intro hi
      rw [show i.succ = Fin.last n from Fin.ext hi, hx'.2 hi, sub_self]

theorem error_chain_top {m n : ℕ} (hm : 0 < m)
    {x : Fin (n+1) → ℝ} {f : ℝ → ℝ} {p : Fin n → Polynomial ℝ}
    (hp : IsTypeIIInterpolant m x f p) {B : ℝ}
    (hB : ∀ t ∈ interval x, |iteratedDerivWithin (2 * m) f (interval x) t| ≤ B)
    (hx : StrictMono x) (i : Fin n) (t : ℝ) (ht : t ∈ Icc (x i.castSucc) (x i.succ)) :
    |iteratedDerivWithin (2 * m) f (interval x) t - polyJet (2 * m) (p i) t| ≤ B := by
  have hd : (p i).natDegree < 2*m := by have := hp.1 i; omega
  have hs : Icc (x i.castSucc) (x i.succ) ⊆ interval x :=
    Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
  simpa only [polyJet, Polynomial.iterate_derivative_eq_zero hd, Polynomial.eval_zero, sub_zero]
    using hB t (hs ht)

end Lidstone

/-!
## Taylor translation on finite configurations

A configuration of q positions in 0,...,d is encoded by the number a i
strictly below i. The height is its excess over the smallest possible
count. A single step raises one height by one. The sum of the heights
is the number of steps from the lowest configuration.
-/

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

/-! A particle configuration is given by its prefix counts. -/

structure Path (d q : ℕ) where
  a : ℕ → ℕ
  start : a 0 = 0
  stop : ∀ i, d < i → a i = q
  step : ∀ i, a i ≤ a (i+1) ∧ a (i+1) ≤ a i + 1

namespace Path

variable {d q : ℕ}

theorem eq_of_a {X Y : Path d q} (h : ∀ i ≤ d, X.a i = Y.a i) : X = Y := by
  have e : X.a = Y.a := by
    funext i
    rcases le_or_gt i d with hi|hi
    · exact h i hi
    · rw [X.stop _ hi, Y.stop _ hi]
  cases X
  cases Y
  congr

theorem mono (X : Path d q) : Monotone X.a :=
  monotone_nat_of_le_succ fun i => (X.step i).1

theorem lim (X : Path d q) (i : ℕ) : X.a i ≤ q := by
  have e := X.stop (i + d + 1) (by omega)
  exact (X.mono (show i ≤ i+d+1 by omega)).trans_eq e

theorem span (X : Path d q) {i j : ℕ} (h : i ≤ j) : X.a j + i ≤ X.a i + j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => have := X.step j; omega

theorem cap (X : Path d q) (i : ℕ) : X.a i ≤ i := by
  have := X.span (Nat.zero_le i)
  have := X.start
  omega

theorem room (X : Path d q) : q ≤ d + 1 := by
  simpa only [X.stop _ (Nat.lt_succ_self d)] using X.cap (d+1)

theorem floor_le (X : Path d q) (i : ℕ) (hi : i ≤ d+1) :
    i - (d+1-q) ≤ X.a i := by
  have := X.span hi
  have := X.stop (d+1) (by omega)
  omega

instance : Finite (Path d q) := by
  apply Finite.of_injective (fun X : Path d q => fun i : Fin (d+1) =>
    (⟨X.a i, Nat.lt_succ_of_le (X.lim i)⟩ : Fin (q+1)))
  intro X Y h
  apply eq_of_a
  intro i hi
  exact congrArg Fin.val (congrFun h ⟨i, Nat.lt_succ_of_le hi⟩)

noncomputable instance : Fintype (Path d q) := Fintype.ofFinite _

def low (h : q ≤ d+1) : Path d q where
  a i := min (i - (d+1-q)) q
  start := by simp
  stop i hi := by omega
  step i := by omega

def high (h : q ≤ d+1) : Path d q where
  a i := min i q
  start := by simp
  stop i hi := by omega
  step i := by omega

def ht (X : Path d q) (i : ℕ) := X.a i - (i - (d+1-q))

theorem ht_spec (X : Path d q) {i : ℕ} (hi : i ≤ d+1) :
    X.ht i + (i - (d+1-q)) = X.a i := Nat.sub_add_cancel (X.floor_le i hi)

theorem ht_end (X : Path d q) {i : ℕ} (hi : d < i) : X.ht i = 0 := by
  unfold ht
  rw [X.stop _ hi]
  have := X.room
  omega

theorem ht_start (X : Path d q) : X.ht 0 = 0 := by simp [ht, X.start]

def depth (X : Path d q) (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (d+1), (X.ht i - r)

def area (X : Path d q) := X.depth 0

theorem area_eq (X : Path d q) : X.area = ∑ i ∈ Finset.range (d+1), X.ht i := by
  simp only [area, depth, Nat.sub_zero]

theorem area_le (X : Path d q) : X.area ≤ (d+1) * q := by
  rw [area_eq]
  calc
    _ ≤ ∑ _i ∈ Finset.range (d+1), q :=
      Finset.sum_le_sum (fun i _ => (Nat.sub_le _ _).trans (X.lim i))
    _ = _ := by simp

end Path

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

namespace Path

variable {d q : ℕ}

def Below (X Y : Path d q) : Prop := ∀ i, X.a i ≤ Y.a i

theorem below_iff (X Y : Path d q) : X.Below Y ↔ ∀ i, X.ht i ≤ Y.ht i := by
  constructor
  · exact fun h i => Nat.sub_le_sub_right (h i) _
  · intro h i
    rcases le_or_gt i d with hi|hi
    · rw [← X.ht_spec (show i ≤ d+1 by omega), ← Y.ht_spec (show i ≤ d+1 by omega)]
      exact Nat.add_le_add_right (h i) _
    · rw [X.stop _ hi, Y.stop _ hi]

theorem low_below (h : q ≤ d+1) (X : Path d q) : (low h).Below X := by
  intro i
  rcases le_or_gt i d with hi|hi
  · exact (min_le_left _ _).trans (X.floor_le i (by omega))
  · rw [(low h).stop _ hi, X.stop _ hi]

theorem below_high (h : q ≤ d+1) (X : Path d q) : X.Below (high h) :=
  fun i => le_min (X.cap i) (X.lim i)

theorem area_mono {X Y : Path d q} (h : X.Below Y) : X.area ≤ Y.area := by
  rw [area_eq, area_eq]
  exact Finset.sum_le_sum fun i _ => (below_iff X Y).mp h i

theorem below_eq {X Y : Path d q} (h : X.Below Y) (hh : Y.area ≤ X.area) : X = Y := by
  apply eq_of_a
  intro i hi
  by_contra ne
  apply not_lt.mpr hh
  rw [area_eq, area_eq]
  apply Finset.sum_lt_sum (fun j _ => (below_iff X Y).mp h j)
  refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
  have := h i
  have := X.ht_spec (show i ≤ d+1 by omega)
  have := Y.ht_spec (show i ≤ d+1 by omega)
  omega

def Rise (X Y : Path d q) (k : ℕ) : Prop :=
  ∀ i, Y.a i = X.a i + if i = k then 1 else 0

theorem Rise.ht {X Y : Path d q} {k : ℕ} (h : X.Rise Y k) (hk : k ≤ d) (i : ℕ) :
    Y.ht i = X.ht i + if i = k then 1 else 0 := by
  by_cases e : i = k
  · subst i
    have := X.ht_spec (show k ≤ d+1 by omega)
    have := Y.ht_spec (show k ≤ d+1 by omega)
    have he := h k
    rw [if_pos rfl] at he ⊢
    omega
  · simp only [Path.ht, h i, if_neg e, add_zero]

theorem Rise.depth {X Y : Path d q} {k : ℕ} (h : X.Rise Y k) (hk : k ≤ d) (r : ℕ) :
    Y.depth r = X.depth r + if r ≤ X.ht k then 1 else 0 := by
  have eq (i : ℕ) : Y.ht i - r = (X.ht i - r) +
      (if i = k then (if r ≤ X.ht k then 1 else 0) else 0) := by
    rw [h.ht hk i]
    split_ifs with e e' <;> first | subst i; omega | omega
  simp only [Path.depth, eq, Finset.sum_add_distrib]
  simp [Finset.mem_range.mpr (show k < d+1 by omega)]

theorem Rise.area {X Y : Path d q} {k : ℕ} (h : X.Rise Y k) (hk : k ≤ d) :
    Y.area = X.area + 1 := by simpa [Path.area] using h.depth hk 0

theorem Rise.below {X Y : Path d q} {k : ℕ} (h : X.Rise Y k) : X.Below Y := by
  intro i
  rw [h i]
  omega

theorem can_rise (X : Path d q) {k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    (hl : X.a (k-1) = X.a k) (hr : X.a (k+1) = X.a k + 1) :
    ∃ Y, X.Rise Y k := by
  refine ⟨⟨fun i => X.a i + if i = k then 1 else 0, ?_, ?_, ?_⟩, fun i => rfl⟩
  · simp [X.start, show 0 ≠ k by omega]
  · intro i hi
    simp [X.stop i hi, show i ≠ k by omega]
  · intro i
    have := X.step i
    split_ifs with e f
    · omega
    · subst k
      omega
    · subst k
      simp at hl
      omega
    · omega

end Path

end Lidstone

/-!
### Filling a diagram one cell at a time

Among all deficient columns, choose one of least height. The second
minimization allows that column to be raised without violating either
adjacent slope constraint. This preserves all depth inequalities.
-/

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

namespace Path

variable {d q : ℕ}

theorem next_rise {X Y : Path d q} (h : X.area < Y.area) :
    ∃ (k : ℕ) (Z : Path d q), 1 ≤ k ∧ k ≤ d ∧ X.Rise Z k ∧ X.ht k < Y.ht k ∧
      ∀ i, X.ht i < Y.ht i → X.ht k ≤ X.ht i := by
  let D := (Finset.range (d+1)).filter fun i => X.a i < Y.a i
  have mem (i : ℕ) : i ∈ D ↔ X.a i < Y.a i := by
    simp only [D, Finset.mem_filter, Finset.mem_range]
    refine and_iff_right_of_imp ?_
    intro hi
    by_contra! he
    rw [X.stop _ he, Y.stop _ he] at hi
    exact lt_irrefl _ hi
  have ne : D.Nonempty := by
    by_contra hn
    apply not_le.mpr h
    apply area_mono
    exact fun i => le_of_not_gt fun hi => hn ⟨i, (mem i).mpr hi⟩
  obtain ⟨u, hu, hu'⟩ := Finset.exists_min_image D X.ht ne
  let F := D.filter fun i => X.ht i ≤ X.ht u
  have Fne : F.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hu, le_rfl⟩⟩
  obtain ⟨k, hk, hk'⟩ :=
    Finset.exists_min_image F (fun i => 2 * X.a i + d - i) Fne
  have hD := (Finset.mem_filter.mp hk).1
  have hmin (i : ℕ) (hi : X.a i < Y.a i) : X.ht k ≤ X.ht i :=
    (Finset.mem_filter.mp hk).2.trans (hu' i ((mem i).mpr hi))
  have hlt := (mem k).mp hD
  have hkd : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hD).1)
  have hk0 : 1 ≤ k := by
    by_contra! hh
    have : k = 0 := by omega
    rw [this, X.start, Y.start] at hlt
    exact lt_irrefl _ hlt
  have reach (i : ℕ) (hi : X.a i < Y.a i) (he : X.ht i ≤ X.ht k) :
      2 * X.a k + d - k ≤ 2 * X.a i + d - i :=
    hk' i (Finset.mem_filter.mpr ⟨(mem i).mpr hi, he.trans (Finset.mem_filter.mp hk).2⟩)
  have hl : X.a (k-1) = X.a k := by
    have h1 := X.step (k-1)
    have h2 := Y.step (k-1)
    rw [Nat.sub_add_cancel hk0] at h1 h2
    by_contra hn
    have he : X.ht (k-1) ≤ X.ht k := by unfold ht; omega
    have := reach (k-1) (by omega) he
    omega
  have hr : X.a (k+1) = X.a k + 1 := by
    have h1 := X.step k
    have h2 := Y.step k
    by_contra hn
    have he : X.ht (k+1) ≤ X.ht k := by unfold ht; omega
    have := reach (k+1) (by omega) he
    have hkd' : k < d := by
      by_contra! e
      have := X.stop (k+1) (by omega)
      have := Y.lim k
      omega
    omega
  obtain ⟨Z, hz⟩ := can_rise X hk0 hkd hl hr
  refine ⟨k, Z, hk0, hkd, hz, ?_, fun i hi => hmin i ?_⟩
  · have := X.ht_spec (show k ≤ d+1 by omega)
    have := Y.ht_spec (show k ≤ d+1 by omega)
    omega
  · unfold ht at hi
    omega

end Path

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

namespace Path

variable {d q : ℕ}

theorem fill_step {X Y Z : Path d q} {k : ℕ} (hk : k ≤ d)
    (h : X.Rise Z k) (hmin : ∀ i, X.ht i < Y.ht i → X.ht k ≤ X.ht i)
    (hlt : X.area < Y.area) (hd : ∀ r, X.depth r ≤ Y.depth r) :
    ∀ r, Z.depth r ≤ Y.depth r := by
  intro r
  rw [h.depth hk]
  split_ifs with he
  · have cap' : ∀ i, min (Y.ht i) r ≤ min (X.ht i) r := by
      intro i
      rcases lt_or_ge (X.ht i) (Y.ht i) with hi|hi
      · have := hmin i hi
        omega
      · omega
    have dec (V : Path d q) :
        V.area = V.depth r + ∑ i ∈ Finset.range (d+1), min (V.ht i) r := by
      rw [V.area_eq, depth, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      omega
    have := Finset.sum_le_sum (s := Finset.range (d+1)) (fun i _ => cap' i)
    rw [dec X, dec Y] at hlt
    omega
  · simpa using hd r

theorem fill {X Y : Path d q} (hd : ∀ r, X.depth r ≤ Y.depth r) :
    ∃ Z : Path d q, X.Below Z ∧ Z.area = Y.area ∧
      (∀ r, Z.depth r ≤ Y.depth r) ∧ (∀ i, Z.ht i ≤ max (X.ht i) (Y.ht i)) := by
  by_cases h : X.area < Y.area
  · obtain ⟨k, U, _, hk, hu, hu', hmin⟩ := next_rise h
    have hsize := hu.area hk
    obtain ⟨Z, hZ, he, hz, hz'⟩ := fill (fill_step hk hu hmin h hd)
    refine ⟨Z, fun i => (hu.below i).trans (hZ i), he, hz, fun i => ?_⟩
    have := hz' i
    rw [hu.ht hk] at this
    by_cases e : i = k
    · subst i
      simp at this
      omega
    · simpa [e] using this
  · exact ⟨X, fun _ => le_rfl, le_antisymm (hd 0) (le_of_not_gt h), hd,
      fun i => le_max_left _ _⟩
termination_by Y.area - X.area
decreasing_by omega

theorem below_add {X Y Z : Path d q} {k : ℕ} (h : X.Below Y)
    (hz : X.Rise Z k) (hlt : X.ht k < Y.ht k) : Z.Below Y := by
  intro i
  rw [hz i]
  split_ifs with e
  · subst i
    unfold ht at hlt
    omega
  · exact (Nat.add_zero _).le.trans (h i)

end Path

end Lidstone

/-!
### The reset at an interpolation knot

Moving a particle from 0 to d removes one from every internal count.
The least possible next profile is obtained by removing one layer.
The excess height of the comparison profile drops by one at every cut.
-/

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

namespace Path

variable {d q : ℕ}

def Cut (X Y : Path d q) : Prop := ∀ i, 1 ≤ i → i ≤ d → X.a i = Y.a i + 1

def Outer (X : Path d q) : Prop := X.a 1 = 0 ∧ X.a d + 1 = q

theorem Cut.outer {X Y : Path d q} (h : X.Cut Y) (hd : 1 ≤ d) : Y.Outer := by
  have := X.cap 1
  have := X.lim d
  have := Y.step d
  have := Y.stop (d+1) (by omega)
  have := h 1 le_rfl hd
  have := h d hd le_rfl
  exact ⟨by omega, by omega⟩

theorem Cut.unique {X Y Z : Path d q} (h : X.Cut Y) (g : X.Cut Z) : Y = Z := by
  apply eq_of_a
  intro i hi
  rcases i with _|i
  · rw [Y.start, Z.start]
  · exact Nat.add_right_cancel ((h _ (by omega) hi).symm.trans (g _ (by omega) hi))

theorem Cut.unique' {X Y Z : Path d q} (h : X.Cut Z) (g : Y.Cut Z) : X = Y := by
  apply eq_of_a
  intro i hi
  rcases i with _|i
  · rw [X.start, Y.start]
  · exact (h _ (by omega) hi).trans (g _ (by omega) hi).symm

theorem Outer.cuts {X : Path d q} (h : X.Outer) (hd : 1 ≤ d) : ∃ Y : Path d q, Y.Cut X := by
  obtain ⟨h1,h2⟩ := h
  refine ⟨⟨fun i => if 1 ≤ i ∧ i ≤ d then X.a i + 1 else X.a i, ?_, ?_, ?_⟩,
    fun i hi he => if_pos ⟨hi, he⟩⟩
  · simp [X.start]
  · intro i hi
    simp [not_le.mpr hi, X.stop _ hi]
  · intro i
    have := X.step i
    split_ifs with h g g
    · omega
    · have : i = d := by omega
      subst i
      rw [X.stop (d+1) (by omega)]
      omega
    · have : i = 0 := by omega
      subst i
      simpa [X.start, h1]
    · omega

/-- Removing one outer layer of the diagram. -/
def peel (X : Path d q) : Path d q where
  a i := if d < i then q else max (X.a i - 1) (i - (d+1-q))
  start := by simp [X.start]
  stop i hi := if_pos hi
  step i := by
    have := X.step i
    have := X.room
    have := X.lim i
    split_ifs <;> omega

theorem peel_ht (X : Path d q) (i : ℕ) : X.peel.ht i = X.ht i - 1 := by
  by_cases hi : d < i
  · rw [X.peel.ht_end hi, X.ht_end hi]
  · simp only [ht, peel, if_neg hi]
    omega

theorem peel_depth (X : Path d q) (r : ℕ) :
    X.peel.depth r = X.depth (r+1) := by
  simp only [depth, peel_ht, Nat.sub_sub, Nat.add_comm 1 r]

theorem peel_outer (X : Path d q) (hq : 1 ≤ q) (hd : q ≤ d) : X.peel.Outer := by
  have := X.cap 1
  have := X.lim d
  simp only [Outer, peel, if_neg (show ¬ d < 1 by omega), if_neg (lt_irrefl d)]
  omega

theorem peel_le {X U V : Path d q} (h : U.Cut V) :
    X.peel.Below V ↔ X.Below U := by
  constructor
  · intro g i
    rcases i with _|i
    · rw [X.start, U.start]
    rcases le_or_gt (i+1) d with hi|hi
    · have he := g (i+1)
      simp only [peel, if_neg (not_lt.mpr hi)] at he
      rw [h _ (by omega) hi]
      omega
    · rw [X.stop _ hi, U.stop _ hi]
  · intro g i
    rcases i with _|i
    · rw [X.peel.start, V.start]
    rcases le_or_gt (i+1) d with hi|hi
    · have he := g (i+1)
      rw [h _ (by omega) hi] at he
      have := V.floor_le (i+1) (by omega)
      simp only [peel, if_neg (not_lt.mpr hi)]
      omega
    · rw [X.peel.stop _ hi, V.stop _ hi]

end Path

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

namespace Path

variable {d q : ℕ}

theorem Cut.area {X Y : Path d q} (h : X.Cut Y) : X.area = Y.area + d := by
  rw [area_eq, area_eq, Finset.sum_range_succ', Finset.sum_range_succ',
    ht_start, ht_start, add_zero, add_zero]
  have he (i : ℕ) (hi : i ∈ Finset.range d) : X.ht (i+1) = Y.ht (i+1) + 1 := by
    have hi' := Finset.mem_range.mp hi
    have := X.ht_spec (show i+1 ≤ d+1 by omega)
    have := Y.ht_spec (show i+1 ≤ d+1 by omega)
    have := h (i+1) (by omega) (by omega)
    omega
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib]
  simp

theorem Outer_of_bound {X V W : Path d q} (hv : V.Outer) (hw : W.Outer)
    (h : ∀ i, X.ht i ≤ max (V.ht i) (W.ht i)) (hd : 1 ≤ d) : X.Outer := by
  have b (i : ℕ) (hi : i ≤ d+1) : X.a i ≤ max (V.a i) (W.a i) := by
    rw [← X.ht_spec hi, ← V.ht_spec hi, ← W.ht_spec hi, max_add_add_right]
    exact Nat.add_le_add_right (h i) _
  have := b 1 (by omega)
  have := b d (by omega)
  have := X.step d
  have := X.stop (d+1) (by omega)
  unfold Outer at *
  omega

def Near (r : ℕ) (X Y : Path d q) : Prop :=
  ∀ i, Y.ht i ≤ max r (X.ht i)

def Beats (X Y : Path d q) : Prop := ∀ r, Y.depth r ≤ X.depth r

theorem Beats.step {X Y U V : Path d q} (h : X.Beats Y)
    {r : ℕ} (hn : Near (r+1) X Y) (hq : 1 ≤ q) (hd : q ≤ d)
    (hc : U.Cut V) (hu : X.Below U) :
    ∃ U' V' : Path d q, U'.Cut V' ∧ Y.Below U' ∧ U'.area = U.area ∧
      V'.area = V.area ∧ V.Beats V' ∧ Near r V V' := by
  have he := (peel_le hc).mpr hu
  have hdep (s : ℕ) : Y.peel.depth s ≤ V.depth s := by
    rw [peel_depth]
    apply (h (s+1)).trans
    rw [← X.peel_depth]
    exact Finset.sum_le_sum (fun i _ => Nat.sub_le_sub_right ((below_iff _ _).mp he i) s)
  obtain ⟨V', hy, ha, hb, hz⟩ := fill hdep
  have ho := Outer_of_bound (Y.peel_outer hq hd) (hc.outer (by omega)) hz (by omega)
  obtain ⟨U', hc'⟩ := ho.cuts (by omega)
  refine ⟨U', V', hc', (peel_le hc').mp hy, by rw [hc'.area, ha, hc.area], ha, hb, ?_⟩
  intro i
  have := hn i
  have hi := hz i
  rw [peel_ht] at hi
  have he' := (below_iff _ _).mp he i
  rw [peel_ht] at he'
  omega

end Path

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

namespace Path

variable {d q : ℕ}

def AddAt (X : Path d q) (Y : Path d (q+1)) (j : ℕ) : Prop :=
  ∀ i, Y.a i = X.a i + if j < i then 1 else 0

theorem AddAt.unique {X : Path d q} {Y Z : Path d (q+1)} {j : ℕ}
    (h : X.AddAt Y j) (g : X.AddAt Z j) : Y = Z :=
  eq_of_a fun i _ => (h i).trans (g i).symm

theorem AddAt.unique' {X Z : Path d q} {Y : Path d (q+1)} {j : ℕ}
    (h : X.AddAt Y j) (g : Z.AddAt Y j) : X = Z :=
  eq_of_a fun i _ => Nat.add_right_cancel ((h i).symm.trans (g i))

theorem AddAt.gap {X : Path d q} {Y : Path d (q+1)} {j : ℕ}
    (h : X.AddAt Y j) : X.a (j+1) = X.a j ∧ Y.a (j+1) = Y.a j + 1 := by
  have hi := h j
  have hj := h (j+1)
  simp only [lt_self_iff_false, if_false, add_zero, Nat.lt_succ_self, if_true] at hi hj
  have := X.step j
  have := Y.step j
  omega

theorem can_add (X : Path d q) {j : ℕ} (hj : j ≤ d)
    (he : X.a (j+1) = X.a j) : ∃ Y, X.AddAt Y j := by
  refine ⟨⟨fun i => X.a i + if j < i then 1 else 0, ?_, ?_, ?_⟩, fun i => rfl⟩
  · simp [X.start]
  · intro i hi
    simp [X.stop _ hi, show j < i by omega]
  · intro i
    have := X.step i
    split_ifs with e f
    · omega
    · omega
    · have : j = i := by omega
      subst i
      omega
    · omega

theorem can_remove (Y : Path d (q+1)) {j : ℕ} (hj : j ≤ d)
    (he : Y.a (j+1) = Y.a j + 1) : ∃ X : Path d q, X.AddAt Y j := by
  refine ⟨⟨fun i => Y.a i - if j < i then 1 else 0, ?_, ?_, ?_⟩, ?_⟩
  · simp [Y.start]
  · intro i hi
    simp [Y.stop _ hi, show j < i by omega]
  · intro i
    have := Y.step i
    split_ifs with e f
    · omega
    · omega
    · have : j = i := by omega
      subst i
      omega
    · omega
  · intro i
    change Y.a i = (Y.a i - if j < i then 1 else 0) + (if j < i then 1 else 0)
    split_ifs with e
    · have := Y.mono (show j+1 ≤ i by omega)
      omega
    · omega

theorem Rise.unique {X Y Z : Path d q} {j : ℕ}
    (h : X.Rise Y j) (g : X.Rise Z j) : Y = Z :=
  eq_of_a fun i _ => (h i).trans (g i).symm

theorem Rise.unique' {X Y Z : Path d q} {j : ℕ}
    (h : X.Rise Z j) (g : Y.Rise Z j) : X = Y :=
  eq_of_a fun i _ => Nat.add_right_cancel ((h i).symm.trans (g i))

theorem Rise.edges {X Y : Path d q} {k : ℕ} (h : X.Rise Y k) (hk : 1 ≤ k) :
    X.a (k-1) = X.a k ∧ X.a (k+1) = X.a k + 1 ∧
    Y.a (k-1) + 1 = Y.a k ∧ Y.a (k+1) = Y.a k := by
  have hl := h (k-1)
  have hr := h (k+1)
  have hc := h k
  rw [if_neg (by omega)] at hl hr
  rw [if_pos rfl] at hc
  have h1 := X.step (k-1)
  have h2 := Y.step (k-1)
  rw [Nat.sub_add_cancel hk] at h1 h2
  have := X.step k
  have := Y.step k
  omega

end Path

end Lidstone

/-!
### Raising and insertion matrices

The signed insertion of position j intertwines two adjacent degrees.
The commutator with the raising matrix gives the preceding insertion.
At a cut the sign reverses for every strictly internal position.
-/

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

namespace Path

variable {d q : ℕ}

noncomputable def jump (d q k : ℕ) : Matrix (Path d q) (Path d q) ℝ :=
  Matrix.of fun X Y => if X.Rise Y k then 1 else 0

noncomputable def run (d q : ℕ) : Matrix (Path d q) (Path d q) ℝ :=
  ∑ k ∈ Finset.range d, jump d q (k+1)

noncomputable def changeKnot (d q : ℕ) : Matrix (Path d q) (Path d q) ℝ :=
  Matrix.of fun X Y => if X.Cut Y then 1 else 0

noncomputable def create (d q j : ℕ) : Matrix (Path d q) (Path d (q+1)) ℝ :=
  Matrix.of fun X Y => if X.AddAt Y j then (-1:ℝ) ^ X.a j else 0

theorem run_eq (X Y : Path d q) :
    run d q X Y = ∑ k ∈ Finset.range d, (if X.Rise Y (k+1) then (1:ℝ) else 0) := by
  simp only [run, Matrix.sum_apply, jump, Matrix.of_apply]

theorem run_nn (X Y : Path d q) : 0 ≤ run d q X Y := by
  rw [run_eq]
  exact Finset.sum_nonneg fun k _ => by split <;> norm_num

theorem run_iff (X Y : Path d q) : 0 < run d q X Y ↔
    ∃ k, 1 ≤ k ∧ k ≤ d ∧ X.Rise Y k := by
  rw [run_eq]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    apply (ne_of_gt h)
    exact Finset.sum_eq_zero (fun k hk => if_neg (hn (k+1) (by omega)
      (Finset.mem_range.mp hk)))
  · rintro ⟨k, hk, hkd, hr⟩
    refine Finset.sum_pos' (fun i _ => by split <;> norm_num) ?_
    refine ⟨k-1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel hk, if_pos hr]
    norm_num

theorem sparse_row {α β γ : Type} [Fintype β] (A : Matrix α β ℝ) (B : Matrix β γ ℝ)
    (X : α) (Y : γ) (Z : β) (h : ∀ V, A X V ≠ 0 → V = Z) :
    (A * B) X Y = A X Z * B Z Y := by
  rw [Matrix.mul_apply]
  apply Fintype.sum_eq_single Z
  intro V hv
  exact mul_eq_zero_of_left (by_contra (fun he => hv (h V he))) _

theorem sparse_col {α β γ : Type} [Fintype β] (A : Matrix α β ℝ) (B : Matrix β γ ℝ)
    (X : α) (Y : γ) (Z : β) (h : ∀ V, B V Y ≠ 0 → V = Z) :
    (A * B) X Y = A X Z * B Z Y := by
  rw [Matrix.mul_apply]
  apply Fintype.sum_eq_single Z
  intro V hv
  exact mul_eq_zero_of_right _ (by_contra (fun he => hv (h V he)))

theorem zero_mul_entry {α β γ : Type} [Fintype β] (A : Matrix α β ℝ) (B : Matrix β γ ℝ)
    (X : α) (Y : γ) (h : ∀ V, A X V ≠ 0 → B V Y ≠ 0 → False) :
    (A * B) X Y = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro V _
  by_cases e : A X V = 0
  · simp [e]
  · exact mul_eq_zero_of_right _ (by_contra (h V e))

theorem jump_ne {X Y : Path d q} {k : ℕ} (h : jump d q k X Y ≠ 0) : X.Rise Y k := by
  by_contra hn
  simp [jump, hn] at h

theorem change_ne {X Y : Path d q} (h : changeKnot d q X Y ≠ 0) : X.Cut Y := by
  by_contra hn
  simp [changeKnot, hn] at h

theorem create_ne {X : Path d q} {Y : Path d (q+1)} {j : ℕ}
    (h : create d q j X Y ≠ 0) : X.AddAt Y j := by
  by_contra hn
  simp [create, hn] at h

end Path

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

namespace Path

variable {d q : ℕ}

theorem add_rise (X : Path d q) (Y : Path d (q+1)) {k j : ℕ}
    (hj : j ≤ d) (hne : k ≠ j) :
    (jump d q k * create d q j) X Y = (create d q j * jump d (q+1) k) X Y := by
  have hf {Z : Path d q} (h : X.Rise Z k) (g : Z.AddAt Y j) :
      ∃ U : Path d (q+1), X.AddAt U j ∧ U.Rise Y k := by
    have hgap := g.gap.1
    rw [h (j+1), h j, if_neg (Ne.symm hne)] at hgap
    have := X.step j
    obtain ⟨U, hu⟩ := X.can_add hj (by split_ifs at hgap <;> omega)
    refine ⟨U, hu, fun i => ?_⟩
    rw [g i, h i, hu i, Nat.add_right_comm]
  have hb {U : Path d (q+1)} (h : X.AddAt U j) (g : U.Rise Y k) :
      ∃ Z : Path d q, X.Rise Z k ∧ Z.AddAt Y j := by
    have hgap := h.gap.2
    have he : Y.a (j+1) = Y.a j + 1 := by
      rw [g (j+1), g j, if_neg (Ne.symm hne)]
      have := Y.step j
      have h1 := g (j+1)
      have h2 := g j
      rw [if_neg (Ne.symm hne)] at h2
      split_ifs at * <;> omega
    obtain ⟨Z, hz⟩ := Y.can_remove hj he
    refine ⟨Z, fun i => ?_, hz⟩
    have := hz i
    rw [g i, h i] at this
    omega
  by_cases H : ∃ Z : Path d q, X.Rise Z k ∧ Z.AddAt Y j
  · obtain ⟨Z, hz, hzy⟩ := H
    obtain ⟨U, hu, huy⟩ := hf hz hzy
    rw [sparse_row _ _ _ _ Z (fun _ h => (jump_ne h).unique hz),
      sparse_row _ _ _ _ U (fun _ h => (create_ne h).unique hu)]
    simp only [jump, create, Matrix.of_apply, if_pos hz, if_pos hzy, if_pos hu,
      if_pos huy, one_mul, mul_one, hz j, if_neg (Ne.symm hne), add_zero]
  · rw [zero_mul_entry _ _ _ _ (fun V h g => H ⟨V, jump_ne h, create_ne g⟩)]
    exact (zero_mul_entry _ _ _ _ (fun V h g => H (hb (create_ne h) (jump_ne g)))).symm

theorem diag_rise (X : Path d q) (Y : Path d (q+1)) {j : ℕ} (hj : j+1 ≤ d) :
    (jump d q (j+1) * create d q (j+1)) X Y -
      (create d q (j+1) * jump d (q+1) (j+1)) X Y = -create d q j X Y := by
  have hf {Z : Path d q} (h : X.Rise Z (j+1)) (g : Z.AddAt Y (j+1)) :
      X.AddAt Y j := by
    intro i
    rw [g i, h i]
    split_ifs <;> omega
  have hb {U : Path d (q+1)} (h : X.AddAt U (j+1)) (g : U.Rise Y (j+1)) :
      X.AddAt Y j := by
    intro i
    rw [g i, h i]
    split_ifs <;> omega
  by_cases e : X.AddAt Y j
  · have he := e.gap.1
    have hs := X.step (j+1)
    rcases eq_or_lt_of_le hs.1 with hn|hn
    · have hz : (jump d q (j+1) * create d q (j+1)) X Y = 0 := by
        apply zero_mul_entry
        intro V h _
        have := ((jump_ne h).edges (by omega)).2.1
        omega
      obtain ⟨U, hu⟩ := X.can_add hj hn.symm
      have hy : U.Rise Y (j+1) := by
        intro i
        rw [e i, hu i]
        split_ifs <;> omega
      rw [hz, sparse_row _ _ _ _ U (fun _ h => (create_ne h).unique hu)]
      simp [jump, create, e, hu, hy, he]
    · have hz : (create d q (j+1) * jump d (q+1) (j+1)) X Y = 0 := by
        apply zero_mul_entry
        intro V h _
        have := (create_ne h).gap.1
        omega
      obtain ⟨Z, hu⟩ := X.can_rise (by omega) hj (by simp [he]) (by omega)
      have hy : Z.AddAt Y (j+1) := by
        intro i
        rw [e i, hu i]
        split_ifs <;> omega
      rw [hz, sparse_row _ _ _ _ Z (fun _ h => (jump_ne h).unique hu)]
      simp only [jump, create, Matrix.of_apply, if_pos hu, if_pos e, if_pos hy, hu (j+1),
        if_true, he, pow_succ, one_mul, sub_zero, mul_neg, mul_one]
  · rw [zero_mul_entry _ _ _ _ (fun V h g => e (hf (jump_ne h) (create_ne g))),
       zero_mul_entry _ _ _ _ (fun V h g => e (hb (create_ne h) (jump_ne g)))]
    simp [create, e]

end Path

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

namespace Path

variable {d q : ℕ}

theorem run_create (d q : ℕ) {j : ℕ} (hj : j ≤ d) :
    run d q * create d q j - create d q j * run d (q+1) =
      if j = 0 then 0 else - create d q (j-1) := by
  rw [run, run, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
  ext X Y
  rw [Matrix.sum_apply]
  cases j with
  | zero =>
    rw [if_pos rfl, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    rw [Matrix.sub_apply, add_rise X Y hj (by omega), sub_self]
  | succ j =>
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
    · rw [Matrix.sub_apply, diag_rise X Y hj, if_neg (by omega),
        Nat.succ_sub_one, Matrix.neg_apply]
    · intro k _ hk
      rw [Matrix.sub_apply, add_rise X Y hj (by omega), sub_self]

theorem change_create (d q : ℕ) {j : ℕ} (hj : 1 ≤ j) (he : j < d) :
    changeKnot d q * create d q j = -(create d q j * changeKnot d (q+1)) := by
  ext X Y
  rw [Matrix.neg_apply]
  have hf {Z : Path d q} (h : X.Cut Z) (g : Z.AddAt Y j) :
      ∃ U : Path d (q+1), X.AddAt U j ∧ U.Cut Y := by
    obtain ⟨U, hu⟩ := X.can_add he.le (by
      rw [h (j+1) (by omega) he, h j hj he.le, g.gap.1])
    refine ⟨U, hu, fun i hi h' => ?_⟩
    rw [hu i, h i hi h', g i, Nat.add_right_comm]
  have hb {U : Path d (q+1)} (h : X.AddAt U j) (g : U.Cut Y) :
      ∃ Z : Path d q, X.Cut Z ∧ Z.AddAt Y j := by
    have he' := h.gap.2
    rw [g (j+1) (by omega) he, g j hj he.le] at he'
    obtain ⟨Z, hz⟩ := Y.can_remove he.le (by omega)
    refine ⟨Z, fun i hi h' => ?_, hz⟩
    have := g i hi h'
    rw [hz i, h i] at this
    omega
  by_cases H : ∃ Z : Path d q, X.Cut Z ∧ Z.AddAt Y j
  · obtain ⟨Z, hz, hzy⟩ := H
    obtain ⟨U, hu, huy⟩ := hf hz hzy
    rw [sparse_row _ _ _ _ Z (fun _ h => (change_ne h).unique hz),
      sparse_row _ _ _ _ U (fun _ h => (create_ne h).unique hu)]
    simp [changeKnot, create, hz, hzy, hu, huy, hz j hj he.le, pow_succ]
  · rw [zero_mul_entry _ _ _ _ (fun V h g => H ⟨V, change_ne h, create_ne g⟩),
       zero_mul_entry _ _ _ _ (fun V h g => H (hb (create_ne h) (change_ne g))), neg_zero]

theorem change_zero (d q : ℕ) (hd : 1 ≤ d) :
    changeKnot d q * create d q d = 0 ∧ create d q d * changeKnot d (q+1) = 0 := by
  constructor
  · ext X Y
    apply zero_mul_entry
    intro Z h g
    have := ((change_ne h).outer hd).2
    have := (create_ne g).gap.1
    have := Z.stop (d+1) (by omega)
    omega
  · ext X Y
    apply zero_mul_entry
    intro Z h g
    have := (change_ne g) d hd le_rfl
    have := ((change_ne g).outer hd).2
    have := (create_ne h).gap.2
    have := Z.stop (d+1) (by omega)
    omega

end Path

end Lidstone

/-!
### Reflection followed by complementation

In dimension 2p + 1 this identifies the two path spaces. The invariant
pairing uses the resulting permutation matrix.
-/

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

namespace Path

variable {d q : ℕ}

variable {p : ℕ}

def rev (X : Path (2*p) p) : Path (2*p) (p+1) where
  a i := if 2*p < i then p+1 else X.a (2*p+1-i) + i - p
  start := by simp [X.stop (2*p+1) (by omega)]
  stop i hi := if_pos hi
  step i := by
    rcases lt_trichotomy i (2*p) with hi|hi|hi
    · simp only [if_neg (show ¬ 2*p < i by omega), if_neg (show ¬ 2*p < i+1 by omega)]
      have he := X.step (2*p+1-(i+1))
      rw [show 2*p+1-(i+1)+1 = 2*p+1-i by omega] at he
      omega
    · subst i
      simp only [if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _)]
      have := X.cap 1
      rw [show 2*p+1-(2*p) = 1 by omega]
      omega
    · simp [hi, show 2*p < i+1 by omega]

theorem rev_a (X : Path (2*p) p) {i : ℕ} (hi : i ≤ 2*p+1) :
    X.rev.a i + p = X.a (2*p+1-i) + i := by
  have := X.floor_le (2*p+1-i) (by omega)
  by_cases h : 2*p < i
  · rw [X.rev.stop _ h, show 2*p+1-i = 0 by omega, X.start]
    omega
  · simp only [rev, if_neg h]
    omega

theorem rev_ht (X : Path (2*p) p) {i : ℕ} (hi : i ≤ 2*p+1) :
    X.rev.ht i = X.ht (2*p+1-i) := by
  have := X.rev_a hi
  unfold ht
  omega

theorem rev_depth (X : Path (2*p) p) (s : ℕ) :
    X.rev.depth s = X.depth s := by
  unfold depth
  rw [Finset.sum_range_succ', Finset.sum_range_succ', X.rev.ht_start, X.ht_start]
  congr 1
  rw [← Finset.sum_range_reflect (fun k => X.ht (k+1) - s)]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [X.rev_ht (by omega), show 2*p+1-(i+1) = 2*p-1-i+1 by omega]

theorem add_beats {X : Path (2*p) p} {Y : Path (2*p) (p+1)} {j : ℕ}
    (h : X.AddAt Y j) (hj : j ≤ p) : Y.Beats X.rev := by
  intro s
  rw [rev_depth]
  apply Finset.sum_le_sum
  intro i _
  apply Nat.sub_le_sub_right
  unfold ht
  rw [h i]
  split_ifs <;> omega

theorem rev_inj : Function.Injective (rev (p:=p)) := by
  intro X Y h
  apply eq_of_a
  intro i hi
  have hu := X.rev_a (show 2*p+1-i ≤ 2*p+1 by omega)
  rw [h, Y.rev_a (by omega), show 2*p+1-(2*p+1-i) = i by omega] at hu
  omega

end Path

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

namespace Path

variable {d q : ℕ}

variable {p : ℕ}

theorem rev_onto (Y : Path (2*p) (p+1)) : ∃ X : Path (2*p) p, X.rev = Y := by
  let X : Path (2*p) p :=
    { a := fun i => if 2*p < i then p else Y.a (2*p+1-i) + i - (p+1)
      start := by simp [Y.stop (2*p+1) (by omega)]
      stop := fun i hi => if_pos hi
      step := by
        intro i
        rcases lt_trichotomy i (2*p) with hi|hi|hi
        · simp only [if_neg (show ¬ 2*p < i by omega), if_neg (show ¬ 2*p < i+1 by omega)]
          have he := Y.step (2*p+1-(i+1))
          rw [show 2*p+1-(i+1)+1 = 2*p+1-i by omega] at he
          omega
        · subst i
          simp only [if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _)]
          have := Y.cap 1
          rw [show 2*p+1-(2*p) = 1 by omega]
          omega
        · simp [hi, show 2*p < i+1 by omega] }
  refine ⟨X, eq_of_a fun i hi => ?_⟩
  rcases i with _|i
  · rw [X.rev.start, Y.start]
  have h := X.rev_a (show i+1 ≤ 2*p+1 by omega)
  have hz : X.a (2*p+1-(i+1)) = Y.a (i+1) + (2*p+1-(i+1)) - (p+1) := by
    simp only [X, if_neg (show ¬ 2*p < 2*p+1-(i+1) by omega),
      show 2*p+1-(2*p+1-(i+1)) = i+1 by omega]
  have := Y.floor_le (i+1) (by omega)
  omega

theorem rev_rise {X Y : Path (2*p) p} {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 2*p) :
    X.rev.Rise Y.rev k ↔ X.Rise Y (2*p+1-k) := by
  constructor
  · intro h i
    rcases le_or_gt i (2*p) with hi|hi
    · have e := h (2*p+1-i)
      have u := X.rev_a (show 2*p+1-i ≤ 2*p+1 by omega)
      have v := Y.rev_a (show 2*p+1-i ≤ 2*p+1 by omega)
      rw [show 2*p+1-(2*p+1-i) = i by omega] at u v
      split_ifs at e ⊢ <;> omega
    · rw [X.stop _ hi, Y.stop _ hi, if_neg (by omega), add_zero]
  · intro h i
    rcases le_or_gt i (2*p) with hi|hi
    · have u := X.rev_a (show i ≤ 2*p+1 by omega)
      have v := Y.rev_a (show i ≤ 2*p+1 by omega)
      have e := h (2*p+1-i)
      split_ifs at e ⊢ <;> omega
    · rw [X.rev.stop _ hi, Y.rev.stop _ hi, if_neg (by omega), add_zero]

theorem rev_cut {X Y : Path (2*p) p} : X.rev.Cut Y.rev ↔ X.Cut Y := by
  constructor
  · intro h i h1 hi
    have e := h (2*p+1-i) (by omega) (by omega)
    have u := X.rev_a (show 2*p+1-i ≤ 2*p+1 by omega)
    have v := Y.rev_a (show 2*p+1-i ≤ 2*p+1 by omega)
    rw [show 2*p+1-(2*p+1-i) = i by omega] at u v
    omega
  · intro h i h1 hi
    have u := X.rev_a (show i ≤ 2*p+1 by omega)
    have v := Y.rev_a (show i ≤ 2*p+1 by omega)
    have := h (2*p+1-i) (by omega) (by omega)
    omega

theorem run_rev (X Y : Path (2*p) p) : run _ _ X.rev Y.rev = run _ _ X Y := by
  rw [run_eq, run_eq, ← Finset.sum_range_reflect (fun i => if X.Rise Y (i+1) then (1:ℝ) else 0)]
  apply Finset.sum_congr rfl
  intro k hk
  have := Finset.mem_range.mp hk
  simp only [rev_rise (by omega : 1 ≤ k+1) (by omega : k+1 ≤ 2*p),
    show 2*p+1-(k+1) = 2*p-1-k+1 by omega]

end Path

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

namespace Path

variable {d q : ℕ}

variable {p : ℕ}

noncomputable def dual (p : ℕ) : Matrix (Path (2*p) p) (Path (2*p) (p+1)) ℝ :=
  Matrix.of fun X Y => if X.rev = Y then 1 else 0

theorem dual_comm (M : Matrix (Path (2*p) p) (Path (2*p) p) ℝ)
    (N : Matrix (Path (2*p) (p+1)) (Path (2*p) (p+1)) ℝ)
    (h : ∀ X Y : Path (2*p) p, N X.rev Y.rev = M X Y) :
    M * dual p = dual p * N := by
  ext X T
  obtain ⟨Y, rfl⟩ := rev_onto T
  rw [sparse_col _ _ _ _ Y, sparse_row _ _ _ _ X.rev]
  · simp [dual, h]
  · intro V hv
    simpa [dual, eq_comm] using hv
  · intro V hv
    apply rev_inj
    simpa [dual] using hv

theorem run_dual (p : ℕ) :
    run (2*p) p * dual p = dual p * run (2*p) (p+1) :=
  dual_comm _ _ run_rev

theorem change_dual (p : ℕ) :
    changeKnot (2*p) p * dual p = dual p * changeKnot (2*p) (p+1) := by
  apply dual_comm
  intro X Y
  simp [changeKnot, rev_cut]

def initial (p : ℕ) := low (show p ≤ 2*p+1 by omega)

def terminal (p : ℕ) := high (show p+1 ≤ 2*p+1 by omega)

theorem add_initial (p : ℕ) : (initial p).AddAt (initial p).rev p := by
  intro i
  rcases le_or_gt i (2*p) with hi|hi
  · have e := (initial p).rev_a (show i ≤ 2*p+1 by omega)
    simp only [initial, low] at e ⊢
    split_ifs <;> omega
  · rw [(initial p).rev.stop _ hi, (initial p).stop _ hi, if_pos (by omega)]

theorem add_terminal (p : ℕ) :
    (high (show p ≤ 2*p+1 by omega)).AddAt (terminal p) p := by
  intro i
  simp only [terminal, high]
  split_ifs <;> omega

theorem create_initial {j : ℕ} (hj : j ≤ 2*p) (hlo : p ≤ j)
    (Y : Path (2*p) (p+1)) :
    create (2*p) p j (initial p) Y = if j = p then dual p (initial p) Y else 0 := by
  have ht : (initial p).a p = 0 := by simp only [initial, low]; omega
  rcases eq_or_lt_of_le hlo with e | e
  · subst j
    have e' : (initial p).AddAt Y p ↔ (initial p).rev = Y :=
      ⟨fun h => (add_initial p).unique h, fun h => h ▸ add_initial p⟩
    simp [create, dual, e', ht]
  · have he : ¬(initial p).AddAt Y j := by
      intro h
      have := h.gap.1
      simp only [initial, low] at this
      omega
    simp [create, he, e.ne']

theorem create_terminal {j : ℕ} (hj : j ≤ 2*p) (hlo : p < j)
    (X : Path (2*p) p) :
    create (2*p) p j X (terminal p) = 0 := by
  have he : ¬X.AddAt (terminal p) j := by
    intro h
    have := h.gap.2
    simp only [terminal, high] at this
    omega
  simp [create, he]

end Path

end Lidstone

/-!
### Exact flow on one cell

The generator is nilpotent. Every entry of the exponential has a single
power of the length, determined by the difference of the areas.
-/

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

namespace Path

variable {d q : ℕ}

theorem run_pow_nn (k : ℕ) (X Y : Path d q) : 0 ≤ (run d q ^ k) X Y := by
  induction k generalizing X with
  | zero => rw [pow_zero, Matrix.one_apply]; split <;> norm_num
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun Z _ => mul_nonneg (run_nn X Z) (ih Z)

theorem run_pow_iff (k : ℕ) (X Y : Path d q) :
    0 < (run d q ^ k) X Y ↔ X.Below Y ∧ X.area + k = Y.area := by
  induction k generalizing X with
  | zero =>
    rw [pow_zero, Matrix.one_apply, add_zero]
    constructor
    · intro h
      split at h
      · subst Y
        exact ⟨fun _ => le_rfl, rfl⟩
      · exact (lt_irrefl _ h).elim
    · rintro ⟨h,g⟩
      rw [if_pos (below_eq h g.ge)]
      exact one_pos
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply,
      Finset.sum_pos_iff_of_nonneg (fun Z _ => mul_nonneg (run_nn X Z) (run_pow_nn k Z Y))]
    constructor
    · rintro ⟨Z, _, hz⟩
      have hx := pos_of_mul_pos_left hz (run_pow_nn k Z Y)
      have hy := pos_of_mul_pos_right hz (run_nn X Z)
      obtain ⟨j, _, hj, hr⟩ := (run_iff X Z).mp hx
      obtain ⟨hb, ha⟩ := (ih Z).mp hy
      have := hr.area hj
      exact ⟨fun i => (hr.below i).trans (hb i), by omega⟩
    · rintro ⟨h,g⟩
      obtain ⟨j, Z, hj, hj', hz, hlt, _⟩ := next_rise (show X.area < Y.area by omega)
      have := hz.area hj'
      refine ⟨Z, Finset.mem_univ _, mul_pos ((run_iff X Z).mpr ⟨j,hj,hj',hz⟩) ?_⟩
      exact (ih Z).mpr ⟨below_add h hz hlt, by omega⟩

theorem run_pow_zero {k : ℕ} {X Y : Path d q}
    (h : ¬(X.Below Y ∧ X.area + k = Y.area)) : (run d q ^ k) X Y = 0 :=
  le_antisymm (le_of_not_gt fun he => h ((run_pow_iff k X Y).mp he)) (run_pow_nn k X Y)

theorem run_nil (d q : ℕ) : run d q ^ ((d+1)*q+1) = 0 := by
  ext X Y
  exact run_pow_zero (by have := Y.area_le; omega)

noncomputable def flow (d q : ℕ) (t : ℝ) : Matrix (Path d q) (Path d q) ℝ :=
  ∑ k ∈ Finset.range ((d+1)*q+1), (t ^ k / (k.factorial:ℝ)) • run d q ^ k

theorem flow_entry (t : ℝ) (X Y : Path d q) : flow d q t X Y =
    t ^ (Y.area-X.area) * ((run d q ^ (Y.area-X.area)) X Y / ((Y.area-X.area).factorial:ℝ)) := by
  have hy := Y.area_le
  rw [flow, Matrix.sum_apply, Finset.sum_eq_single_of_mem (Y.area-X.area)
    (Finset.mem_range.mpr (by omega)), Matrix.smul_apply, smul_eq_mul]
  · ring
  · intro i _ hi
    rw [Matrix.smul_apply, run_pow_zero (show ¬(X.Below Y ∧ X.area + i = Y.area) by omega),
      smul_zero]

theorem flow_nn {t : ℝ} (ht : 0 ≤ t) (X Y : Path d q) : 0 ≤ flow d q t X Y := by
  rw [flow_entry]
  exact mul_nonneg (pow_nonneg ht _) (div_nonneg (run_pow_nn _ _ _) (by positivity))

theorem flow_pos {t : ℝ} (ht : 0 < t) {X Y : Path d q} (h : X.Below Y) :
    0 < flow d q t X Y := by
  rw [flow_entry]
  refine mul_pos (pow_pos ht _) (div_pos ((run_pow_iff _ X Y).mpr ⟨h, ?_⟩) (by positivity))
  exact Nat.add_sub_of_le (area_mono h)

theorem flow_zero_of {X Y : Path d q} (h : ¬X.Below Y) (t : ℝ) : flow d q t X Y = 0 := by
  rw [flow_entry, run_pow_zero (fun g => h g.1), zero_div, mul_zero]

theorem flow_zero (d q : ℕ) : flow d q 0 = 1 := by
  rw [flow, Finset.sum_range_succ']
  simp

end Path

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

namespace Path

variable {d q : ℕ}

theorem flow_run (d q : ℕ) (t : ℝ) :
    flow d q t * run d q = run d q * flow d q t := by
  rw [flow, Matrix.sum_mul, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.smul_mul, Matrix.mul_smul, ← pow_succ, ← pow_succ']

theorem flow_deriv (X Y : Path d q) (t : ℝ) :
    HasDerivAt (fun z => flow d q z X Y) ((flow d q t * run d q) X Y) t := by
  have a : (flow d q t * run d q) X Y =
      ∑ k ∈ Finset.range ((d+1)*q), t^k / (k.factorial:ℝ) * (run d q ^ (k+1)) X Y := by
    rw [flow, Matrix.sum_mul, Finset.sum_range_succ, Matrix.smul_mul, ← pow_succ,
      run_nil, smul_zero, add_zero, Matrix.sum_apply]
    simp only [Matrix.smul_mul, ← pow_succ, Matrix.smul_apply, smul_eq_mul]
  have b (z : ℝ) : flow d q z X Y =
      (∑ k ∈ Finset.range ((d+1)*q), z^(k+1) / ((k+1).factorial:ℝ) *
        (run d q ^ (k+1)) X Y) + (1 : Matrix (Path d q) (Path d q) ℝ) X Y := by
    rw [flow, Finset.sum_range_succ', Matrix.add_apply, Matrix.sum_apply]
    simp [Matrix.smul_apply]
  simp only [a, b]
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro k _
  have e := ((hasDerivAt_pow (k+1) t).div_const ((k+1).factorial:ℝ)).mul_const
    ((run d q ^ (k+1)) X Y)
  have f : (((k+1:ℕ):ℝ) * t ^ (k+1-1)) / ((k+1).factorial:ℝ) = t^k / (k.factorial:ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, mul_div_mul_left _ _ (by positivity)]
  rw [f] at e
  exact e

theorem flow_one (X Y : Path d q) (t : ℝ) :
    flow d q t X Y = t^(Y.area-X.area) * flow d q 1 X Y := by
  rw [flow_entry, flow_entry, one_pow, one_mul]

theorem flow_lb (d q : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X Y U V : Path d q, U.Below V →
      flow d q 1 X Y ≤ C * flow d q 1 U V := by
  let f : (Path d q × Path d q × Path d q × Path d q) → ℝ :=
    fun z => flow d q 1 z.1 z.2.1 / flow d q 1 z.2.2.1 z.2.2.2
  obtain ⟨a, ha⟩ := (Set.finite_range f).bddAbove
  refine ⟨max a 1, le_max_right _ _, fun X Y U V h => ?_⟩
  rw [← div_le_iff₀ (flow_pos one_pos h)]
  exact le_trans (ha (Set.mem_range_self (f := f) (X,Y,U,V))) (le_max_left _ _)

end Path

end Lidstone

/-!
### Comparison of terminal weights on an arbitrary remaining mesh

The common area of the paired successors makes the powers of the next
length cancel. Only a bounded number of comparisons need a constant.
-/

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

namespace Path

open Matrix
variable {d q : ℕ}

inductive Tail (d q : ℕ) : (Path d q → ℝ) → Prop
  | last (h : q ≤ d+1) : Tail d q (Pi.single (high h) 1)
  | next {R : Path d q → ℝ} (tail : Tail d q R) {s : ℝ} (hs : 0 < s) :
      Tail d q (changeKnot d q *ᵥ (flow d q s *ᵥ R))

theorem mat_nn {α β : Type} [Fintype β] {A : Matrix α β ℝ} {v : β → ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (hv : ∀ i, 0 ≤ v i) (i : α) : 0 ≤ (A *ᵥ v) i :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (ha i j) (hv j))

theorem left_nn {α β : Type} [Fintype α] {A : Matrix α β ℝ} {v : α → ℝ}
    (hv : ∀ i, 0 ≤ v i) (ha : ∀ i j, 0 ≤ A i j) (j : β) : 0 ≤ (v ᵥ* A) j :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hv i) (ha i j))

theorem change_nn (X Y : Path d q) : 0 ≤ changeKnot _ _ X Y := by
  simp only [changeKnot, Matrix.of_apply]
  split <;> norm_num

theorem Tail.nn {R : Path d q → ℝ} (h : Tail d q R) : ∀ i, 0 ≤ R i := by
  induction h with
  | last _ => intro i; rw [Pi.single_apply]; split <;> norm_num
  | next _ ht ih => exact mat_nn change_nn (mat_nn (flow_nn ht.le) ih)

theorem Cut.apply {X Y : Path d q} (h : X.Cut Y) (v : Path d q → ℝ) :
    (changeKnot _ _ *ᵥ v) X = v Y := by
  rw [mulVec, dotProduct, Fintype.sum_eq_single Y]
  · simp [changeKnot, h]
  · intro Z hz
    simp [changeKnot, show ¬X.Cut Z from fun g => hz (g.unique h)]

theorem cut_exists {X : Path d q} {v : Path d q → ℝ}
    (h : (changeKnot _ _ *ᵥ v) X ≠ 0) : ∃ Y, X.Cut Y := by
  obtain ⟨Y, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ Y, changeKnot d q X Y * v Y ≠ 0 from h)
  exact ⟨Y, change_ne (left_ne_zero_of_mul he)⟩

theorem Tail.positive {R : Path d q → ℝ} (h : Tail d q R)
    (hq : 1 ≤ q) (hd : q ≤ d) {t : ℝ} (ht : 0 < t) (X : Path d q) :
    0 < (flow d q t *ᵥ R) X := by
  induction h generalizing X t with
  | last g =>
    simpa [mulVec, dotProduct_single] using (flow_pos ht (below_high g X))
  | @next R tail s hs ih =>
    have ho := X.peel_outer hq hd
    obtain ⟨U, hu⟩ := ho.cuts (by omega)
    have hb := (peel_le hu).mp (fun _ => le_rfl)
    apply Finset.sum_pos' (fun i _ => mul_nonneg (flow_nn ht.le X i)
      ((Tail.next tail hs).nn i))
    exact ⟨U, Finset.mem_univ _, mul_pos (flow_pos ht hb) (by rw [hu.apply]; exact ih hs _)⟩

theorem scaled_term {A B : Path d q} (t : ℝ) (h : A.Below B) :
    t^A.area * flow d q t A B = t^B.area * flow d q 1 A B := by
  rw [flow_one A B t, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (area_mono h)]

end Path

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

namespace Path

open Matrix
variable {d q : ℕ}

def Ratio (C : ℝ) (d q : ℕ) : Prop :=
  ∀ X Y U V : Path d q, U.Below V → flow d q 1 X Y ≤ C * flow d q 1 U V

theorem term_cmp {C : ℝ} (hc : Ratio C d q) {t : ℝ} (ht : 0 < t)
    {X Y U V : Path d q} (hx : X.Below U) (hy : Y.Below V) (ha : V.area = U.area) :
    t^X.area * flow d q t X U ≤ C * (t^Y.area * flow d q t Y V) := by
  rw [scaled_term _ hx, scaled_term _ hy, ha, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hc _ _ _ _ hy) (pow_nonneg ht.le _)

theorem mat_term {α : Type} [Fintype α] {A : Matrix α α ℝ} {v : α → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hv : ∀ i, 0 ≤ v i) (i j : α) :
    A i j * v j ≤ (A *ᵥ v) i :=
  Finset.single_le_sum (f := fun j => A i j * v j)
    (fun j _ => mul_nonneg (hA i j) (hv j)) (Finset.mem_univ _)

theorem tail_est (hq : 1 ≤ q) (hd : q ≤ d) {C D : ℝ} (hc : Ratio C d q)
    (hc1 : 1 ≤ C) (hd1 : 1 ≤ D) (hD : (Fintype.card (Path d q) : ℝ) * C ≤ D)
    (r : ℕ) {X Y : Path d q} (hb : X.Beats Y) (hn : Near (r+1) X Y)
    {R : Path d q → ℝ} (hR : Tail d q R) {t : ℝ} (ht : 0 < t) :
    t^X.area * (flow d q t *ᵥ R) X ≤ D^(r+1) * (t^Y.area * (flow d q t *ᵥ R) Y) := by
  induction r using Nat.strong_induction_on generalizing X Y R t with
  | h r ih =>
    have hC : 0 ≤ C := by linarith
    have hD0 : 0 ≤ D := by linarith
    have hB := mul_nonneg (pow_nonneg ht.le Y.area) (mat_nn (flow_nn ht.le) hR.nn Y)
    let B := t^Y.area * (flow d q t *ᵥ R) Y
    have hterm (U : Path d q) :
        t^X.area * (flow d q t X U * R U) ≤ C * D^r * B := by
      have nn : 0 ≤ C * D^r * B := mul_nonneg (mul_nonneg hC (pow_nonneg hD0 _)) hB
      by_cases hu : X.Below U
      · by_cases he : R U = 0
        · rwa [he, mul_zero, mul_zero]
        have claim (V : Path d q) (hv : Y.Below V) (ha : V.area = U.area)
            (hg : R U ≤ D^r * R V) :
            t^X.area * (flow d q t X U * R U) ≤ C * D^r * B := by
          rw [← mul_assoc]
          have he' := term_cmp hc ht hu hv ha
          calc
            _ ≤ C * (t^Y.area * flow d q t Y V) * (D^r * R V) :=
              mul_le_mul he' hg (hR.nn _) (mul_nonneg hC
                (mul_nonneg (pow_nonneg ht.le _) (flow_nn ht.le _ _)))
            _ = C * D^r * (t^Y.area * (flow d q t Y V * R V)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mat_term (flow_nn ht.le) hR.nn Y V)
                (pow_nonneg ht.le _)) (mul_nonneg hC (pow_nonneg hD0 _))
        cases hR with
        | last g =>
          have e : U = high g := by simpa [Pi.single_apply] using he
          subst U
          exact claim _ (below_high g Y) rfl (le_mul_of_one_le_left
            (by simp) (one_le_pow₀ hd1))
        | @next R tail s hs =>
          obtain ⟨Z,hz⟩ := cut_exists he
          obtain ⟨V,W,hv,hy,ha,hw,hb',hn'⟩ := hb.step hn hq hd hz hu
          apply claim V hy ha
          rw [hz.apply, hv.apply]
          cases r with
          | zero =>
            have hw' : W.Below Z := (below_iff W Z).mpr (by
              intro i
              simpa using hn' i)
            rw [below_eq hw' hw.ge, pow_zero, one_mul]
          | succ l =>
            have hi := ih l (by omega) hb' hn' tail hs
            rw [hw, mul_left_comm (D^(l+1))] at hi
            exact le_of_mul_le_mul_left hi (pow_pos hs _)
      · rwa [flow_zero_of hu, zero_mul, mul_zero]
    change t^X.area * (∑ U, flow d q t X U * R U) ≤ D^(r+1) * B
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun U _ => hterm U)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ']
    calc
      _ = (Fintype.card (Path d q) : ℝ) * C * D^r * B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (pow_nonneg hD0 r)) hB

end Path

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

namespace Path

open Matrix
variable {d q : ℕ}

theorem area_aux (X : Path d q) :
    X.area + ∑ i ∈ Finset.range (d+1), (i-(d+1-q)) =
      ∑ i ∈ Finset.range (d+1), X.a i := by
  rw [area_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i hi => X.ht_spec (Nat.le_of_lt (Finset.mem_range.mp hi)))

theorem count_above (d k : ℕ) (h : k ≤ d) :
    ∑ i ∈ Finset.range (d+1), (if k < i then 1 else 0 : ℕ) = d-k := by
  induction d, h using Nat.le_induction with
  | base =>
    rw [Nat.sub_self]
    exact Finset.sum_eq_zero fun i hi => if_neg (by have := Finset.mem_range.mp hi; omega)
  | succ d hd ih =>
    rw [Finset.sum_range_succ, ih, if_pos (by omega)]
    omega

variable {p : ℕ}

theorem add_area {X : Path (2*p) p} {Y : Path (2*p) (p+1)} {j : ℕ}
    (h : X.AddAt Y j) (hj : j ≤ p) : Y.area = X.rev.area + (p-j) := by
  have e : X.rev.area = X.area := X.rev_depth 0
  rw [e]
  have ey := Y.area_aux
  simp only [h _, Finset.sum_add_distrib, count_above (2*p) j (by omega)] at ey
  have g : (∑ i ∈ Finset.range (2*p+1), (i-(2*p+1-(p+1)))) =
      (∑ i ∈ Finset.range (2*p+1), (i-(2*p+1-p))) + p := by
    have e' (i : ℕ) : i-(2*p+1-(p+1)) = (i-(2*p+1-p)) + (if p < i then 1 else 0) := by
      split_ifs <;> omega
    simp only [e', Finset.sum_add_distrib, count_above (2*p) p (by omega),
      show 2*p-p = p by omega]
  have := X.area_aux
  omega

theorem tail_uniform (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (R : Path (2*p) (p+1) → ℝ), Tail (2*p) (p+1) R →
      ∀ t : ℝ, 0 < t → ∀ j ≤ p, ∀ (X : Path (2*p) p) (Y : Path (2*p) (p+1)),
      X.AddAt Y j →
      t^(p-j) * (flow _ _ t *ᵥ R) Y ≤ C * (flow _ _ t *ᵥ R) X.rev := by
  obtain ⟨C,hc,h⟩ := flow_lb (2*p) (p+1)
  let D := max 1 ((Fintype.card (Path (2*p) (p+1)) : ℝ) * C)
  have hd : 1 ≤ D := le_max_left _ _
  refine ⟨D^(p+1), one_le_pow₀ hd, ?_⟩
  intro R hr t ht j hj X Y hy
  have hn : Near (p+1) Y X.rev := fun i =>
    le_trans ((Nat.sub_le _ _).trans (X.rev.lim i)) (le_max_left _ _)
  have g := tail_est (by omega) (by omega) h hc hd (le_max_right _ _) p
    (add_beats hy hj) hn hr ht
  rw [add_area hy hj, pow_add, mul_assoc, mul_left_comm (D^(p+1))] at g
  exact le_of_mul_le_mul_left g (pow_pos ht _)

end Path

end Lidstone

/-!
## Construction of the auxiliary spline

Evaluate an insertion between the forward and backward flows. The
commutator computes its derivative and the dual pairing gives a common
positive normalization on all cells.
-/

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

namespace Path

open Matrix
variable {d q : ℕ}

variable {e : ℕ}

noncomputable def pairing (L : Path d q → ℝ) (R : Path d e → ℝ)
    (a b : ℝ) (H : Matrix (Path d q) (Path d e) ℝ) (t : ℝ) : ℝ :=
  (L ᵥ* flow _ _ (t-a)) ⬝ᵥ (H *ᵥ (flow _ _ (b-t) *ᵥ R))

theorem dot_deriv {α : Type} [Fintype α] {u v : ℝ → α → ℝ}
    {u' v' : α → ℝ} {t : ℝ}
    (hu : ∀ i, HasDerivAt (fun z => u z i) (u' i) t)
    (hv : ∀ i, HasDerivAt (fun z => v z i) (v' i) t) :
    HasDerivAt (fun z => u z ⬝ᵥ v z) (u' ⬝ᵥ v t + u t ⬝ᵥ v') t := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun i _ => (hu i).mul (hv i))

theorem deriv_left (L : Path d q → ℝ) (a t : ℝ) (i : Path d q) :
    HasDerivAt (fun z => (L ᵥ* flow _ _ (z-a)) i)
      ((L ᵥ* flow _ _ (t-a) ᵥ* run d q) i) t := by
  rw [vecMul_vecMul]
  unfold vecMul dotProduct
  apply HasDerivAt.fun_sum
  intro j _
  have g := (flow_deriv j i (t-a)).comp t ((hasDerivAt_id' t).sub_const a)
  rw [mul_one] at g
  exact g.const_mul _

theorem deriv_right (R : Path d e → ℝ) (b t : ℝ) (i : Path d e) :
    HasDerivAt (fun z => (flow _ _ (b-z) *ᵥ R) i)
      ((-(run d e *ᵥ flow _ _ (b-t) *ᵥ R)) i) t := by
  rw [mulVec_mulVec, ← flow_run, ← neg_mulVec]
  unfold mulVec dotProduct
  apply HasDerivAt.fun_sum
  intro j _
  have g := (flow_deriv i j (b-t)).comp t ((hasDerivAt_id' t).const_sub b)
  rw [mul_neg, mul_one] at g
  exact g.mul_const _

theorem pairing_deriv (L : Path d q → ℝ) (R : Path d e → ℝ) (a b : ℝ)
    (H : Matrix (Path d q) (Path d e) ℝ) (t : ℝ) :
    HasDerivAt (pairing L R a b H)
      (pairing L R a b (run d q * H - H * run d e) t) t := by
  have der : ∀ i, HasDerivAt (fun z => (H *ᵥ flow _ _ (b-z) *ᵥ R) i)
      ((H *ᵥ -(run d e *ᵥ flow _ _ (b-t) *ᵥ R)) i) t := by
    intro i
    apply HasDerivAt.fun_sum
    intro j _
    exact (deriv_right R b t j).const_mul _
  have g := dot_deriv (u := fun t => L ᵥ* flow _ _ (t-a))
    (v := fun t => H *ᵥ flow _ _ (b-t) *ᵥ R) (deriv_left L a t) der
  unfold pairing
  rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec _ (run _ _), sub_eq_add_neg]
  rw [mulVec_neg, dotProduct_neg] at g
  exact g

theorem pairing_a (L : Path d q → ℝ) (R : Path d e → ℝ)
    (a b : ℝ) (H : Matrix (Path d q) (Path d e) ℝ) :
    pairing L R a b H a = L ⬝ᵥ (H *ᵥ flow _ _ (b-a) *ᵥ R) := by
  simp only [pairing, sub_self, flow_zero, vecMul_one]

theorem pairing_b (L : Path d q → ℝ) (R : Path d e → ℝ)
    (a b : ℝ) (H : Matrix (Path d q) (Path d e) ℝ) :
    pairing L R a b H b = (L ᵥ* flow _ _ (b-a)) ⬝ᵥ (H *ᵥ R) := by
  simp only [pairing, sub_self, flow_zero, one_mulVec]

end Path

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

namespace Path

open Matrix
variable {d q : ℕ}

variable {p : ℕ}

theorem pairing_const (L : Path (2*p) p → ℝ) (R : Path (2*p) (p+1) → ℝ)
    (a b : ℝ) (hab : a < b) :
    pairing L R a b (dual p) b = pairing L R a b (dual p) a := by
  have g (t : ℝ) : HasDerivAt (pairing L R a b (dual p)) 0 t := by
    have h := pairing_deriv L R a b (dual p) t
    rw [run_dual, sub_self, show pairing L R a b 0 t = 0 by
      simp only [pairing, zero_mulVec, dotProduct_zero]] at h
    exact h
  obtain ⟨t,_,ht⟩ := exists_deriv_eq_slope _ hab
    (fun t _ => (g t).continuousAt.continuousWithinAt)
    (fun t _ => (g t).differentiableAt.differentiableWithinAt)
  rw [(g t).deriv] at ht
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp ht.symm).resolve_right (sub_ne_zero.mpr hab.ne'))

theorem dual_apply (R : Path (2*p) (p+1) → ℝ) (X : Path (2*p) p) :
    (dual p *ᵥ R) X = R X.rev := by
  rw [mulVec, dotProduct, Fintype.sum_eq_single X.rev]
  · simp [dual]
  · intro Y hy
    simp [dual, Ne.symm hy]

theorem add_apply {X : Path d q} {Y : Path d (q+1)} {j : ℕ} (h : X.AddAt Y j)
    (R : Path d (q+1) → ℝ) :
    (create d q j *ᵥ R) X = (-1:ℝ)^X.a j * R Y := by
  rw [mulVec, dotProduct, Fintype.sum_eq_single Y]
  · simp [create,h]
  · intro Z hz
    simp [create, show ¬ X.AddAt Z j from fun g => hz (g.unique h)]

theorem pair_sign (L : Path (2*p) p → ℝ) (R : Path (2*p) (p+1) → ℝ)
    (hL : ∀ i, 0 ≤ L i) (hR : ∀ i, 0 ≤ R i)
    {a b t : ℝ} (ht : t ∈ Icc a b) :
    0 ≤ (-1:ℝ)^p * pairing L R a b (create _ _ (2*p)) t := by
  have hl := left_nn hL (flow_nn (sub_nonneg.mpr ht.1))
  have hr := mat_nn (flow_nn (sub_nonneg.mpr ht.2)) hR
  rw [pairing, dotProduct, Finset.mul_sum]
  apply Finset.sum_nonneg
  intro X _
  rw [mul_left_comm]
  refine mul_nonneg (hl _) ?_
  rw [mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_nonneg
  intro Y _
  by_cases h : X.AddAt Y (2*p)
  · have : X.a (2*p) = p := h.gap.1.symm.trans (X.stop _ (by omega))
    rw [create, Matrix.of_apply, if_pos h, this, ← mul_assoc, ← pow_add, ← two_mul,
      pow_mul, neg_sq, one_pow, one_pow, one_mul]
    exact hr _
  · simp [create,h]

theorem pair_bound (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ L : Path (2*p) p → ℝ, (∀ i, 0 ≤ L i) →
      ∀ R : Path (2*p) (p+1) → ℝ, Tail (2*p) (p+1) R → ∀ a b : ℝ, a < b →
      ∀ j ≤ p, (b-a)^(p-j) * |pairing L R a b (create _ _ j) a| ≤
        C * pairing L R a b (dual p) a := by
  obtain ⟨C,hc,g⟩ := tail_uniform p hp
  refine ⟨C,hc,?_⟩
  intro L hL R hR a b hab j hj
  have ht := sub_pos.mpr hab
  let V := flow _ _ (b-a) *ᵥ R
  have hv : ∀ i, 0 ≤ V i := mat_nn (flow_nn ht.le) hR.nn
  rw [pairing_a, pairing_a, dotProduct, dotProduct]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (pow_nonneg ht.le _))
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro X _
  rw [abs_mul, abs_of_nonneg (hL _), mul_left_comm, mul_left_comm C, dual_apply]
  apply mul_le_mul_of_nonneg_left _ (hL X)
  by_cases e : ∃ Y, X.AddAt Y j
  · obtain ⟨Y,hy⟩ := e
    rw [add_apply hy, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (hv Y)]
    exact g R hR _ ht _ hj _ _ hy
  · have hzero : (create _ _ j *ᵥ V) X = 0 := by
      rw [mulVec, dotProduct]
      apply Finset.sum_eq_zero
      intro Y _
      simp [create, show ¬ X.AddAt Y j from fun h => e ⟨Y,h⟩]
    rw [hzero, abs_zero, mul_zero]
    exact mul_nonneg (le_trans zero_le_one hc) (hv _)

end Path

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

namespace Path

open Matrix
variable {d q : ℕ}

variable {p n : ℕ} {x : ℕ → ℝ}

noncomputable def prev (p n : ℕ) (x : ℕ → ℝ) : ℕ → Path (2*p) (p+1) → ℝ
  | 0 => Pi.single (terminal p) 1
  | k+1 => changeKnot _ _ *ᵥ (flow _ _ (x (n-k) - x (n-(k+1))) *ᵥ prev p n x k)

noncomputable def right (p n : ℕ) (x : ℕ → ℝ) (i : ℕ) := prev p n x (n-(i+1))

noncomputable def left (p : ℕ) (x : ℕ → ℝ) : ℕ → Path (2*p) p → ℝ
  | 0 => Pi.single (initial p) 1
  | i+1 => (left p x i ᵥ* flow _ _ (x (i+1) - x i)) ᵥ* changeKnot _ _

theorem right_last (p : ℕ) {i : ℕ} (hi : i+1 = n) :
    right p n x i = Pi.single (terminal p) 1 := by
  rw [right, show n-(i+1) = 0 by omega, prev]

theorem right_next (p : ℕ) {i : ℕ} (hi : i+1 < n) :
    right p n x i =
      changeKnot _ _ *ᵥ (flow _ _ (x (i+2) - x (i+1)) *ᵥ right p n x (i+1)) := by
  unfold right
  rw [show n-(i+1) = n-(i+2)+1 by omega, prev, show n-(n-(i+2)) = i+2 by omega,
    show n-(n-(i+2)+1) = i+1 by omega]

theorem right_tail (p : ℕ) (hx : ∀ i < n, x i < x (i+1)) (i : ℕ) (hi : i < n) :
    Tail (2*p) (p+1) (right p n x i) := by
  by_cases h : i+1 < n
  · rw [right_next p h]
    exact (right_tail p hx _ h).next (sub_pos.mpr (hx _ h))
  · rw [right_last p (by omega)]
    exact Tail.last (by omega)
termination_by n-i

theorem left_pos (p : ℕ) (hx : ∀ i < n, x i < x (i+1)) (i : ℕ) (hi : i < n) :
    ∀ Z, 0 ≤ left p x i Z := by
  induction i with
  | zero =>
    intro Z
    rw [left, Pi.single_apply]
    split <;> norm_num
  | succ i ih =>
    rw [left]
    have ht := sub_nonneg.mpr (hx i (by omega)).le
    exact left_nn (left_nn (ih (by omega)) (flow_nn ht)) change_nn

noncomputable def block (p n : ℕ) (x : ℕ → ℝ) (i : ℕ)
    (H : Matrix (Path (2*p) p) (Path (2*p) (p+1)) ℝ) : ℝ → ℝ :=
  pairing (left p x i) (right p n x i) (x i) (x (i+1)) H

noncomputable def scale (p n : ℕ) (x : ℕ → ℝ) := block p n x 0 (dual p) (x 0)

theorem scale_pos (hp : 1 ≤ p) (hn : 0 < n) (hx : ∀ i < n, x i < x (i+1)) :
    0 < scale p n x := by
  rw [scale, block, pairing_a, left, single_dotProduct, one_mul, dual_apply]
  exact (right_tail p hx 0 hn).positive (by omega) (by omega) (sub_pos.mpr (hx _ hn)) _

theorem block_match (p : ℕ) {i : ℕ} (hi : i+1 < n)
    (H : Matrix (Path (2*p) p) (Path (2*p) (p+1)) ℝ)
    (c : ℝ) (he : changeKnot (2*p) p * H = c • (H * changeKnot (2*p) (p+1))) :
    block p n x (i+1) H (x (i+1)) = c * block p n x i H (x (i+1)) := by
  rw [block, block, pairing_a, pairing_b, right_next _ hi, left,
    ← dotProduct_mulVec, mulVec_mulVec, he, Matrix.smul_mulVec, dotProduct_smul,
    ← mulVec_mulVec, smul_eq_mul]

theorem scale_eq (p : ℕ) (hx : ∀ i < n, x i < x (i+1)) {i : ℕ} (hi : i < n) :
    block p n x i (dual p) (x i) = scale p n x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [block_match p hi (dual p) 1 (by rw [one_smul, change_dual]), one_mul]
    rw [block, pairing_const _ _ _ _ (hx i (by omega))]
    exact ih (by omega)

end Path

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

namespace Path

open Matrix
variable {d q : ℕ}

variable {p n : ℕ} {x : ℕ → ℝ}

theorem block_zero_left (hp : 1 ≤ p) (i : ℕ) :
    block p n x i (create _ _ (2*p)) (x i) = 0 := by
  rw [block, pairing_a]
  cases i with
  | zero =>
    rw [left, single_dotProduct, mulVec, dotProduct]
    simp [create_initial (le_refl (2*p)) (by omega : p ≤ 2*p), show 2*p ≠ p by omega]
  | succ i =>
    rw [left, ← dotProduct_mulVec, mulVec_mulVec, (change_zero (2*p) p (by omega)).1,
      zero_mulVec, dotProduct_zero]

theorem block_zero_right (hp : 1 ≤ p) {i : ℕ} (hi : i < n) :
    block p n x i (create _ _ (2*p)) (x (i+1)) = 0 := by
  rw [block, pairing_b]
  by_cases h : i+1 < n
  · rw [right_next p h, mulVec_mulVec, (change_zero (2*p) p (by omega)).2,
      zero_mulVec, dotProduct_zero]
  · rw [right_last p (by omega)]
    have hzero : create (2*p) p (2*p) *ᵥ Pi.single (terminal p) (1:ℝ) = 0 := by
      funext X
      rw [mulVec, dotProduct_single, create_terminal (le_refl _) (by omega), zero_mul]
      rfl
    rw [hzero, dotProduct_zero]

theorem block_initial (p n : ℕ) (x : ℕ → ℝ) {j : ℕ} (hj : j ≤ 2*p) (hlo : p ≤ j) :
    block p n x 0 (create _ _ j) (x 0) = if j = p then scale p n x else 0 := by
  rw [scale, block, block, pairing_a, pairing_a, left, single_dotProduct, single_dotProduct]
  split_ifs with h
  · simp only [mulVec, dotProduct, create_initial hj hlo, if_pos h]
  · simp [mulVec, dotProduct, create_initial hj hlo, h]

noncomputable def wave (p n : ℕ) (x : ℕ → ℝ) (i k : ℕ) (t : ℝ) : ℝ :=
  if k ≤ 2*p then
    (-1:ℝ)^i * (-1:ℝ)^p * (-1:ℝ)^k *
      block p n x i (create _ _ (2*p-k)) t / scale p n x
  else 0

theorem wave_deriv (p n : ℕ) (x : ℕ → ℝ) (i k : ℕ) (t : ℝ) :
    HasDerivAt (wave p n x i k) (wave p n x i (k+1) t) t := by
  change HasDerivAt (fun z => wave p n x i k z) _ _
  by_cases hk : k ≤ 2*p
  · have der := pairing_deriv (left p x i) (right p n x i) (x i) (x (i+1))
      (create (2*p) p (2*p-k)) t
    rw [run_create _ _ (by omega)] at der
    have e := (der.const_mul ((-1:ℝ)^i * (-1:ℝ)^p * (-1:ℝ)^k)).div_const (scale p n x)
    simp only [wave, if_pos hk, block]
    rcases eq_or_lt_of_le hk with h|h
    · subst k
      simp only [Nat.sub_self, if_true, if_neg (show ¬2*p+1 ≤ 2*p by omega),
        show pairing (left p x i) (right p n x i) (x i) (x (i+1)) 0 t = 0 by
          simp [pairing], mul_zero, zero_div] at e ⊢
      exact e
    · rw [if_neg (by omega : ¬ 2*p-k = 0), Nat.sub_sub] at e
      rw [if_pos (by omega : k+1 ≤ 2*p), pow_succ]
      convert e using 1 <;> first | rfl | simp only [pairing, Matrix.neg_mulVec, dotProduct_neg] <;> ring
  · simp only [wave, if_neg hk, if_neg (by omega : ¬k+1 ≤ 2*p)]
    exact hasDerivAt_const _ _

end Path

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

/-- Cellwise jets of the alternating even-degree null spline. -/
structure WaveData (p n : ℕ) (x : ℕ → ℝ) (S : ℕ → ℕ → ℝ → ℝ) (C : ℝ) : Prop where
  deriv : ∀ i < n, ∀ k t, HasDerivAt (S i k) (S i (k+1) t) t
  top : ∀ i < n, ∀ t, S i (2*p+1) t = 0
  zero : ∀ i < n, S i 0 (x i) = 0 ∧ S i 0 (x (i+1)) = 0
  glue : ∀ i, i+1 < n → ∀ k < 2*p, S (i+1) k (x (i+1)) = S i k (x (i+1))
  start : ∀ k ≤ p, S 0 k (x 0) = if k = p then 1 else 0
  bound : ∀ i < n, ∀ j ≤ p, (x (i+1) - x i)^j * |S i (p+j) (x i)| ≤ C
  sign : ∀ i < n, ∀ t ∈ Icc (x i) (x (i+1)), 0 ≤ (-1:ℝ)^i * S i 0 t

theorem sign_sq (i : ℕ) : (-1:ℝ)^i * (-1:ℝ)^i = 1 := by
  rw [← mul_pow]
  simp

namespace Path

theorem construct (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n > 0, ∀ x : ℕ → ℝ, (∀ i < n, x i < x (i+1)) →
      ∃ S, WaveData p n x S C := by
  obtain ⟨C, hc, hb⟩ := pair_bound p hp
  refine ⟨C, hc, ?_⟩
  intro n hn x hx
  have hs := scale_pos hp hn hx
  refine ⟨wave p n x, fun i _ => wave_deriv p n x i, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _ t
    simp [wave]
  · intro i hi
    simp only [wave, Nat.zero_le, if_true, Nat.sub_zero, block_zero_left hp,
      block_zero_right hp hi, mul_zero, zero_div, and_self]
  · intro i hi k hk
    by_cases hk0 : k = 0
    · subst k
      simp [wave, block_zero_left hp, block_zero_right hp (show i < n by omega)]
    · have hc' := change_create (2*p) p (by omega : 1 ≤ 2*p-k) (by omega)
      have he := block_match (x := x) p hi (create _ _ (2*p-k)) (-1)
        (by simpa using hc')
      simp only [wave, if_pos hk.le, he, pow_succ]
      ring
  · intro k hk
    simp only [wave, if_pos (show k ≤ 2*p by omega), pow_zero, one_mul,
      block_initial p n x (by omega : 2*p-k ≤ 2*p) (by omega)]
    by_cases he : k = p
    · subst k
      rw [if_pos (by omega : 2*p-p = p), if_pos rfl, sign_sq, one_mul, div_self hs.ne']
    · simp [he, show 2*p-k ≠ p by omega]
  · intro i hi j hj
    have g := hb (left p x i) (left_pos p hx _ hi)
      (right p n x i) (right_tail p hx _ hi) _ _ (hx i hi) (2*p-(p+j)) (by omega)
    rw [show p-(2*p-(p+j)) = j by omega] at g
    have he := scale_eq p hx hi
    unfold block at he
    rw [he] at g
    simp only [wave, if_pos (show p+j ≤ 2*p by omega), abs_div, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, abs_of_pos hs, ← mul_div_assoc]
    exact (div_le_iff₀ hs).mpr g
  · intro i hi t ht
    have e := pair_sign _ _ (left_pos p hx _ hi) (right_tail p hx _ hi).nn ht
    simp only [wave, Nat.zero_le, if_true, Nat.sub_zero, pow_zero, mul_one, ← mul_div_assoc,
      ← mul_assoc, sign_sq, one_mul, block]
    exact div_nonneg e hs.le

end Path

end Lidstone

/-!
## A lower bound on the signed mass on each interval

The alternating quadratic expression in complementary derivatives is
constant by telescoping. A Markov estimate for derivative chains turns
this identity into a lower bound for the primitive.
-/

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {p n : ℕ} {x : ℕ → ℝ} {S : ℕ → ℕ → ℝ → ℝ} {C : ℝ}

noncomputable def energy (p : ℕ) (F : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2*p+1), (-1:ℝ)^j * F j t * F (2*p-j) t

theorem WaveData.energy_deriv (h : WaveData p n x S C) {i : ℕ} (hi : i < n) (t : ℝ) :
    HasDerivAt (energy p (S i)) 0 t := by
  let D (j : ℕ) := (-1:ℝ)^j * S i j t * S i (2*p-j+1) t
  have he : (∑ j ∈ Finset.range (2*p+1),
      ((-1:ℝ)^j * S i (j+1) t * S i (2*p-j) t + D j)) = 0 := by
    have aux (j : ℕ) (hj : j ∈ Finset.range (2*p+1)) :
        (-1:ℝ)^j * S i (j+1) t * S i (2*p-j) t + D j = D j - D (j+1) := by
      have := Finset.mem_range.mp hj
      by_cases hje : j = 2*p
      · subst j
        simp [D, h.top _ hi]
      · dsimp only [D]
        rw [show 2*p-(j+1)+1 = 2*p-j by omega, pow_succ]
        ring
    rw [Finset.sum_congr rfl aux, Finset.sum_range_sub']
    simp [D, h.top _ hi]
  rw [← he]
  unfold energy
  apply HasDerivAt.fun_sum
  intro j _
  exact ((h.deriv i hi j t).const_mul _).mul (h.deriv i hi (2*p-j) t)

theorem WaveData.energy_start (h : WaveData p n x S C) :
    energy p (S 0) (x 0) = (-1:ℝ)^p := by
  unfold energy
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_range.mpr (by omega))]
  · simp [show 2*p-p = p by omega, h.start p le_rfl]
  · intro j hj hne
    rcases lt_or_gt_of_ne hne with hl|hl
    · simp [h.start j hl.le, hne]
    · have := Finset.mem_range.mp hj
      simp [h.start _ (by omega : 2*p-j ≤ p), show 2*p-j ≠ p by omega]

theorem WaveData.energy_left (h : WaveData p n x S C) (hx : ∀ i < n, x i < x (i+1))
    {i : ℕ} (hi : i < n) : energy p (S i) (x i) = (-1:ℝ)^p := by
  induction i with
  | zero => exact h.energy_start
  | succ i ih =>
    have h0 : i < n := by omega
    have match' : energy p (S (i+1)) (x (i+1)) = energy p (S i) (x (i+1)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have := Finset.mem_range.mp hj
      by_cases hz : j = 0 ∨ j = 2*p
      · rcases hz with rfl | rfl <;> simp [(h.zero _ hi).1, (h.zero _ h0).2]
      rw [h.glue _ hi j (by omega), h.glue _ hi (2*p-j) (by omega)]
    obtain ⟨t,_,ht⟩ := exists_deriv_eq_slope _ (hx i h0)
      (fun t _ => (h.energy_deriv h0 t).continuousAt.continuousWithinAt)
      (fun t _ => (h.energy_deriv h0 t).differentiableAt.differentiableWithinAt)
    rw [(h.energy_deriv h0 t).deriv] at ht
    exact match'.trans ((sub_eq_zero.mp ((div_eq_zero_iff.mp ht.symm).resolve_right
      (sub_ne_zero.mpr (hx i h0).ne'))).trans (ih h0))

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {p n : ℕ} {x : ℕ → ℝ} {S : ℕ → ℕ → ℝ → ℝ} {C : ℝ}

variable {F : ℕ → ℝ → ℝ} {a b M : ℝ}

theorem chain_small (hd : ∀ j t, HasDerivAt (F j) (F (j+1) t) t) (j : ℕ)
    (hab : a < b) (hb : ∀ t ∈ Icc a b, |F 0 t| ≤ M) :
    ∃ u ∈ Icc a b, (b-a)^j * |F j u| ≤ (6:ℝ)^(j*j) * M := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (hb a (left_mem_Icc.mpr hab.le))
  induction j generalizing a b with
  | zero => exact ⟨a, left_mem_Icc.mpr hab.le, by simpa using hb a (left_mem_Icc.mpr hab.le)⟩
  | succ j ih =>
    let c := a + (b-a)/3
    let e := b - (b-a)/3
    have ac : a < c := by dsimp [c]; linarith
    have ce : c < e := by dsimp [c,e]; linarith
    have eb : e < b := by dsimp [e]; linarith
    obtain ⟨s,hs,h1⟩ := ih ac (fun t h => hb t ⟨h.1, h.2.trans (ce.trans eb).le⟩)
    obtain ⟨t,ht,h2⟩ := ih eb (fun t h => hb t ⟨(ac.trans ce).le.trans h.1, h.2⟩)
    have st := hs.2.trans_lt (ce.trans_le ht.1)
    obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope _ st
      (fun t _ => (hd j t).continuousAt.continuousWithinAt)
      (fun t _ => (hd j t).differentiableAt.differentiableWithinAt)
    refine ⟨u, ⟨hs.1.trans hu.1.le, hu.2.le.trans ht.2⟩, ?_⟩
    rw [(hd j u).deriv] at he
    have hu' : (t-s)*|F (j+1) u| ≤ |F j s| + |F j t| := by
      rw [he, abs_div, abs_of_pos (sub_pos.mpr st), mul_div_cancel₀ _ (sub_pos.mpr st).ne',
        abs_sub_comm]
      exact abs_sub _ _
    have hu'' : (b-a)*|F (j+1) u| ≤ 3*(|F j s| + |F j t|) := by
      calc
        _ ≤ 3*(t-s)*|F (j+1) u| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          have := hs.2
          have := ht.1
          dsimp [c,e] at *
          linarith
        _ ≤ _ := by rw [mul_assoc]; gcongr
    have pow1 : (b-a)^j = (3:ℝ)^j * (c-a)^j := by
      rw [← mul_pow]; congr 1; dsimp [c]; ring
    have hp : 0 ≤ b-a := sub_nonneg.mpr hab.le
    calc
      _ = (b-a)^j * ((b-a) * |F (j+1) u|) := by rw [pow_succ, mul_assoc]
      _ ≤ (b-a)^j * (3*(|F j s| + |F j t|)) := by gcongr
      _ = 3 * 3^j * ((c-a)^j * |F j s| + (b-e)^j * |F j t|) := by
        rw [mul_left_comm, mul_add, pow1, show c-a = b-e by dsimp [c,e]; ring]
        ring
      _ ≤ 3 * 3^j * ((6:ℝ)^(j*j) * M + 6^(j*j) * M) := by gcongr
      _ = 6 * 3^j * 6^(j*j) * M := by ring
      _ ≤ 6 * 6^j * 6^(j*j) * M := by gcongr <;> norm_num
      _ = 6^(1+j+j*j) * M := by simp only [pow_add, pow_one]
      _ ≤ _ := by gcongr <;> norm_num <;> nlinarith

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {p n : ℕ} {x : ℕ → ℝ} {S : ℕ → ℕ → ℝ → ℝ} {C : ℝ}

variable {F : ℕ → ℝ → ℝ} {a b M : ℝ}

theorem chain_lift (hd : ∀ j t, HasDerivAt (F j) (F (j+1) t) t)
    (j : ℕ) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    {k : ℕ} {A B : ℝ} (hb : 0 ≤ B)
    (h1 : (b-a)^k * |F j s| ≤ A)
    (h2 : ∀ u ∈ Icc a b, (b-a)^(k+1) * |F (j+1) u| ≤ B) :
    (b-a)^k * |F j t| ≤ A + B := by
  have hba := sub_nonneg.mpr (hs.1.trans hs.2)
  have hdiff : (b-a)^k * |F j t - F j s| ≤ B := by
    have hd' (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s < t) :
        (b-a)^k * |F j t - F j s| ≤ B := by
      obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope _ hst
        (fun z _ => (hd j z).continuousAt.continuousWithinAt)
        (fun z _ => (hd j z).differentiableAt.differentiableWithinAt)
      rw [(hd j u).deriv, eq_div_iff (sub_pos.mpr hst).ne'] at he
      rw [← he, abs_mul, abs_of_pos (sub_pos.mpr hst), mul_comm |F (j+1) u|, ← mul_assoc]
      apply le_trans _ (h2 u ⟨hs.1.trans hu.1.le, hu.2.le.trans ht.2⟩)
      rw [pow_succ]
      gcongr
      · exact ht.2
      · exact hs.1
    rcases lt_trichotomy s t with he|he|he
    · exact hd' _ _ hs ht he
    · simpa [he] using hb
    · rw [abs_sub_comm]; exact hd' _ _ ht hs he
  have ht' : |F j t| ≤ |F j s| + |F j t - F j s| := by
    simpa [add_comm] using (abs_add_le (F j s) (F j t - F j s))
  exact (mul_le_mul_of_nonneg_left ht' (pow_nonneg hba k)).trans
    (by rw [mul_add]; exact add_le_add h1 hdiff)

noncomputable def mark (d : ℕ) : ℝ := ((d:ℝ)+1)*6^(d*d)

theorem mark_ge (d : ℕ) : 1 ≤ mark d := by
  exact one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by norm_num))

theorem markov_chain {d : ℕ} (hd : ∀ j t, HasDerivAt (F j) (F (j+1) t) t)
    (hz : ∀ t, F (d+1) t = 0) (hab : a < b)
    (hb : ∀ t ∈ Icc a b, |F 0 t| ≤ M) (j : ℕ) (hj : j ≤ d) (t : ℝ) (ht : t ∈ Icc a b) :
    (b-a)^j * |F j t| ≤ mark d * M := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (hb a (left_mem_Icc.mpr hab.le))
  let A := (6:ℝ)^(d*d)*M
  have ha : 0 ≤ A := by unfold A; positivity
  have all (k : ℕ) (hk : k ≤ d+1) : ∀ u ∈ Icc a b,
      (b-a)^k * |F k u| ≤ ((d+1-k : ℕ):ℝ) * A := by
    induction hk using Nat.decreasingInduction with
    | self =>
      intro u _
      simp [hz]
    | of_succ k hk ih =>
      obtain ⟨v,hv,hv'⟩ := chain_small hd k hab hb
      have hle : (6:ℝ)^(k*k)*M ≤ A := by
        unfold A
        gcongr <;> first | omega | norm_num
      intro u hu
      have g := chain_lift hd k hv hu (mul_nonneg (Nat.cast_nonneg _) ha)
        (hv'.trans hle) ih
      rw [show d+1-k = d+1-(k+1)+1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        add_comm]
      exact g
  refine (all j (by omega) t ht).trans ?_
  rw [mark, mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ha
  exact_mod_cast (show d+1-j ≤ d+1 by omega)

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {p n : ℕ} {x : ℕ → ℝ} {S : ℕ → ℕ → ℝ → ℝ} {C : ℝ}

theorem WaveData.bound_all (h : WaveData p n x S C) (hC : 0 ≤ C)
    (hx : ∀ i < n, x i < x (i+1)) {i : ℕ} (hi : i < n)
    (j : ℕ) (hj : j ≤ p) {t : ℝ} (ht : t ∈ Icc (x i) (x (i+1))) :
    (x (i+1)-x i)^j * |S i (p+j) t| ≤ ((p:ℝ)+1)*C := by
  have all (k : ℕ) (hk : k ≤ p+1) : ∀ u ∈ Icc (x i) (x (i+1)),
      (x (i+1)-x i)^k * |S i (p+k) u| ≤ ((p+1-k : ℕ):ℝ) * C := by
    induction hk using Nat.decreasingInduction with
    | self =>
      intro u _
      simp [show p+(p+1) = 2*p+1 by omega, h.top _ hi]
    | of_succ k hk ih =>
      intro u hu
      have g := chain_lift (h.deriv i hi) (p+k) (left_mem_Icc.mpr (hx i hi).le) hu
        (mul_nonneg (Nat.cast_nonneg _) hC) (h.bound _ hi k (by omega)) ih
      rw [show p+1-k = p+1-(k+1)+1 by omega, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, add_comm _ C]
      exact g
  refine (all j (by omega) t ht).trans (mul_le_mul_of_nonneg_right ?_ hC)
  exact_mod_cast (show p+1-j ≤ p+1 by omega)

theorem WaveData.primitive (h : WaveData p n x S C)
    (hx : ∀ i < n, x i < x (i+1)) {i : ℕ} (hi : i < n) :
    ∃ F : ℕ → ℝ → ℝ, (∀ j t, HasDerivAt (F j) (F (j+1) t) t) ∧
      (∀ j, F (j+1) = S i j) ∧ F 0 (x i) = 0 ∧
      (∀ t ∈ Icc (x i) (x (i+1)), |F 0 t| ≤ (-1:ℝ)^i * F 0 (x (i+1))) := by
  let A := fun t : ℝ => ∫ v in x i..t, S i 0 v
  have hc : Continuous (S i 0) := continuous_iff_continuousAt.mpr
    (fun t => (h.deriv _ hi 0 t).continuousAt)
  have hd (t : ℝ) : HasDerivAt A (S i 0 t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have h0 : A (x i) = 0 := by simp [A]
  have hm : MonotoneOn (fun t => (-1:ℝ)^i * A t) (Icc (x i) (x (i+1))) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ => ((hd t).const_mul _).continuousAt.continuousWithinAt)
      (fun t _ => ((hd t).const_mul _).hasDerivWithinAt)
      (fun t ht => h.sign i hi t (interior_subset ht))
  refine ⟨fun j => Nat.casesOn j A (S i), ?_, fun j => rfl, h0, ?_⟩
  · rintro (_ | j) t
    · exact hd t
    · exact h.deriv _ hi j t
  · intro t ht
    have h1 := hm (left_mem_Icc.mpr (hx i hi).le) ht ht.1
    dsimp only at h1
    rw [h0, mul_zero] at h1
    have eq : |A t| = (-1:ℝ)^i * A t := by
      simpa [abs_mul] using (abs_of_nonneg h1)
    change |A t| ≤ (-1:ℝ)^i * A _
    rw [eq]
    exact hm ht (right_mem_Icc.mpr (hx i hi).le) ht.2

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {p n : ℕ} {x : ℕ → ℝ} {S : ℕ → ℕ → ℝ → ℝ} {C : ℝ}

noncomputable def lower (p : ℕ) : ℝ :=
  1 / (((2*p+1 : ℕ):ℝ) * mark (2*p+1))

theorem lower_pos (p : ℕ) : 0 < lower p :=
  div_pos one_pos (mul_pos (by positivity) (lt_of_lt_of_le one_pos (mark_ge _)))

theorem WaveData.large (h : WaveData p n x S C) (hx : ∀ i < n, x i < x (i+1))
    {i : ℕ} (hi : i < n) :
    ∃ A : ℝ → ℝ, (∀ t, HasDerivAt A (S i 0 t) t) ∧ A (x i) = 0 ∧
      lower p * (x (i+1)-x i)^(p+1) ≤ (-1:ℝ)^i * A (x (i+1)) := by
  obtain ⟨F,hd,he,h0,hb⟩ := h.primitive hx hi
  refine ⟨F 0, ?_, h0, ?_⟩
  · intro t
    rw [← he 0]
    exact hd _ _
  let M := (-1:ℝ)^i * F 0 (x (i+1))
  let w := x (i+1)-x i
  let D := mark (2*p+1)
  let N := ((2*p+1:ℕ):ℝ)
  have hm : 0 ≤ M := (abs_nonneg _).trans (hb _ (left_mem_Icc.mpr (hx i hi).le))
  have hw : 0 < w := sub_pos.mpr (hx i hi)
  have hn : 1 ≤ N := by unfold N; exact_mod_cast (show 1 ≤ 2*p+1 by omega)
  have hD : 1 ≤ D := mark_ge _
  have bound (j : ℕ) (hj : j ≤ 2*p) : w^(j+1) * |S i j (x i)| ≤ D * M := by
    rw [← he j]
    exact markov_chain hd (d := 2*p+1) (by rw [he]; exact h.top i hi)
      (hx _ hi) hb _ (by omega) _ (left_mem_Icc.mpr (hx _ hi).le)
  have hs : w^(p+1) * w^(p+1) ≤ N * ((D*M)*(D*M)) := by
    have e := h.energy_left hx hi
    have e' : |energy p (S i) (x i)| = 1 := by rw [e, abs_pow, abs_neg, abs_one, one_pow]
    calc
      _ = w^(2*p+2) * |energy p (S i) (x i)| := by
        rw [e', mul_one, ← pow_add, show p+1+(p+1) = 2*p+2 by omega]
      _ ≤ ∑ j ∈ Finset.range (2*p+1),
          w^(2*p+2) * |(-1:ℝ)^j * S i j (x i) * S i (2*p-j) (x i)| := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ∑ _j ∈ Finset.range (2*p+1), (D*M)*(D*M) := by
        apply Finset.sum_le_sum
        intro j hj
        have := Finset.mem_range.mp hj
        simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        rw [show 2*p+2 = j+1+(2*p-j+1) by omega, pow_add, mul_mul_mul_comm]
        exact mul_le_mul (bound j (by omega)) (bound (2*p-j) (by omega)) (by positivity)
          (mul_nonneg (by linarith) hm)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hh : w^(p+1) ≤ N*(D*M) := by
    have hd0 : 0 ≤ D := by linarith
    have hn0 : 0 ≤ N := by linarith
    have g : D*M ≤ N*(D*M) := le_mul_of_one_le_left (by positivity) hn
    have g' := mul_le_mul_of_nonneg_left g (show 0 ≤ N*(D*M) by positivity)
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq, sq]
    exact hs.trans (by rw [← mul_assoc]; exact g')
  change 1 / (N*D) * w^(p+1) ≤ M
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
  exact hh.trans_eq (by ring)

end Lidstone

/-!
## Alternating samples

The error data below only have matching derivatives through order 2p.
This permits odd reflection without any conditions on the function
outside the interpolation interval.
-/

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {p n : ℕ} {x : ℕ → ℝ} {S E : ℕ → ℕ → ℝ → ℝ} {B C h : ℝ}

structure Grid (n : ℕ) (x : ℕ → ℝ) (h : ℝ) : Prop where
  pos : 0 < n
  step : ∀ i < n, x i < x (i+1)
  mesh : ∀ i < n, x (i+1) - x i ≤ h

structure Frame (p n : ℕ) (x : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ) (B : ℝ) : Prop where
  deriv : ∀ i < n, ∀ k ≤ 2*p+1, ∀ t ∈ Icc (x i) (x (i+1)),
    HasDerivWithinAt (E i k) (E i (k+1) t) (Icc (x i) (x (i+1))) t
  zero : ∀ i < n, E i 0 (x i) = 0 ∧ E i 0 (x (i+1)) = 0
  glue : ∀ i, i+1 < n → ∀ k ≤ 2*p, E (i+1) k (x (i+1)) = E i k (x (i+1))
  top : ∀ i < n, ∀ t ∈ Icc (x i) (x (i+1)), |E i (2*p+2) t| ≤ B

theorem Grid.hpos (g : Grid n x h) : 0 < h :=
  (sub_pos.mpr (g.step _ g.pos)).trans_le (g.mesh _ g.pos)

theorem Grid.lt (g : Grid n x h) {i j : ℕ} (hij : i < j) (hj : j ≤ n) : x i < x j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le (show i ≤ j by omega) with he|he
    · subst i
      exact g.step _ hj
    · exact (ih he (by omega)).trans (g.step _ hj)

theorem Grid.le (g : Grid n x h) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : x i ≤ x j := by
  rcases eq_or_lt_of_le hij with rfl|hlt
  · exact le_rfl
  · exact (g.lt hlt hj).le

theorem Grid.cover (g : Grid n x h) {t : ℝ} (ht : t ∈ Icc (x 0) (x n)) :
    ∃ i < n, t ∈ Icc (x i) (x (i+1)) := by
  obtain ⟨i,hi⟩ := spline_mesh_cover g.pos (fun j : Fin (n+1) => x j.val) ht
  exact ⟨i.val, i.isLt, hi⟩

theorem Grid.sub (g : Grid n x h) {i : ℕ} (hi : i < n) :
    Icc (x i) (x (i+1)) ⊆ Icc (x 0) (x n) :=
  Icc_subset_Icc (g.le (Nat.zero_le _) hi.le) (g.le hi le_rfl)

theorem Grid.width (g : Grid n x h) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    x j - x i ≤ ((j-i : ℕ):ℝ)*h := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rw [show j+1-i = (j-i)+1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith [ih (by omega), g.mesh _ hj]

theorem Grid.glue (g : Grid n x h) (J : ℕ → ℕ → ℝ → ℝ)
    (hm : ∀ i, i+1 < n → ∀ k ≤ p, J (i+1) k (x (i+1)) = J i k (x (i+1)))
    (hd : ∀ i < n, ∀ k < p, ∀ t ∈ Icc (x i) (x (i+1)),
      HasDerivWithinAt (J i k) (J i (k+1) t) (Icc (x i) (x (i+1))) t) :
    ∃ G : ℕ → ℝ → ℝ,
      (∀ k ≤ p, ∀ i < n, ∀ t ∈ Icc (x i) (x (i+1)), G k t = J i k t) ∧
      (∀ k < p, ContinuousOn (G k) (Icc (x 0) (x n))) ∧
      (∀ k < p, ∀ t ∈ Ioo (x 0) (x n), HasDerivAt (G k) (G (k+1) t) t) := by
  have hmatch (k : ℕ) (hk : k ≤ p) (i j : ℕ) (hi : i < n) (hj : j < n)
      (t : ℝ) (hti : t ∈ Icc (x i) (x (i+1))) (htj : t ∈ Icc (x j) (x (j+1))) :
      J i k t = J j k t := by
    wlog he : i ≤ j generalizing i j
    · exact (this j i hj hi htj hti (le_of_not_ge he)).symm
    rcases eq_or_lt_of_le he with rfl|hl
    · rfl
    have hle : x j ≤ x (i+1) := htj.1.trans hti.2
    have he' : j = i+1 := by
      by_contra e
      exact (g.lt (show i+1 < j by omega) hj.le).not_ge hle
    subst j
    rw [le_antisymm hti.2 htj.1]
    exact (hm i hj k hk).symm
  obtain ⟨G, hg, hc, hd'⟩ := spline_glue_jets (m:=p) g.pos
    (fun j : Fin (n+1) => x j.val) (fun k j => J j.val k)
    (fun k hk i j => hmatch k hk i.val j.val i.isLt j.isLt)
    (fun k hk i => hd _ i.isLt _ hk)
  exact ⟨G, fun k hk i hi => hg k hk ⟨i,hi⟩, hc, hd'⟩

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {p n : ℕ} {x : ℕ → ℝ} {S E : ℕ → ℕ → ℝ → ℝ} {B C h : ℝ}

noncomputable def signal (S E : ℕ → ℕ → ℝ → ℝ) (w : ℝ) (i k : ℕ) (t : ℝ) :=
  S i k t + w * E i (k+1) t

theorem signal_data (hp : 1 ≤ p) (g : Grid n x h) (s : WaveData p n x S C)
    (e : Frame p n x E B) (w : ℝ) :
    ∃ G : ℕ → ℝ → ℝ,
      (∀ k ≤ p, ∀ i < n, ∀ t ∈ Icc (x i) (x (i+1)), G k t = signal S E w i k t) ∧
      (∀ k < p, ContinuousOn (G k) (Icc (x 0) (x n))) ∧
      (∀ k < p, ∀ t ∈ Ioo (x 0) (x n), HasDerivAt (G k) (G (k+1) t) t) := by
  apply g.glue
  · intro i hi k hk
    rw [signal, signal, s.glue _ hi _ (by omega), e.glue _ hi _ (by omega)]
  · intro i hi k hk t ht
    exact (s.deriv i hi k t).hasDerivWithinAt.add
      ((e.deriv i hi _ (by omega : k+1 ≤ 2*p+1) t ht).const_mul w)

theorem signal_start (g : Grid n x h) (s : WaveData p n x S C) (e : Frame p n x E B)
    (w : ℝ) {i : ℕ} (hi : i < n) :
    ∃ t ∈ Ioo (x i) (x (i+1)),
      lower p * (x (i+1)-x i)^p ≤ (-1:ℝ)^i * signal S E w i 0 t := by
  obtain ⟨A,hd,h0,hb⟩ := s.large g.step hi
  let F (t : ℝ) := A t + w * E i 0 t
  have der (t : ℝ) (ht : t ∈ Icc (x i) (x (i+1))) :
      HasDerivWithinAt F (signal S E w i 0 t) (Icc (x i) (x (i+1))) t :=
    (hd t).hasDerivWithinAt.add ((e.deriv _ hi _ (by omega) t ht).const_mul w)
  have inn (t : ℝ) (ht : t ∈ Ioo (x i) (x (i+1))) : HasDerivAt F (signal S E w i 0 t) t :=
    (der t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope F (g.step i hi)
    (fun z hz => (der z hz).continuousWithinAt)
    (fun z hz => (inn z hz).differentiableAt.differentiableWithinAt)
  refine ⟨t,ht,?_⟩
  rw [(inn t ht).deriv] at he
  rw [he]
  simp only [F, (e.zero _ hi).1, (e.zero _ hi).2, h0, mul_zero, add_zero, sub_zero]
  rw [← mul_div_assoc, le_div_iff₀ (sub_pos.mpr (g.step i hi)), mul_assoc, ← pow_succ]
  exact hb

theorem select_below {N : ℕ} {α : Type} [Nonempty α] (P : ℕ → α → Prop)
    (h : ∀ i < N, ∃ a, P i a) : ∃ y : ℕ → α, ∀ i < N, P i (y i) := by
  have h' : ∀ i, ∃ a, i < N → P i a := by
    intro i
    by_cases e : i < N
    · obtain ⟨a,ha⟩ := h i e
      exact ⟨a, fun _ => ha⟩
    exact ⟨Classical.arbitrary _, fun f => (e f).elim⟩
  exact Classical.axiomOfChoice h'

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {p n : ℕ} {x : ℕ → ℝ} {S E : ℕ → ℕ → ℝ → ℝ} {B C h : ℝ}

noncomputable def sizeAt (p k : ℕ) : ℝ := lower p / ((2:ℝ)^p)^k

theorem sizeAt_pos (p k : ℕ) : 0 < sizeAt p k :=
  div_pos (lower_pos _) (by positivity)

theorem sizeAt_step (p k : ℕ) : sizeAt p (k+1) * 2^p = sizeAt p k := by
  rw [sizeAt, sizeAt, pow_succ _ k]
  field_simp

theorem size_combine {k : ℕ} (hk : k < p) {a b c l : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ a+b) (hl : l ≤ c) (hl' : 0 ≤ l) :
    sizeAt p (k+1) * c^(p-(k+1)) * l ≤
      sizeAt p k * a^(p-k) + sizeAt p k * b^(p-k) := by
  have hc' := hl'.trans hl
  have hs := (sizeAt_pos p (k+1)).le
  have hs' := (sizeAt_pos p k).le
  calc
    _ ≤ sizeAt p (k+1) * c^(p-(k+1)) * c := by gcongr
    _ = sizeAt p (k+1) * c^(p-k) := by
      rw [mul_assoc, ← pow_succ, show p-(k+1)+1 = p-k by omega]
    _ ≤ sizeAt p (k+1) * (2*max a b)^(p-k) := by
      gcongr
      linarith [le_max_left a b, le_max_right a b]
    _ = sizeAt p (k+1) * 2^(p-k) * (max a b)^(p-k) := by rw [mul_pow, mul_assoc]
    _ ≤ sizeAt p (k+1) * 2^p * (max a b)^(p-k) := by gcongr <;> first | omega | norm_num
    _ ≤ _ := by
      rw [sizeAt_step]
      rcases le_total a b with h|h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)

def Witnesses (n p k : ℕ) (x : ℕ → ℝ) (f y : ℕ → ℝ) : Prop :=
  (∀ i, i+k < n → y i ∈ Ioo (x i) (x (i+k+1))) ∧
  (∀ i, i+k+1 < n → y i < y (i+1)) ∧
  ∀ i, i+k < n → sizeAt p k * (x (i+k+1) - x i)^(p-k) ≤ (-1:ℝ)^(i+k) * f i

theorem Witnesses.step (g : Grid n x h) {k : ℕ} (hk : k < p)
    {F F' : ℝ → ℝ} (hc : ContinuousOn F (Icc (x 0) (x n)))
    (hd : ∀ t ∈ Ioo (x 0) (x n), HasDerivAt F (F' t) t)
    {y : ℕ → ℝ} (hy : Witnesses n p k x (fun i => F (y i)) y) :
    ∃ z, Witnesses n p (k+1) x (fun i => F' (z i)) z := by
  obtain ⟨hmem,hlt,hb⟩ := hy
  have get (i : ℕ) (hi : i < n-(k+1)) :
      ∃ t, t ∈ Ioo (y i) (y (i+1)) ∧ F' t = (F (y (i+1)) - F (y i)) / (y (i+1)-y i) := by
    have hl := (g.le (Nat.zero_le i) (by omega)).trans (hmem i (by omega)).1.le
    have hr := (hmem (i+1) (by omega)).2.le.trans (g.le (by omega) le_rfl)
    have hsub := Ioo_subset_Ioo hl hr
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope F (hlt i (by omega))
      (hc.mono (Icc_subset_Icc hl hr))
      (fun u hu => (hd u (hsub hu)).differentiableAt.differentiableWithinAt)
    exact ⟨t,ht,(hd t (hsub ht)).deriv.symm.trans he⟩
  obtain ⟨z,hz⟩ := select_below _ get
  have hm (i : ℕ) (hi : i+(k+1) < n) := (hz i (by omega)).1
  refine ⟨z, ?_, ?_, ?_⟩
  · intro i hi
    have hu := (hmem (i+1) (by omega)).2
    rw [show i+1+k+1 = i+(k+1)+1 by omega] at hu
    exact ⟨(hmem i (by omega)).1.trans (hm i hi).1, (hm i hi).2.trans hu⟩
  · intro i hi
    exact (hm i (by omega)).2.trans (hm (i+1) (by omega)).1
  · intro i hi
    have h1 := hb i (by omega)
    have h2 := hb (i+1) (by omega)
    rw [show i+1+k = i+k+1 by omega, pow_succ] at h2
    have hle := (hmem (i+1) (by omega)).2
    rw [show i+1+k+1 = i+(k+1)+1 by omega] at hle
    have hgt := (hmem i (by omega)).1
    have e := hlt i (by omega)
    dsimp only at h1 h2 ⊢
    rw [(hz i (by omega)).2, ← mul_div_assoc, le_div_iff₀ (sub_pos.mpr e)]
    apply le_trans _ (show sizeAt p k * (x (i+k+1)-x i)^(p-k) +
        sizeAt p k * (x (i+k+1+1)-x (i+1))^(p-k) ≤ _ from ?_)
    · refine size_combine hk (sub_nonneg.mpr (g.le (by omega) (by omega)))
        (sub_nonneg.mpr (g.le (by omega) (by omega))) ?_ (by linarith) (sub_nonneg.mpr e.le)
      have hh := g.le (show i+1 ≤ i+k+1 by omega) (by omega)
      rw [show i+(k+1)+1 = i+k+1+1 by omega]
      linarith
    · rw [← Nat.add_assoc i k 1, pow_succ]
      linarith

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {p n : ℕ} {x : ℕ → ℝ} {S E : ℕ → ℕ → ℝ → ℝ} {B C h : ℝ}

theorem signal_peaks (hp : 1 ≤ p) (g : Grid n x h) (s : WaveData p n x S C)
    (e : Frame p n x E B) (w : ℝ) :
    ∃ y : ℕ → ℝ, (∀ i, i+1 < n-p → y i < y (i+1)) ∧
      ∀ i < n-p, ∃ l < n, y i ∈ Icc (x l) (x (l+1)) ∧
        sizeAt p p ≤ (-1:ℝ)^(i+p) * signal S E w l p (y i) := by
  obtain ⟨G,hg,hc,hd⟩ := signal_data hp g s e w
  have all (k : ℕ) (hk : k ≤ p) : ∃ y, Witnesses n p k x (fun i => G k (y i)) y := by
    induction k with
    | zero =>
      obtain ⟨y,hy⟩ := select_below _ (fun i hi => signal_start g s e w (i:=i) hi)
      refine ⟨y, fun i hi => (hy i hi).1, ?_, ?_⟩
      · intro i hi
        exact (hy i (by omega)).1.2.trans (hy (i+1) hi).1.1
      · intro i hi
        have ht := (hy i hi).1
        simp only [Nat.add_zero, hg 0 (by omega) i hi _ (Ioo_subset_Icc_self ht),
          sizeAt, pow_zero, div_one, Nat.sub_zero]
        exact (hy i hi).2
    | succ k ih =>
      obtain ⟨y,hy⟩ := ih (by omega)
      exact hy.step g hk (hc k hk) (hd k hk)
  obtain ⟨y,hm,hy,hb⟩ := all p le_rfl
  refine ⟨y, fun i hi => hy i (by omega), ?_⟩
  intro i hi
  have ht := hm i (by omega)
  obtain ⟨l,hl,he⟩ := g.cover
    ⟨(g.le (Nat.zero_le i) (by omega)).trans ht.1.le, ht.2.le.trans (g.le (by omega) le_rfl)⟩
  refine ⟨l,hl,he,?_⟩
  rw [← hg p le_rfl _ hl _ he]
  simpa using hb i (by omega)

end Lidstone

/-!
## Polar forms of local Taylor polynomials

Specializing one variable of a blossom reduces its degree by one.
All but the last jet cancel in its derivative with respect to the
expansion point. At a knot, one matching argument kills the last jet.
-/

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

namespace Polar

variable {L K : List ℝ} {F G : ℕ → ℝ} {a b c t : ℝ}

noncomputable def shift (n : ℕ) (a : ℝ) (F : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((((n:ℝ)+1)-(k:ℝ))*F k + a * F (k+1)) / ((n:ℝ)+1)

noncomputable def val (t : ℝ) : List ℝ → (ℕ → ℝ) → ℝ
  | [], F => F 0
  | s :: L, F => val t L (shift L.length (s-t) F)

theorem congr_jet (h : ∀ j ≤ L.length, F j = G j) : val t L F = val t L G := by
  induction L generalizing F G with
  | nil => exact h _ (by simp)
  | cons s L ih =>
    rw [val, val]
    apply ih
    intro j hj
    simp only [List.length_cons] at h
    rw [shift, shift, h j (by omega), h (j+1) (by omega)]

theorem swap_shift (n : ℕ) (a b : ℝ) (F : ℕ → ℝ) :
    shift n a (shift (n+1) b F) = shift n b (shift (n+1) a F) := by
  funext j
  simp only [shift, Nat.cast_add, Nat.cast_one]
  ring

theorem perm (h : L.Perm K) (t : ℝ) (F : ℕ → ℝ) :
    val t L F = val t K F := by
  induction h generalizing F with
  | nil => rfl
  | cons s h ih =>
    rw [val, val, h.length_eq, ih]
  | swap a b L =>
    rw [val, val, val, val, List.length_cons, List.length_cons, swap_shift]
  | trans h g ih ig => exact (ih F).trans (ig F)

theorem at_knot (ht : t ∈ L) (h : ∀ j < L.length, F j = G j) :
    val t L F = val t L G := by
  have hp := List.perm_cons_erase ht
  rw [perm hp, perm hp _ G, val, val]
  apply congr_jet
  intro j hj
  rw [hp.length_eq, List.length_cons] at h
  simp [shift, h j (by omega)]

theorem same (t : ℝ) (L : List ℝ) (h : ∀ s ∈ L, s = t) (F : ℕ → ℝ) :
    val t L F = F 0 := by
  induction L generalizing F with
  | nil => rfl
  | cons a L ih =>
    rw [val, ih (fun s hs => h s (List.mem_cons_of_mem _ hs)), shift, h a (by simp)]
    simp only [Nat.cast_zero, sub_zero, sub_self, zero_mul, add_zero]
    field_simp

theorem lin (L : List ℝ) (t a b : ℝ) (F G : ℕ → ℝ) :
    val t L (fun i => a * F i + b * G i) = a * val t L F + b * val t L G := by
  induction L generalizing F G with
  | nil => rfl
  | cons s L ih =>
    have he : shift L.length (s-t) (fun i => a * F i + b * G i) =
        fun j => a * shift L.length (s-t) F j + b * shift L.length (s-t) G j := by
      funext j
      simp only [shift]
      ring
    rw [val, val, val, he, ih]

theorem mix (L : List ℝ) (t a b u : ℝ) (F : ℕ → ℝ) :
    val t (((1-u)*a + u*b)::L) F =
      (1-u)*val t (a::L) F + u*val t (b::L) F := by
  rw [val, val, val, ← lin]
  congr 1
  funext j
  simp only [shift]
  ring

end Polar

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

namespace Polar

variable {L K : List ℝ} {F G : ℕ → ℝ} {a b c t : ℝ}

theorem choose_side (L : List ℝ) (F : ℕ → ℝ) (t s D : ℝ)
    (ha : a ≤ c) (hb : c ≤ b) (h : D ≤ s * val t (c::L) F) :
    D ≤ s * val t (a::L) F ∨ D ≤ s * val t (b::L) F := by
  rcases eq_or_lt_of_le (ha.trans hb) with e|e
  · have : a = c := le_antisymm ha (by linarith)
    exact Or.inl (this.symm ▸ h)
  let u := (c-a)/(b-a)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr e.le)
  have hu' : u ≤ 1 := (div_le_one (sub_pos.mpr e)).mpr (by linarith)
  have he : c = (1-u)*a + u*b := by
    dsimp [u]
    field_simp
    ring
  rw [he, mix] at h
  by_contra! hh
  have hlt := mul_le_mul_of_nonneg_left hh.1.le (sub_nonneg.mpr hu')
  rcases eq_or_lt_of_le hu with hz|hz
  · rw [← hz] at h
    linarith
  · have := add_lt_add_of_le_of_lt hlt (mul_lt_mul_of_pos_left hh.2 hz)
    linarith

theorem bound {D A M : ℝ} (hd : 0 < D) (ha : 0 ≤ A) (hm : 0 ≤ M)
    (hs : ∀ s ∈ L, |s-t| ≤ A * D)
    (hg : ∀ k ≤ L.length, D^k * |F k| ≤ M) :
    |val t L F| ≤ (1+A)^L.length * M := by
  induction L generalizing M F with
  | nil => simpa [val] using hg 0 (by simp)
  | cons s L ih =>
    rw [val, List.length_cons, pow_succ, mul_assoc]
    apply ih (by positivity) (fun z hz => hs z (List.mem_cons_of_mem s hz))
    intro j hj
    simp only [List.length_cons] at hg
    have hj' : (j:ℝ) ≤ L.length := by exact_mod_cast hj
    have hcoef : 0 ≤ (L.length:ℝ)+1 - j := by linarith
    have hcoef' : (L.length:ℝ)+1 - j ≤ (L.length:ℝ)+1 := by simp
    have hd' : 0 < (L.length:ℝ)+1 := by positivity
    rw [shift, abs_div, abs_of_pos hd', ← mul_div_assoc, div_le_iff₀ hd']
    apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg hd.le _))
    rw [mul_add, abs_mul, abs_mul, abs_of_nonneg hcoef, add_mul, add_mul, one_mul]
    apply add_le_add
    · rw [mul_left_comm, mul_comm M]
      exact mul_le_mul hcoef' (hg _ (by omega)) (by positivity) hd'.le
    · calc
        _ ≤ D^j * ((A*D) * |F (j+1)|) := by gcongr; exact hs s (by simp)
        _ = A * (D^(j+1) * |F (j+1)|) := by rw [pow_succ]; ring
        _ ≤ A * M := mul_le_mul_of_nonneg_left (hg _ (by omega)) ha
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by simp)

end Polar

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

namespace Polar

variable {L K : List ℝ} {F G : ℕ → ℝ} {a b c t : ℝ}

theorem deriv_val {J : ℕ → ℝ → ℝ} {I : Set ℝ} {D w : ℝ}
    (hl : 0 ≤ D) (hs : ∀ s ∈ L, |s-t| ≤ D)
    (hd : ∀ j < L.length, HasDerivWithinAt (J j) (J (j+1) t) I t)
    (he : HasDerivWithinAt (J L.length) w I t) :
    ∃ u, HasDerivWithinAt (fun x => val x L (fun j => J j x)) u I t ∧
      |u| ≤ D^L.length * |w| := by
  induction L generalizing J w with
  | nil => exact ⟨w, he, by simp⟩
  | cons s L ih =>
    simp only [List.length_cons] at hd he ⊢
    let G := fun k x => shift L.length (s-x) (fun j => J j x) k
    have aux (k : ℕ) (hk : k ≤ L.length) (v : ℝ)
        (hv : HasDerivWithinAt (J (k+1)) v I t) :
        HasDerivWithinAt (G k)
          (((((L.length:ℝ)+1)-k)*J (k+1) t + (-1 * J (k+1) t + (s-t)*v)) /
            ((L.length:ℝ)+1)) I t :=
      (((hd k (by omega)).const_mul _).add
        ((((hasDerivAt_id' t).hasDerivWithinAt (s := I)).const_sub s).mul hv)).div_const _
    have hg (k : ℕ) (hk : k < L.length) : HasDerivWithinAt (G k) (G (k+1) t) I t := by
      have h := aux k hk.le _ (hd (k+1) (by omega))
      convert h using 1 <;> first | rfl | simp only [G, shift, Nat.cast_add, Nat.cast_one]; ring
    have hw : HasDerivWithinAt (G L.length) ((s-t)*w/((L.length:ℝ)+1)) I t := by
      convert aux L.length le_rfl w he using 1 <;> first | rfl | ring
    obtain ⟨u,hu,hb⟩ := ih (fun a ha => hs _ (List.mem_cons_of_mem _ ha)) hg hw
    refine ⟨u,hu,hb.trans ?_⟩
    rw [pow_succ, mul_assoc, abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ)<L.length+1)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hl _)
    exact (div_le_self (by positivity) (by simp)).trans
      (mul_le_mul_of_nonneg_right (hs s (by simp)) (abs_nonneg _))

theorem diff {J : ℕ → ℝ → ℝ} {D W : ℝ} (hl : 0 ≤ D)
    (hs : ∀ x ∈ Icc a b, ∀ s ∈ L, |s-x| ≤ D)
    (hd : ∀ j ≤ L.length, ∀ x ∈ Icc a b, HasDerivWithinAt (J j) (J (j+1) x) (Icc a b) x)
    (he : ∀ x ∈ Icc a b, |J (L.length+1) x| ≤ W)
    {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    |val v L (fun j => J j v) - val u L (fun j => J j u)| ≤
      |v-u| * (D^L.length * W) := by
  let f := fun x => val x L (fun j => J j x)
  have g (x : ℝ) (hx : x ∈ Icc a b) :
      ∃ d, HasDerivWithinAt f d (Icc a b) x ∧ |d| ≤ D^L.length * W := by
    obtain ⟨d,hd',hb⟩ := deriv_val hl (hs x hx) (fun j hj => hd j hj.le x hx)
      (hd _ le_rfl x hx)
    exact ⟨d,hd',hb.trans (mul_le_mul_of_nonneg_left (he x hx) (pow_nonneg hl _))⟩
  apply abs_sub_le_of_deriv_bound (f := f) (a := a) (b := b) _ _ _ hu hv
  · intro x hx
    obtain ⟨_,hd',_⟩ := g _ hx
    exact hd'.continuousWithinAt
  · intro x hx
    obtain ⟨_,hd',_⟩ := g _ (Ioo_subset_Icc_self hx)
    exact (hd'.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt.differentiableWithinAt
  · intro x hx
    obtain ⟨d,hd',hb⟩ := g _ (Ioo_subset_Icc_self hx)
    rw [(hd'.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv]
    exact hb

end Polar

end Lidstone

/-!
## Transfer to the padded knot sequence

Insert p copies of the first sample, lift the remaining samples on the
refined sequence, then remove the inserted knots. Each removal gives
a choice between two neighboring windows by affinity. The separation
condition rules out a collision of consecutive samples.
-/

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {n p N r j i : ℕ} {x z : ℕ → ℝ} {h t a b D : ℝ}

noncomputable def window (z : ℕ → ℝ) (r p : ℕ) : List ℝ :=
  (List.range' (r+1) p).map z

theorem win_length (z : ℕ → ℝ) (r p : ℕ) : (window z r p).length = p := by
  simp [window]

theorem win_mem : t ∈ window z r p ↔ ∃ j, r < j ∧ j ≤ r+p ∧ z j = t := by
  simp only [window, List.mem_map, List.mem_range', one_mul]
  constructor
  · rintro ⟨j,⟨u,hu,hj⟩,ht⟩
    exact ⟨j, by omega, by omega, ht⟩
  · rintro ⟨j,hj,hp,ht⟩
    exact ⟨j, ⟨j-(r+1),by omega,by omega⟩,ht⟩

theorem win_congr {w : ℕ → ℝ} (he : ∀ j, r < j → j ≤ r+p → z j = w j) :
    window z r p = window w r p := by
  apply List.map_congr_left
  intro j hj
  obtain ⟨v,hv,hj⟩ := List.mem_range'.mp hj
  simp only [one_mul] at hj
  exact he j (by omega) (by omega)

theorem win_shift {w : ℕ → ℝ} (he : ∀ j, j < p → z (r+1+j) = w (i+1+j)) :
    window z r p = window w i p := by
  simp only [window, List.range'_eq_map_range, List.map_map]
  exact List.map_congr_left fun j hj => he _ (List.mem_range.mp hj)

theorem win_append (z : ℕ → ℝ) (r u v : ℕ) :
    window z r (u+v) = window z r u ++ window z (r+u) v := by
  unfold window
  rw [← List.range'_append, List.map_append, one_mul, show r+1+u=r+u+1 by omega]

theorem win_cons (z : ℕ → ℝ) (r u : ℕ) :
    window z r (u+1) = z (r+1) :: window z (r+1) u := by
  simp only [window, List.range'_succ, List.map_cons]

theorem win_end (z : ℕ → ℝ) (r u : ℕ) :
    window z r (u+1) = window z r u ++ [z (r+u+1)] := by
  simp only [window, List.range'_1_concat, List.map_append, List.map_cons, List.map_nil,
    show r+1+u=r+u+1 by omega]

noncomputable def put (z : ℕ → ℝ) (j : ℕ) (t : ℝ) (k : ℕ) :=
  if k ≤ j then z k else if k = j+1 then t else z (k-1)

theorem put_left (he : i ≤ j) : put z j t i = z i := if_pos he

theorem put_here (z : ℕ → ℝ) (j : ℕ) (t : ℝ) : put z j t (j+1) = t := by simp [put]

theorem put_right (he : j < i) : put z j t (i+1) = z i := by
  simp [put, show ¬ i+1 ≤ j by omega, show i ≠ j by omega]

theorem win_put_mid (hr : r ≤ j) (hr' : j < r+p) (z : ℕ → ℝ) (t : ℝ) :
    (window (put z j t) r p).Perm (t :: window z r (p-1)) := by
  let u := j-r
  let v := r+p-(j+1)
  have h1 : p = u+(v+1) := by unfold u v; omega
  have h2 : p-1 = u+v := by omega
  have h3 : r+u = j := by unfold u; omega
  have e1 : window (put z j t) r u = window z r u :=
    win_congr (fun i _ hi => put_left (by omega))
  have e2 : window (put z j t) (j+1) v = window z j v := by
    apply win_shift
    intro k _
    rw [show j+1+1+k=j+1+k+1 by omega, put_right (by omega)]
  rw [h2, win_append z, h1, win_append, h3, win_cons, put_here, e1, e2]
  exact List.perm_middle

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {n p N r j i : ℕ} {x z : ℕ → ℝ} {h t a b D : ℝ}

noncomputable def spanWidth (p : ℕ) (h : ℝ) := ((p:ℝ)+1)*h

structure Refined (n p : ℕ) (x : ℕ → ℝ) (h : ℝ) (N : ℕ) (z : ℕ → ℝ) : Prop where
  wide : 2*p < N
  mono : Monotone z
  start : z p = x 0
  stop : z (N-p) = x n
  old : ∀ i ≤ n, ∃ r ≤ N, z r = x i
  width : ∀ r, r+p < N → z (r+p+1) - z r ≤ spanWidth p h

noncomputable def pad (n p : ℕ) (x : ℕ → ℝ) (i : ℕ) := x (min n (i-p))

theorem pad_refined (g : Grid n x h) (p : ℕ) :
    Refined n p x h (n+2*p) (pad n p x) := by
  have := g.pos
  constructor
  · omega
  · exact fun i j hij => g.le (by omega : min n (i-p) ≤ min n (j-p)) (by omega)
  · simp [pad]
  · simp [pad, show n+2*p-p-p=n by omega]
  · intro i hi
    exact ⟨i+p, by omega, by simp [pad, min_eq_right hi]⟩
  · intro r _
    refine (g.width (by omega : min n (r-p) ≤ min n (r+p+1-p)) (by omega)).trans ?_
    apply mul_le_mul_of_nonneg_right _ g.hpos.le
    exact_mod_cast (show min n (r+p+1-p) - min n (r-p) ≤ p+1 by omega)

structure Slot (p N : ℕ) (z : ℕ → ℝ) (j : ℕ) (t : ℝ) : Prop where
  lo : p ≤ j
  hi : j+p < N
  mem : t ∈ Icc (z j) (z (j+1))

theorem Slot.mono (u : Slot p N z j t) (hm : Monotone z) : Monotone (put z j t) := by
  apply monotone_nat_of_le_succ
  intro i
  rcases lt_trichotomy i j with hi|hi|hi
  · rw [put_left hi.le, put_left hi]; exact hm (by omega)
  · subst i
    rw [put_left le_rfl, put_here]
    exact u.mem.1
  · rw [put_right hi]
    rcases eq_or_lt_of_le (show j+1 ≤ i by omega) with e|e
    · rw [← e, put_here]
      exact u.mem.2
    · rw [show i = i-1+1 by omega, put_right (by omega)]
      exact hm (by omega)

theorem put_le (u : Slot p N z j t) (hm : Monotone z) (i : ℕ) :
    put z j t i ≤ z i := by
  unfold put
  split_ifs with e f
  · exact le_rfl
  · rw [f]; exact u.mem.2
  · exact hm (by omega)

theorem le_put (u : Slot p N z j t) (hm : Monotone z) (i : ℕ) :
    z i ≤ put z j t (i+1) := by
  rcases lt_trichotomy i j with hi|hi|hi
  · rw [put_left hi]; exact hm (by omega)
  · rw [hi, put_here]; exact u.mem.1
  · rw [put_right hi]

theorem Refined.insert (g : Refined n p x h N z) (u : Slot p N z j t) :
    Refined n p x h (N+1) (put z j t) := by
  have hl := u.lo
  have hu := u.hi
  refine ⟨by have := g.wide; omega, u.mono g.mono, (put_left hl).trans g.start, ?_, ?_, ?_⟩
  · rw [show N+1-p = N-p+1 by omega, put_right (by omega), g.stop]
  · intro k hk
    obtain ⟨l,he,he'⟩ := g.old _ hk
    rcases le_or_gt l j with e|e
    · exact ⟨l,by omega,(put_left e).trans he'⟩
    · exact ⟨l+1,by omega,(put_right e).trans he'⟩
  · intro r hr
    rcases le_or_gt r j with e|e
    · rw [put_left e]
      exact (sub_le_sub (put_le u g.mono (r+p+1)) le_rfl).trans (g.width _ (by omega))
    · have he : r-1+p < N := by omega
      rw [put_right (by omega : j < r+p)]
      apply le_trans _ (g.width (r-1) he)
      rw [show r-1+p+1=r+p by omega]
      apply sub_le_sub le_rfl
      simpa [Nat.sub_add_cancel (show 1 ≤ r by omega)] using le_put u g.mono (r-1)

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {n p N r j i : ℕ} {x z : ℕ → ℝ} {h t a b D : ℝ}

theorem Refined.slot (g : Refined n p x h N z) (grid : Grid n x h)
    (hi : i < n) (ht : t ∈ Icc (x i) (x (i+1))) :
    ∃ j, Slot p N z j t ∧ z j < x (i+1) ∧ x i < z (j+1) := by
  let P := fun k => t ≤ z k ∧ x i < z k
  have hN : ∃ k, P k := by
    refine ⟨N-p,?_⟩
    dsimp [P]
    rw [g.stop]
    exact ⟨(grid.sub hi ht).2, grid.lt hi le_rfl⟩
  let u := Nat.find hN
  have e : P u := Nat.find_spec hN
  have hl : p < u := by
    by_contra! he
    have := g.mono he
    rw [g.start] at this
    exact e.2.not_ge (this.trans (grid.le (Nat.zero_le i) hi.le))
  have hu : u ≤ N-p := Nat.find_min' hN (by
    dsimp [P]
    rw [g.stop]
    exact ⟨(grid.sub hi ht).2, grid.lt hi le_rfl⟩)
  have he : ¬P (u-1) := Nat.find_min hN (show u-1 < u by omega)
  have hel : z (u-1) ≤ t := le_of_not_gt fun hg => he ⟨hg.le, ht.1.trans_lt hg⟩
  have hel' : z (u-1) < x (i+1) := lt_of_not_ge fun hg =>
    he ⟨ht.2.trans hg, (grid.step i hi).trans_le hg⟩
  refine ⟨u-1, ⟨by omega, by have := g.wide; omega, hel, ?_⟩, hel', ?_⟩
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ u)]
    exact e.1
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ u)]
    exact e.2

theorem Refined.within (g : Refined n p x h N z) (hr : r+p < N) {s : ℝ}
    (hs : s ∈ window z r p) : s ∈ Icc (z r) (z (r+p+1)) := by
  obtain ⟨k,hk,he,rfl⟩ := win_mem.mp hs
  exact ⟨g.mono hk.le,g.mono (by omega)⟩

theorem Refined.knots (g : Refined n p x h N z) {k : ℕ} (hk : k ≤ n)
    (ha : z r < x k) (hb : x k < z (r+p+1)) : x k ∈ window z r p := by
  obtain ⟨j,_,he⟩ := g.old _ hk
  exact win_mem.mpr ⟨j, lt_of_not_ge fun h => ha.not_ge (he ▸ g.mono h),
    le_of_not_gt fun h => hb.not_ge ((g.mono h).trans_eq he), he⟩

def Fits (x : ℕ → ℝ) (p N : ℕ) (z : ℕ → ℝ) (r i : ℕ) (t : ℝ) : Prop :=
  r+p < N ∧ z r < x (i+1) ∧ x i < z (r+p+1) ∧ t ∈ Icc (z r) (z (r+p+1))

theorem Fits.expand {N' r' : ℕ} {z' : ℕ → ℝ}
    (f : Fits x p N' z' r' i t) (hr : r+p < N) (hl : z r ≤ z' r')
    (hu : z' (r'+p+1) ≤ z (r+p+1)) : Fits x p N z r i t :=
  ⟨hr, hl.trans_lt f.2.1, f.2.2.1.trans_le hu, hl.trans f.2.2.2.1, f.2.2.2.2.trans hu⟩

def Hit (x : ℕ → ℝ) (p N : ℕ) (z : ℕ → ℝ) (r i : ℕ) (t : ℝ)
    (F : ℕ → ℝ) (s D : ℝ) : Prop :=
  Fits x p N z r i t ∧ D ≤ s * Polar.val t (window z r p) F

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {n p N r j i : ℕ} {x z : ℕ → ℝ} {h t a b D : ℝ}

theorem Hit.drop {F : ℕ → ℝ} {s u : ℝ}
    (he : Hit x p (N+1) (put z j t) r i u F s D)
    (g : Refined n p x h N z) (slot : Slot p N z j t) :
    ∃ k, (k = r ∨ k+1 = r) ∧ Hit x p N z k i u F s D := by
  have hj := slot.hi
  have hj' := slot.lo
  obtain ⟨hf,hf'⟩ := he
  have hr := hf.1
  by_cases hl : r+p ≤ j
  · refine ⟨r, Or.inl rfl, hf.expand (by omega) (put_left (by omega : r ≤ j)).ge
      (put_le slot g.mono _), ?_⟩
    rwa [win_congr (z := put z j t) (w := z) (fun l _ he => put_left (he.trans hl))] at hf'
  by_cases hu : j < r
  · have hm : r-1+1 = r := by omega
    have h1 := le_put slot g.mono (r-1)
    rw [hm] at h1
    have h2 : put z j t (r+p+1) ≤ z (r-1+p+1) := by
      rw [put_right (by omega : j < r+p), show r-1+p+1=r+p by omega]
    refine ⟨r-1, Or.inr hm, hf.expand (by omega) h1 h2, ?_⟩
    have hwin : window (put z j t) r p = window z (r-1) p := by
      apply win_shift
      intro k _
      rw [hm, show r+1+k = r+k+1 by omega, put_right (by omega)]
    rwa [hwin] at hf'
  have hr0 : 1 ≤ r := by omega
  have hp : p-1+1 = p := by omega
  have hl' : r ≤ j := by omega
  have hu' : j < r+p := by omega
  rw [Polar.perm (win_put_mid hl' hu' z t)] at hf'
  have hb := Polar.choose_side _ _ _ _ _ (a := z r) (b := z (r+p))
    ((g.mono hl').trans slot.mem.1) (slot.mem.2.trans (g.mono hu')) hf'
  have h1 : put z j t r = z r := put_left hl'
  have h2 : put z j t (r+p+1) = z (r+p) := put_right hu'
  rcases hb with hb|hb
  · refine ⟨r-1, Or.inr (by omega), hf.expand (by omega) ?_ ?_, ?_⟩
    · rw [h1]; exact g.mono (by omega)
    · rw [h2, show r-1+p+1=r+p by omega]
    · rw [show window z (r-1) p = z r :: window z r (p-1) by
        simpa only [hp, Nat.sub_add_cancel hr0] using win_cons z (r-1) (p-1)]
      exact hb
  · refine ⟨r, Or.inl rfl, hf.expand (by omega) h1.ge ?_, ?_⟩
    · rw [h2]; exact g.mono (by omega)
    · have he : (window z r p).Perm (z (r+p) :: window z r (p-1)) := by
        have hu := win_end z r (p-1)
        rw [hp, show r+(p-1)+1=r+p by omega] at hu
        rw [hu]
        exact List.perm_append_comm
      rw [Polar.perm he]
      exact hb

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {n p N r j i : ℕ} {x z : ℕ → ℝ} {h t a b D : ℝ}
variable {k : ℕ} {l : ℕ → ℕ} {y s : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

def Ordered (x : ℕ → ℝ) (p N : ℕ) (z : ℕ → ℝ) (k : ℕ) (l : ℕ → ℕ)
    (y s : ℕ → ℝ) (F : ℕ → ℕ → ℝ) (D : ℝ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ v < k, Hit x p N z (f v) (l v) (y v) (F v) (s v) D) ∧
    (∀ v, v+1 < k → f v < f (v+1))

def Separate (n p : ℕ) (x : ℕ → ℝ) (h : ℝ) (k : ℕ) (l : ℕ → ℕ)
    (y s : ℕ → ℝ) (F : ℕ → ℕ → ℝ) (D : ℝ) : Prop :=
  ∀ N z, Refined n p x h N z → ∀ v, v+1 < k → ∀ r,
    Hit x p N z r (l v) (y v) (F v) (s v) D →
    Hit x p N z r (l (v+1)) (y (v+1)) (F (v+1)) (s (v+1)) D → False

theorem Ordered.drop (g : Refined n p x h N z) (u : Slot p N z j t)
    (sep : Separate n p x h k l y s F D)
    (he : Ordered x p (N+1) (put z j t) k l y s F D) :
    Ordered x p N z k l y s F D := by
  obtain ⟨f,hf,hf'⟩ := he
  obtain ⟨f',h⟩ := select_below _ (fun v hv => (hf v hv).drop g u)
  refine ⟨f', fun v hv => (h v hv).2, ?_⟩
  intro v hv
  have h1 := h v (by omega)
  have h2 := h (v+1) hv
  have he : f' v ≠ f' (v+1) := by
    intro e
    exact sep N z g v hv _ h1.2 (by rw [e]; exact h2.2)
  have := hf' v hv
  have := h1.1
  have := h2.1
  omega

noncomputable def many (z : ℕ → ℝ) (j : ℕ) (t : ℝ) : ℕ → ℕ → ℝ
  | 0 => z
  | u+1 => put (many z j t u) j t

theorem many_left (z : ℕ → ℝ) (j : ℕ) (t : ℝ) (u : ℕ) :
    many z j t u j = z j := by
  induction u with
  | zero => rfl
  | succ u ih => rw [many, put_left le_rfl, ih]

theorem many_right (z : ℕ → ℝ) (j : ℕ) (t : ℝ) (u : ℕ) :
    many z j t u (j+u+1) = z (j+1) := by
  induction u with
  | zero => rfl
  | succ u ih => rw [many, put_right (by omega), ← Nat.add_assoc, ih]

theorem many_equal (z : ℕ → ℝ) (j : ℕ) (t : ℝ) {u i : ℕ}
    (hl : j < i) (hu : i ≤ j+u) : many z j t u i = t := by
  induction u generalizing i with
  | zero => omega
  | succ u ih =>
    rcases eq_or_lt_of_le (show j+1 ≤ i from hl) with h|h
    · rw [← h, many, put_here]
    · rw [many, show i=i-1+1 by omega, put_right (by omega)]
      exact ih (by omega) (by omega)

theorem Slot.many_slot (u : Slot p N z j t) (m : ℕ) :
    Slot p (N+m) (many z j t m) j t := by
  have := u.hi
  refine ⟨u.lo, by omega, by rw [many_left]; exact u.mem.1, ?_⟩
  cases m with
  | zero => exact u.mem.2
  | succ m => rw [many, put_here]

theorem Refined.many_ref (g : Refined n p x h N z) (u : Slot p N z j t) (m : ℕ) :
    Refined n p x h (N+m) (many z j t m) := by
  induction m with
  | zero => exact g
  | succ m ih => exact ih.insert (u.many_slot m)

theorem Ordered.drop_many (g : Refined n p x h N z) (u : Slot p N z j t)
    (sep : Separate n p x h k l y s F D) (m : ℕ)
    (he : Ordered x p (N+m) (many z j t m) k l y s F D) :
    Ordered x p N z k l y s F D := by
  induction m with
  | zero => exact he
  | succ m ih => exact ih (Ordered.drop (g.many_ref u m) (u.many_slot m) sep he)

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {n p N r j i : ℕ} {x z : ℕ → ℝ} {h t a b D : ℝ}
variable {k : ℕ} {l : ℕ → ℕ} {y s : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

theorem order_samples (grid : Grid n x h) (hp : 1 ≤ p)
    (g : Refined n p x h N z)
    (hy : ∀ v, v+1 < k → y v < y (v+1))
    (hl : ∀ v < k, l v < n ∧ y v ∈ Icc (x (l v)) (x (l v+1)) ∧ D ≤ s v * F v 0)
    (sep : Separate n p x h k l y s F D) :
    Ordered x p N z k l y s F D := by
  induction k generalizing N z y l s F with
  | zero => exact ⟨fun _ => 0, by intros; omega, by intros; omega⟩
  | succ k ih =>
    obtain ⟨h0,ht,hb⟩ := hl 0 (by omega)
    obtain ⟨j,u,h1,h2⟩ := g.slot grid h0 ht
    let Z := many z j (y 0) p
    have gz : Refined n p x h (N+p) Z := g.many_ref u p
    have he : Hit x p (N+p) Z j (l 0) (y 0) (F 0) (s 0) D := by
      constructor
      · have := u.hi
        unfold Fits Z
        rw [many_left, many_right]
        exact ⟨by omega,h1,h2,u.mem⟩
      · rw [Polar.same]
        · exact hb
        · intro a ha
          obtain ⟨r,hr,hr',rfl⟩ := win_mem.mp ha
          exact many_equal z j _ hr hr'
    have tail : Ordered x p (N+p) Z k (fun i => l (i+1)) (fun i => y (i+1))
        (fun i => s (i+1)) (fun i => F (i+1)) D := by
      apply ih gz
      · exact fun v hv => hy (v+1) (by omega)
      · exact fun v hv => hl (v+1) (by omega)
      · exact fun N z g v hv => sep N z g (v+1) (by omega)
    obtain ⟨f,hf,hf'⟩ := tail
    have lead (hk : 0 < k) : j < f 0 := by
      have hle : j ≤ f 0 := by
        by_contra! hg
        have a := gz.mono (show f 0 + p + 1 ≤ j + p by omega)
        have hq : Z (j+p) = y 0 := many_equal z j _ (by omega) le_rfl
        exact (hy 0 (by omega)).not_ge ((hf 0 hk).1.2.2.2.2.trans (a.trans_eq hq))
      refine lt_of_le_of_ne hle ?_
      intro e
      apply sep _ _ gz 0 (by omega) _ he
      rw [e]
      exact hf 0 hk
    apply Ordered.drop_many g u sep p
    refine ⟨fun v => Nat.casesOn v j f, ?_, ?_⟩
    · rintro (_ | v) hv
      · exact he
      · exact hf v (by omega)
    · rintro (_ | v) hv
      · exact lead (by omega)
      · exact hf' v (by omega)

theorem pad_lift (grid : Grid n x h) (hp : 1 ≤ p)
    {J : ℕ → ℝ} (hi : i < n) (ht : t ∈ Icc (x i) (x (i+1))) :
    ∃ r, Fits x p (n+2*p) (pad n p x) r i t ∧
      |J 0| ≤ |Polar.val t (window (pad n p x) r p) J| := by
  let u : ℝ := if 0 ≤ J 0 then 1 else -1
  have hu : |J 0| ≤ u * J 0 := by
    unfold u
    split_ifs with e
    · simp [abs_of_nonneg e]
    · simp [abs_of_neg (not_le.mp e)]
  have m : Ordered x p (n+2*p) (pad n p x) 1 (fun _ => i) (fun _ => t)
      (fun _ => u) (fun _ => J) |J 0| :=
    order_samples grid hp (pad_refined grid p) (by intros; omega)
      (fun _ _ => ⟨hi,ht,hu⟩) (by intro _ _ _ _ h; omega)
  obtain ⟨f,hf,_⟩ := m
  obtain ⟨a,b⟩ := hf 0 (by omega)
  refine ⟨f 0,a,b.trans ?_⟩
  have e : |u| = 1 := by unfold u; split <;> simp
  exact (le_abs_self _).trans_eq (by rw [abs_mul,e,one_mul])

end Lidstone

/-!
## Variation of the polar form across an entire support

The list of arguments contains all old knots strictly inside the support.
Thus cellwise estimates concatenate, even across a jump of the top jet.
-/

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {p n N i j r : ℕ} {x z : ℕ → ℝ} {J S E : ℕ → ℕ → ℝ → ℝ} {D B C h t u w : ℝ}

theorem span_pos (g : Grid n x h) (p : ℕ) : 0 < spanWidth p h :=
  mul_pos (by positivity) g.hpos

structure Jet (p n : ℕ) (x : ℕ → ℝ) (J : ℕ → ℕ → ℝ → ℝ) (D : ℝ) : Prop where
  deriv : ∀ i < n, ∀ k ≤ p, ∀ u ∈ Icc (x i) (x (i+1)),
    HasDerivWithinAt (J i k) (J i (k+1) u) (Icc (x i) (x (i+1))) u
  glue : ∀ i, i+1 < n → ∀ k < p, J (i+1) k (x (i+1)) = J i k (x (i+1))
  top : ∀ i < n, ∀ u ∈ Icc (x i) (x (i+1)), |J i (p+1) u| ≤ D

noncomputable def value (J : ℕ → ℕ → ℝ → ℝ) (L : List ℝ) (i : ℕ) (t : ℝ) :=
  Polar.val t L (fun k => J i k t)

theorem abs_dist {a b u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    |u-v| ≤ b-a := abs_le.mpr ⟨by linarith [hu.1,hv.2],by linarith [hu.2,hv.1]⟩

theorem Jet.close_cell (g : Grid n x h) (m : Refined n p x h N z)
    (q : Jet p n x J D) (hi : i < n) (ht : t ∈ Icc (x i) (x (i+1)))
    (hu : u ∈ Icc (x i) (x (i+1))) (ft : Fits x p N z r i t) (fu : Fits x p N z r i u) :
    |value J (window z r p) i u - value J (window z r p) i t| ≤
      |u-t| * (spanWidth p h ^ p * D) := by
  let a := max (x i) (z r)
  let b := min (x (i+1)) (z (r+p+1))
  have inc : Icc a b ⊆ Icc (x i) (x (i+1)) :=
    Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have inc' : Icc a b ⊆ Icc (z r) (z (r+p+1)) :=
    Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
  have ht' : t ∈ Icc a b :=
    ⟨max_le ht.1 ft.2.2.2.1, le_min ht.2 ft.2.2.2.2⟩
  have hu' : u ∈ Icc a b :=
    ⟨max_le hu.1 fu.2.2.2.1, le_min hu.2 fu.2.2.2.2⟩
  have hs (v : ℝ) (hv : v ∈ Icc a b) (s : ℝ) (he : s ∈ window z r p) :
      |s-v| ≤ spanWidth p h :=
    (abs_dist (m.within ft.1 he) (inc' hv)).trans (m.width _ ft.1)
  have d := Polar.diff (J:=J i) (W:=D) (span_pos g p).le hs
    (fun k hk v hv => (q.deriv i hi k (by rwa [win_length] at hk) v (inc hv)).mono inc)
    (fun v hv => by rw [win_length]; exact q.top i hi v (inc hv)) ht' hu'
  rw [win_length] at d
  exact d

theorem Jet.close_right (g : Grid n x h) (m : Refined n p x h N z)
    (q : Jet p n x J D) (hij : i ≤ j) (hj : j < n)
    (ht : t ∈ Icc (x i) (x (i+1))) (hu : u ∈ Icc (x j) (x (j+1)))
    (ft : Fits x p N z r i t) (fu : Fits x p N z r j u) :
    |value J (window z r p) j u - value J (window z r p) i t| ≤
      |u-t| * (spanWidth p h ^ p * D) := by
  induction j, hij using Nat.le_induction generalizing u with
  | base => exact q.close_cell g m hj ht hu ft fu
  | succ j hij ih =>
    have h1 := ft.2.1.trans_le (g.le (by omega : i+1 ≤ j+1) (by omega))
    have h2 := fu.2.2.1
    have hm : x (j+1) ∈ Icc (z r) (z (r+p+1)) := ⟨h1.le,h2.le⟩
    have hleft : Fits x p N z r j (x (j+1)) :=
      ⟨ft.1,h1,(g.step j (by omega)).trans h2,hm⟩
    have hright : Fits x p N z r (j+1) (x (j+1)) := ⟨ft.1,fu.2.1,h2,hm⟩
    have e : value J (window z r p) (j+1) (x (j+1)) = value J (window z r p) j (x (j+1)) := by
      apply Polar.at_knot (m.knots hj.le h1 h2)
      intro k hk
      rw [win_length] at hk
      exact q.glue j hj k hk
    have a := ih (by omega) (right_mem_Icc.mpr (g.step j (by omega)).le) hleft
    have b := q.close_cell g m hj (left_mem_Icc.mpr (g.step _ hj).le) hu hright fu
    rw [e] at b
    have hle := ht.2.trans (g.le (by omega : i+1 ≤ j+1) (by omega))
    apply (abs_sub_le _ (value J (window z r p) j (x (j+1))) _).trans
    apply (add_le_add b a).trans_eq
    rw [← add_mul, abs_of_nonneg (sub_nonneg.mpr hu.1), abs_of_nonneg (sub_nonneg.mpr hle),
      abs_of_nonneg (sub_nonneg.mpr (hle.trans hu.1)), sub_add_sub_cancel]

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {p n N i j r : ℕ} {x z : ℕ → ℝ} {J S E : ℕ → ℕ → ℝ → ℝ} {D B C h t u w : ℝ}

theorem Jet.variation (g : Grid n x h) (m : Refined n p x h N z)
    (q : Jet p n x J D) (hd : 0 ≤ D) (hi : i < n) (hj : j < n)
    (ht : t ∈ Icc (x i) (x (i+1))) (hu : u ∈ Icc (x j) (x (j+1)))
    (ft : Fits x p N z r i t) (fu : Fits x p N z r j u) :
    |value J (window z r p) j u - value J (window z r p) i t| ≤
      spanWidth p h ^ (p+1) * D := by
  wlog hij : i ≤ j generalizing i j t u
  · rw [abs_sub_comm]
    exact this hj hi hu ht fu ft (le_of_not_ge hij)
  apply (q.close_right g m hij hj ht hu ft fu).trans
  have hle := (abs_dist fu.2.2.2 ft.2.2.2).trans (m.width r ft.1)
  rw [pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_right hle (mul_nonneg (pow_nonneg (span_pos g p).le _) hd)

noncomputable def waveJ (p : ℕ) (S : ℕ → ℕ → ℝ → ℝ) (i k : ℕ) := S i (p+k)
noncomputable def errJ (p : ℕ) (E : ℕ → ℕ → ℝ → ℝ) (i k : ℕ) := E i (p+1+k)

theorem WaveData.jet (s : WaveData p n x S C) : Jet p n x (waveJ p S) 0 := by
  constructor
  · exact fun i hi k _ t _ => (s.deriv i hi (p+k) t).hasDerivWithinAt
  · exact fun i hi k hk => s.glue i hi (p+k) (by omega)
  · intro i hi t _
    rw [waveJ, show p+(p+1) = 2*p+1 by omega, s.top _ hi, abs_zero]

theorem Frame.jet (e : Frame p n x E B) : Jet p n x (errJ p E) B := by
  constructor
  · exact fun i hi k hk => e.deriv i hi (p+1+k) (by omega)
  · exact fun i hi k hk => e.glue i hi (p+1+k) (by omega)
  · intro i hi t ht
    rw [errJ, show p+1+(p+1) = 2*p+2 by omega]
    exact e.top i hi t ht

noncomputable def sumJ (p : ℕ) (S E : ℕ → ℕ → ℝ → ℝ) (w : ℝ) (i k : ℕ) (t : ℝ) :=
  waveJ p S i k t + w * errJ p E i k t

theorem sum_jet (s : WaveData p n x S C) (e : Frame p n x E B) (w : ℝ) :
    Jet p n x (sumJ p S E w) (|w| * B) := by
  constructor
  · exact fun i hi k hk u hu => (s.jet.deriv i hi k hk u hu).add
      ((e.jet.deriv i hi k hk u hu).const_mul w)
  · intro i hi k hk
    rw [sumJ, sumJ, s.jet.glue _ hi _ hk, e.jet.glue _ hi _ hk]
  · intro i hi t ht
    have he := abs_nonpos_iff.mp (s.jet.top i hi t ht)
    rw [sumJ, he, zero_add, abs_mul]
    exact mul_le_mul_of_nonneg_left (e.jet.top i hi t ht) (abs_nonneg _)

theorem sum_value (p : ℕ) (S E : ℕ → ℕ → ℝ → ℝ) (w : ℝ) (L : List ℝ) (i : ℕ) (t : ℝ) :
    value (sumJ p S E w) L i t =
      value (waveJ p S) L i t + w * value (errJ p E) L i t := by
  simpa only [value, sumJ, one_mul] using Polar.lin L t 1 w
    (fun k => waveJ p S i k t) (fun k => errJ p E i k t)

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {p n N i j r : ℕ} {x z : ℕ → ℝ} {J S E : ℕ → ℕ → ℝ → ℝ} {D B C h t u w : ℝ}

theorem pad_indices (g : Grid n x h) (hi : i < n)
    (ft : Fits x p (n+2*p) (pad n p x) r i t) :
    r-p ≤ i ∧ i < min n (r+1) ∧ r+p < n+2*p := by
  have hl := ft.2.1
  have hu := ft.2.2.1
  simp only [pad, Nat.add_sub_cancel, show r+p+1-p=r+1 by omega] at hl hu
  have h1 : min n (r-p) < i+1 := lt_of_not_ge fun he =>
    hl.not_ge (g.le he (by omega))
  have h2 : i < min n (r+1) := lt_of_not_ge fun he =>
    hu.not_ge (g.le he hi.le)
  exact ⟨by omega,h2,ft.1⟩

theorem max_cell (g : Grid n x h) {a b : ℕ} (hab : a < b) (hb : b ≤ n) :
    ∃ i : ℕ, a ≤ i ∧ i < b ∧
      x b - x a ≤ ((b-a:ℕ):ℝ) * (x (i+1) - x i) := by
  obtain ⟨k,hk,hm⟩ := Finset.exists_max_image (Finset.Ico a b)
    (fun i => x (i+1) - x i) ⟨a,Finset.mem_Ico.mpr ⟨le_rfl,hab⟩⟩
  refine ⟨k,(Finset.mem_Ico.mp hk).1,(Finset.mem_Ico.mp hk).2,?_⟩
  have all (l : ℕ) (ha : a ≤ l) (he : l ≤ b) :
      x l - x a ≤ ((l-a:ℕ):ℝ) * (x (k+1)-x k) := by
    induction l, ha using Nat.le_induction with
    | base => simp
    | succ l hl ih =>
      rw [show l+1-a=l-a+1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith [ih (by omega), hm l (Finset.mem_Ico.mpr ⟨hl,he⟩)]
  exact all b hab.le le_rfl

noncomputable def waveCap (p : ℕ) (C : ℝ) := (1+((p:ℝ)+1))^p * C

theorem waveCap_pos (p : ℕ) (hc : 0 < C) : 0 < waveCap p C :=
  mul_pos (by positivity) hc

theorem wave_value (g : Grid n x h) (s : WaveData p n x S C) (hc : 0 ≤ C)
    (hi : i < n) (ht : t ∈ Icc (x i) (x (i+1)))
    (ft : Fits x p (n+2*p) (pad n p x) r i t) :
    |value (waveJ p S) (window (pad n p x) r p) i t| ≤ waveCap p C := by
  let z := pad n p x
  let a := r-p
  let b := min n (r+1)
  obtain ⟨(hl : a ≤ i),(hu : i < b),hr⟩ := pad_indices g hi ft
  have hb : b ≤ n := min_le_left _ _
  have e1 : z r = x a := by simp only [z, pad, show min n (r-p) = a by unfold a at *; omega]
  have e2 : z (r+p+1) = x b := by simp only [z, pad,b, show r+p+1-p = r+1 by omega]
  obtain ⟨l,h1,h2,hm⟩ := max_cell g (hl.trans_lt hu) hb
  have hn := h2.trans_le hb
  have hf : Fits x p (n+2*p) z r l (x l) := by
    unfold Fits
    rw [e1,e2]
    exact ⟨hr,g.lt (by omega) hn, g.lt h2 hb,g.le h1 hn.le,(g.lt h2 hb).le⟩
  have hvar := s.jet.variation g (pad_refined g p) le_rfl hi hn ht
    (left_mem_Icc.mpr (g.step l hn).le) ft hf
  rw [mul_zero, abs_nonpos_iff, sub_eq_zero] at hvar
  rw [← hvar]
  let w := x (l+1) - x l
  have hw : 0 < w := sub_pos.mpr (g.step _ hn)
  have hle : ((b-a:ℕ):ℝ) ≤ (p:ℝ)+1 := by
    exact_mod_cast (show b-a ≤ p+1 by unfold a b; omega)
  have hs (u : ℝ) (he : u ∈ window z r p) : |u-x l| ≤ ((p:ℝ)+1)*w := by
    apply le_trans (abs_dist ((pad_refined g p).within hr he) hf.2.2.2)
    change z (r+p+1)-z r ≤ _
    rw [e1,e2]
    exact hm.trans (mul_le_mul_of_nonneg_right hle hw.le)
  have bd := Polar.bound (F:=fun j => waveJ p S l j (x l)) hw (by positivity) hc hs
    (fun k hk => s.bound _ hn k (by rwa [win_length] at hk))
  rw [win_length] at bd
  exact bd

end Lidstone

/-!
## Counting the exceptional windows and cells
-/

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {p n N i j r : ℕ} {x z : ℕ → ℝ} {J S E : ℕ → ℕ → ℝ → ℝ} {D B C h t u w : ℝ}

noncomputable def delta (p : ℕ) : ℝ := sizeAt p p

theorem delta_pos (p : ℕ) : 0 < delta p := sizeAt_pos _ _

def Quiet (p : ℕ) (h D : ℝ) := spanWidth p h ^ (p+1) * D ≤ delta p / 4

theorem no_pair {a b d : ℝ} (hd : 0 < d) (i : ℕ) (ha : d ≤ (-1:ℝ)^i * a)
    (hb : d ≤ (-1:ℝ)^(i+1) * b) (h : |b-a| ≤ d/4) : False := by
  have g : (-1:ℝ)^i * (a-b) ≤ d/4 := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_sub_comm]
    exact h
  rw [pow_succ] at hb
  linarith

theorem Jet.order (hp : 1 ≤ p) (g : Grid n x h) (q : Jet p n x J D)
    (hd : 0 ≤ D) (hq : Quiet p h D) {l : ℕ → ℕ} {y : ℕ → ℝ}
    (hy : ∀ i, i+1 < n-p → y i < y (i+1))
    (hl : ∀ i < n-p, l i < n ∧ y i ∈ Icc (x (l i)) (x (l i+1)) ∧
      delta p ≤ (-1:ℝ)^(i+p) * J (l i) 0 (y i)) :
    Ordered x p (n+2*p) (pad n p x) (n-p) l y (fun i => (-1:ℝ)^(i+p))
      (fun i k => J (l i) k (y i)) (delta p) := by
  apply order_samples g hp (pad_refined g p) hy hl
  intro N z m v hv r ha hb
  have e := hl v (by omega)
  have f := hl (v+1) hv
  have h1 := ha.2
  have h2 := hb.2
  dsimp only at h1 h2
  rw [show v+1+p=v+p+1 by omega] at h2
  exact no_pair (delta_pos _) _ h1 h2
    ((q.variation g m hd e.1 f.1 e.2.1 f.2.1 ha.1 hb.1).trans hq)

theorem inject_range {f : ℕ → ℕ} {K : ℕ} (h : ∀ i, i+1 < K → f i < f (i+1)) :
    Set.InjOn f ↑(Finset.range K) := by
  have all {i j : ℕ} (hi : i < j) (hj : j < K) : f i < f j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases e : i = j
      · subst i; exact h j hj
      exact (ih (by omega) (by omega)).trans (h j hj)
  intro i hi j hj he
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  rcases lt_trichotomy i j with e|e|e
  · exact ((all e hj').ne he).elim
  · exact e
  · exact ((all e hi').ne he.symm).elim

noncomputable def bad (n p : ℕ) (x : ℕ → ℝ) (J : ℕ → ℕ → ℝ → ℝ) :=
  (Finset.range (n+p)).filter fun r => ∃ i < n, ∃ t ∈ Icc (x i) (x (i+1)),
    Fits x p (n+2*p) (pad n p x) r i t ∧
      |value J (window (pad n p x) r p) i t| ≤ delta p / 4

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {p n N i j r : ℕ} {x z : ℕ → ℝ} {J S E : ℕ → ℕ → ℝ → ℝ} {D B C h t u w : ℝ}

theorem count_bad (hp : 1 ≤ p) (g : Grid n x h) (q : Jet p n x J D)
    (hd : 0 ≤ D) (hq : Quiet p h D) {y : ℕ → ℝ}
    (hy : ∀ i, i+1 < n-p → y i < y (i+1))
    (hl : ∀ i < n-p, ∃ l < n, y i ∈ Icc (x l) (x (l+1)) ∧
      delta p ≤ (-1:ℝ)^(i+p) * J l 0 (y i)) : (bad n p x J).card ≤ 2*p := by
  obtain ⟨l,he⟩ := select_below _ hl
  obtain ⟨f,hf,hinc⟩ := q.order hp g hd hq hy he
  have sub : (Finset.range (n-p)).image f ⊆ Finset.range (n+p) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    have := (hf i (Finset.mem_range.mp hi)).1.1
    exact Finset.mem_range.mpr (by omega)
  have miss : bad n p x J ⊆ Finset.range (n+p) \ (Finset.range (n-p)).image f := by
    intro r hr
    obtain ⟨h0,i,hi,t,ht,ft,hb⟩ := Finset.mem_filter.mp hr
    refine Finset.mem_sdiff.mpr ⟨h0, ?_⟩
    intro hmem
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hmem
    have h1 := hf v (Finset.mem_range.mp hv)
    have h2 := he v (Finset.mem_range.mp hv)
    let L := window (pad n p x) (f v) p
    have hdif := (q.variation g (pad_refined g p) hd hi h2.1 ht h2.2.1 ft h1.1).trans hq
    have hbig : delta p ≤ |value J L (l v) (y v)| := by
      apply h1.2.trans
      apply (le_abs_self _).trans
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact le_rfl
    have hle : |value J L (l v) (y v)| ≤ delta p / 4 + delta p / 4 :=
      (abs_sub_abs_le_abs_sub _ _ |>.trans hdif |>.trans (le_refl _)) |> fun h0 =>
        (sub_le_iff_le_add.mp h0).trans (add_le_add (le_refl _) hb)
    linarith [delta_pos p]
  apply (Finset.card_le_card miss).trans
  rw [Finset.card_sdiff_of_subset sub, Finset.card_image_of_injOn (inject_range hinc),
    Finset.card_range, Finset.card_range]
  omega

theorem sum_bad (hp : 1 ≤ p) (g : Grid n x h) (s : WaveData p n x S C)
    (e : Frame p n x E B) (hB : 0 ≤ B) (hq : Quiet p h (|w| * B)) :
    (bad n p x (sumJ p S E w)).card ≤ 2*p := by
  obtain ⟨y,hy,hl⟩ := signal_peaks hp g s e w
  apply count_bad hp g (sum_jet s e w) (mul_nonneg (abs_nonneg _) hB) hq hy
  exact hl

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {p n N i j r : ℕ} {x z : ℕ → ℝ} {J S E : ℕ → ℕ → ℝ → ℝ} {D B C h t u w : ℝ}
variable {M T Q : ℝ}

def Limited (p n : ℕ) (x : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ i < n, ∀ k ≤ p, ∀ t ∈ Icc (x i) (x (i+1)), |E i (p+1+k) t| ≤ T

theorem Frame.limited (e : Frame p n x E B) : ∃ T : ℝ, 0 < T ∧ Limited p n x E T := by
  have hc (i : Fin n) (k : Fin (p+1)) :
      ContinuousOn (fun t => |E i.val (p+1+k.val) t|) (Icc (x i.val) (x (i.val+1))) :=
    (show ContinuousOn (E i.val (p+1+k.val)) _ from fun t ht =>
      (e.deriv i.val i.isLt _ (by omega) t ht).continuousWithinAt).abs
  have hb (z : Fin n × Fin (p+1)) : ∃ u : ℝ, ∀ t ∈ Icc (x z.1.val) (x (z.1.val+1)),
      |E z.1.val (p+1+z.2.val) t| ≤ u := by
    obtain ⟨u,hu⟩ := isCompact_Icc.bddAbove_image (hc z.1 z.2)
    exact ⟨u, fun t ht => hu ⟨t,ht,rfl⟩⟩
  choose v hv using hb
  obtain ⟨t,ht⟩ := (Set.finite_range v).bddAbove
  refine ⟨max t 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro i hi k hk u hu
  let z : Fin n × Fin (p+1) := (⟨i,hi⟩,⟨k,by omega⟩)
  exact (hv z u hu).trans ((ht (Set.mem_range_self z)).trans (le_max_left _ _))

noncomputable def capE (p : ℕ) (h T : ℝ) := (1+spanWidth p h)^p * T

theorem capE_pos (p : ℕ) (hh : 0 < h) (ht : 0 < T) : 0 < capE p h T := by
  unfold capE spanWidth
  positivity

theorem Limited.eval (l : Limited p n x E T) (ht0 : 0 ≤ T)
    (g : Grid n x h) (hi : i < n) (ht : t ∈ Icc (x i) (x (i+1)))
    (ft : Fits x p (n+2*p) (pad n p x) r i t) :
    |value (errJ p E) (window (pad n p x) r p) i t| ≤ capE p h T := by
  have hs (s : ℝ) (hu : s ∈ window (pad n p x) r p) :
      |s-t| ≤ spanWidth p h * 1 := by
    rw [mul_one]
    exact (abs_dist ((pad_refined g p).within ft.1 hu) ft.2.2.2).trans
      ((pad_refined g p).width _ ft.1)
  have b := Polar.bound (F := fun k => errJ p E i k t) one_pos
    (span_pos g p).le ht0 hs (by
      intro k hk
      rw [one_pow, one_mul]
      exact l i hi k (by rwa [win_length] at hk) t ht)
  rw [win_length] at b
  exact b

/-- The finite set of multipliers may depend on the example, but not on how
many copies of the same data will subsequently be concatenated. -/
theorem multiplier_net (hc : 0 < C) (hm : 0 < M) (hq : 0 < Q) (hd : 0 < D) :
    ∃ W : Finset ℝ, (∀ w ∈ W, |w| ≤ C/M) ∧
      ∀ a b : ℝ, |a| ≤ C → M ≤ |b| → |b| ≤ Q →
        ∃ w ∈ W, |a+w*b| ≤ D := by
  have he : 0 < D/Q := div_pos hd hq
  obtain ⟨U,hU,hf,hu⟩ := (isCompact_Icc (a := -(C/M)) (b := C/M)).finite_cover_balls he
  refine ⟨hf.toFinset, fun w hw => abs_le.mpr (hU (hf.mem_toFinset.mp hw)), ?_⟩
  intro a b ha hb hb'
  have hbp := hm.trans_le hb
  have hb0 := abs_pos.mp hbp
  have hm' : -a/b ∈ Icc (-(C/M)) (C/M) := by
    apply abs_le.mp
    rw [abs_div, abs_neg]
    exact div_le_div₀ hc.le ha hm hb
  obtain ⟨w,hw,hv⟩ := Set.mem_iUnion₂.mp (hu hm')
  refine ⟨w,hf.mem_toFinset.mpr hw,?_⟩
  have hx := Metric.mem_ball.mp hv
  rw [Real.dist_eq, abs_sub_comm] at hx
  rw [show a+w*b = (w - -a/b)*b by field_simp; ring, abs_mul]
  exact (mul_le_mul hx.le hb' (abs_nonneg _) he.le).trans_eq (div_mul_cancel₀ _ hq.ne')

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {p n N i j r : ℕ} {x z : ℕ → ℝ} {J S E : ℕ → ℕ → ℝ → ℝ} {D B C h t u w : ℝ}
variable {M T Q : ℝ}

noncomputable def big (p n : ℕ) (x : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ) (M : ℝ) : Finset ℕ :=
  (Finset.range n).filter fun i => ∃ t ∈ Icc (x i) (x (i+1)), M ≤ |E i (p+1) t|

noncomputable def factor (p : ℕ) (C : ℝ) :=
  (4 * (((p:ℝ)+1)^(p+1)) * waveCap p C) / delta p

theorem factor_pos (p : ℕ) (hc : 0 < C) : 0 < factor p C :=
  div_pos (mul_pos (by positivity) (waveCap_pos p hc)) (delta_pos _)

theorem factor_quiet (hh : 0 < h) (hB : 0 ≤ B) (hM : 0 < M)
    (hbig : factor p C * B * h^(p+1) < M) (hw : |w| ≤ waveCap p C / M) :
    Quiet p h (|w| * B) := by
  have hd := delta_pos p
  unfold Quiet spanWidth
  rw [mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hB)
    (show (0:ℝ) ≤ ((p:ℝ)+1)^(p+1)*h^(p+1) by positivity))
  unfold factor at hbig
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hd] at hbig
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_div_iff₀ hM (by norm_num)]
  linarith

theorem count_big (hp : 1 ≤ p) (hc : 1 ≤ C) (hB : 0 ≤ B) (hM : 0 < M) (hT : 0 < T)
    (hh : 0 < h) (hbig : factor p C * B * h^(p+1) < M)
    (make : ∀ n > 0, ∀ x : ℕ → ℝ, (∀ i < n, x i < x (i+1)) →
      ∃ S, WaveData p n x S C) :
    ∃ K : ℕ, ∀ n x E, Grid n x h → Frame p n x E B → Limited p n x E T →
      (big p n x E M).card ≤ K := by
  obtain ⟨W,hW,hcover⟩ := multiplier_net (waveCap_pos p (zero_lt_one.trans_le hc)) hM
    (capE_pos p hh hT) (show 0 < delta p / 4 by exact div_pos (delta_pos _) (by norm_num))
  refine ⟨W.card * (2*p) * (p+1), ?_⟩
  intro n x E g e l
  obtain ⟨S,s⟩ := make n g.pos x g.step
  let Z := pad n p x
  let exceptions := fun w => bad n p x (sumJ p S E w)
  let U := W.biUnion exceptions
  have hu : U.card ≤ W.card * (2*p) :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun w hw =>
      sum_bad hp g s e hB (factor_quiet hh hB hM hbig (hW w hw)))
  let block := fun r : ℕ => Finset.Icc (r-p) r
  have sub : big p n x E M ⊆ U.biUnion block := by
    intro i hi
    obtain ⟨hi',t,ht,ht'⟩ := Finset.mem_filter.mp hi
    have hn := Finset.mem_range.mp hi'
    obtain ⟨r,ft,b⟩ := pad_lift (J:=fun k => errJ p E i k t) g hp hn ht
    have hv : M ≤ |value (errJ p E) (window Z r p) i t| := ht'.trans b
    obtain ⟨w,hw,hv'⟩ := hcover _ _ (wave_value g s (zero_le_one.trans hc) hn ht ft) hv
      (l.eval hT.le g hn ht ft)
    obtain ⟨hl,hr,hr'⟩ := pad_indices g hn ft
    have hu' : r ∈ U := by
      apply Finset.mem_biUnion.mpr
      refine ⟨w,hw,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        i,hn,t,ht,ft,?_⟩⟩
      rw [sum_value]
      exact hv'
    exact Finset.mem_biUnion.mpr ⟨r,hu',Finset.mem_Icc.mpr ⟨hl,by omega⟩⟩
  apply (Finset.card_le_card sub).trans
  apply (Finset.card_biUnion_le_card_mul U block (p+1) ?_).trans
  · exact Nat.mul_le_mul_right _ hu
  · intro r _
    unfold block
    rw [Nat.card_Icc]
    omega

end Lidstone

/-!
## Odd reflection across the right endpoint

Both the mesh bound and all absolute jet bounds survive doubling.
The endpoint data are needed for gluing at the reflection point.
-/

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {p n N i j r : ℕ} {x z : ℕ → ℝ} {J S E : ℕ → ℕ → ℝ → ℝ} {D B C h t u w : ℝ}
variable {M T Q : ℝ}

def Ends (p n : ℕ) (x : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ k ≤ 2*p, Even k → E 0 k (x 0) = 0 ∧ E (n-1) k (x n) = 0

noncomputable def doubled (n : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i ≤ n then x i else 2*x n - x (2*n-i)

noncomputable def reflected (n : ℕ) (x : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
    (i k : ℕ) (t : ℝ) :=
  if i < n then E i k t else (-1:ℝ)^(k+1) * E (2*n-(i+1)) k (2*x n-t)

theorem double_left (hi : i ≤ n) : doubled n x i = x i := if_pos hi

theorem double_right (hi : n ≤ i) : doubled n x i = 2*x n - x (2*n-i) := by
  rcases eq_or_lt_of_le hi with rfl|he
  · rw [double_left le_rfl, show 2*n-n=n by omega]
    ring
  · exact if_neg (by omega)

theorem Grid.twice (g : Grid n x h) : Grid (2*n) (doubled n x) h := by
  have hs (i : ℕ) (hi : i < 2*n) :
      0 < doubled n x (i+1) - doubled n x i ∧ doubled n x (i+1)-doubled n x i ≤ h := by
    rcases lt_or_ge i n with e|e
    · rw [double_left e, double_left e.le]
      exact ⟨sub_pos.mpr (g.step i e),g.mesh i e⟩
    · rw [double_right (by omega : n ≤ i+1), double_right e, sub_sub_sub_cancel_left,
        show 2*n-i = 2*n-(i+1)+1 by omega]
      exact ⟨sub_pos.mpr (g.step _ (by omega)),g.mesh _ (by omega)⟩
  exact ⟨by have := g.pos; omega,fun i hi => sub_pos.mp (hs i hi).1, fun i hi => (hs i hi).2⟩

theorem double_map (hl : n ≤ i) (hi : i < 2*n) :
    MapsTo (fun t => 2*x n-t) (Icc (doubled n x i) (doubled n x (i+1)))
      (Icc (x (2*n-(i+1))) (x (2*n-(i+1)+1))) := by
  rw [double_right hl, double_right (by omega : n ≤ i+1), show 2*n-(i+1)+1=2*n-i by omega]
  rintro t ⟨ht,hu⟩
  dsimp only
  exact ⟨by linarith,by linarith⟩

theorem twice_mem (hi : i < n) :
    Icc (doubled n x i) (doubled n x (i+1)) = Icc (x i) (x (i+1)) := by
  rw [double_left hi.le, double_left hi]

theorem twice_abs (hl : n ≤ i) (k : ℕ) :
    |reflected n x E i k t| = |E (2*n-(i+1)) k (2*x n-t)| := by
  simp [reflected,not_lt.mpr hl,abs_mul]

theorem Limited.twice (l : Limited p n x E T) :
    Limited p (2*n) (doubled n x) (reflected n x E) T := by
  intro i hi k hk t ht
  rcases lt_or_ge i n with e|e
  · rw [reflected, if_pos e]
    rw [twice_mem e] at ht
    exact l i e k hk t ht
  · rw [twice_abs e]
    exact l _ (by omega) k hk _ (double_map e hi ht)

theorem Ends.twice (l : Ends p n x E) (hn : 0 < n) :
    Ends p (2*n) (doubled n x) (reflected n x E) := by
  intro k hk he
  rw [double_left (Nat.zero_le n), double_right (by omega : n ≤ 2*n),
    Nat.sub_self, reflected, if_pos hn, reflected, if_neg (by omega : ¬2*n-1 < n),
    show 2*n-(2*n-1+1) = 0 by omega, sub_sub_cancel, (l _ hk he).1, mul_zero]
  exact ⟨rfl,rfl⟩

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {p n N i j r : ℕ} {x z : ℕ → ℝ} {J S E : ℕ → ℕ → ℝ → ℝ} {D B C h t u w : ℝ}
variable {M T Q : ℝ}

theorem Frame.twice (e : Frame p n x E B) (l : Ends p n x E) :
    Frame p (2*n) (doubled n x) (reflected n x E) B := by
  constructor
  · intro i hi k hk t ht
    rcases lt_or_ge i n with h|h
    · rw [twice_mem h] at ht ⊢
      simpa only [show reflected n x E i = E i by funext j y; simp [reflected,h]] using
        e.deriv i h k hk t ht
    · have hm := double_map (x:=x) h hi
      have hd := e.deriv _ (by omega : 2*n-(i+1) < n) k hk _ (hm ht)
      have g := (hd.comp t (((hasDerivAt_id' t).const_sub (2*x n)).hasDerivWithinAt) hm).const_mul
        ((-1:ℝ)^(k+1))
      change HasDerivWithinAt (fun z => reflected n x E i k z) _ _ _
      simp only [reflected, if_neg (not_lt.mpr h), pow_succ _ (k+1)]
      rw [mul_assoc, mul_comm (-1:ℝ) (E _ _ _)]
      exact g
  · intro i hi
    rcases lt_or_ge i n with h|h
    · simp only [reflected, if_pos h, double_left h.le, double_left h]
      exact e.zero _ h
    · have he := e.zero (2*n-(i+1)) (by omega)
      rw [show 2*n-(i+1)+1=2*n-i by omega] at he
      simp [reflected,not_lt.mpr h,double_right h,double_right (by omega : n ≤ i+1),he.1,he.2]
  · intro i hi k hk
    rcases lt_trichotomy (i+1) n with h|h|h
    · simp only [reflected, if_pos h, if_pos (by omega : i < n), double_left h.le]
      exact e.glue _ h k hk
    · rw [double_left h.le, reflected, if_neg (by omega : ¬i+1 < n), reflected,
        if_pos (by omega : i < n), show 2*n-(i+1+1) = i by omega, h, show 2*x n - x n = x n by ring]
      by_cases he : Even k
      · have hz := (l k hk he).2
        rw [show n-1=i by omega] at hz
        rw [hz, mul_zero]
      · rw [Even.neg_one_pow (by rw [Nat.even_iff]; rw [Nat.even_iff] at he; omega :
          Even (k+1)), one_mul]
    · rw [double_right h.le, reflected, if_neg (by omega : ¬i+1 < n), reflected,
        if_neg (by omega : ¬i < n), sub_sub_cancel]
      have he := e.glue (2*n-(i+1+1)) (by omega) k hk
      rw [show 2*n-(i+1+1)+1=2*n-(i+1) by omega] at he
      rw [he]
  · intro i hi t ht
    rcases lt_or_ge i n with h|h
    · rw [reflected, if_pos h]
      rw [twice_mem h] at ht
      exact e.top _ h _ ht
    · rw [twice_abs h]
      exact e.top _ (by omega) _ (double_map h hi ht)

theorem big_twice (hb : (big p n x E M).Nonempty) :
    (big p n x E M).card < (big p (2*n) (doubled n x) (reflected n x E) M).card := by
  apply Finset.card_lt_card
  have sub : big p n x E M ⊆ big p (2*n) (doubled n x) (reflected n x E) M := by
    intro i hi
    obtain ⟨he,t,ht,hb⟩ := Finset.mem_filter.mp hi
    have hn := Finset.mem_range.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),t,
      (twice_mem hn).symm ▸ ht, by rwa [reflected, if_pos hn]⟩
  apply (Finset.ssubset_iff_of_subset sub).mpr
  obtain ⟨i,hi⟩ := hb
  obtain ⟨he,t,ht,hm⟩ := Finset.mem_filter.mp hi
  have hn := Finset.mem_range.mp he
  let j := 2*n-(i+1)
  have hj : n ≤ j := by unfold j; omega
  have hu : j < 2*n := by unfold j; omega
  have hj' : 2*n-(j+1) = i := by unfold j; omega
  refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu,2*x n-t,?_,?_⟩,?_⟩
  · rw [double_right hj, double_right (by omega : n ≤ j+1), hj', show 2*n-j=i+1 by omega]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · rw [twice_abs hj, hj', sub_sub_cancel]
    exact hm
  · exact fun h => (not_lt.mpr hj) (Finset.mem_range.mp (Finset.mem_filter.mp h).1)

end Lidstone

namespace Lidstone
open OMA.S_mo_342881 Set
open scoped Classical

variable {p n N i j r : ℕ} {x z : ℕ → ℝ} {J S E : ℕ → ℕ → ℝ → ℝ} {D B C h t u w : ℝ}
variable {M T Q : ℝ}

theorem replicate_big (g : Grid n x h) (e : Frame p n x E B) (l : Ends p n x E)
    (limited : Limited p n x E T) (hb : (big p n x E M).Nonempty) (k : ℕ) :
    ∃ n' x' E', Grid n' x' h ∧ Frame p n' x' E' B ∧ Ends p n' x' E' ∧
      Limited p n' x' E' T ∧ k < (big p n' x' E' M).card := by
  induction k with
  | zero => exact ⟨n,x,E,g,e,l,limited,Finset.card_pos.mpr hb⟩
  | succ k ih =>
    obtain ⟨m,y,F,gm,em,lm,bm,hm⟩ := ih
    have hmore := big_twice (Finset.card_pos.mp (show 0 < (big p m y F M).card by omega))
    exact ⟨2*m,doubled m y,reflected m y F,gm.twice,em.twice lm,lm.twice gm.pos,
      bm.twice,by omega⟩

theorem frame_bound (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n x E h B, Grid n x h → Frame p n x E B → Ends p n x E → 0 ≤ B →
      ∀ i < n, ∀ t ∈ Icc (x i) (x (i+1)), |E i (p+1) t| ≤ C*B*h^(p+1) := by
  obtain ⟨C,hc,make⟩ := Path.construct p hp
  have hF := factor_pos p (zero_lt_one.trans_le hc)
  refine ⟨factor p C,hF,?_⟩
  intro n x E h B g e l hB i hi t ht
  by_contra! hbig
  let M := |E i (p+1) t|
  have hm : 0 < M := lt_of_le_of_lt (by have := g.hpos; positivity) hbig
  obtain ⟨T,hT,limited⟩ := e.limited
  obtain ⟨K,hK⟩ := count_big hp hc hB hm hT g.hpos hbig make
  have hb : (big p n x E M).Nonempty :=
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,t,ht,le_rfl⟩⟩
  obtain ⟨m,y,F,gm,em,_,bm,hm'⟩ := replicate_big g e l limited hb K
  exact (hK m y F gm em bm).not_gt hm'

theorem chain_bound (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : Fin (n+1) → ℝ) (E : ℕ → Fin n → ℝ → ℝ),
      Chain (p+1) n x E → ∀ h : ℝ, (∀ i : Fin n, x i.succ-x i.castSucc ≤ h) →
      ∀ B : ℝ, 0 ≤ B → (∀ i : Fin n, ∀ t ∈ Icc (x i.castSucc) (x i.succ),
        |E (2*(p+1)) i t| ≤ B) →
      ∀ i : Fin n, ∀ t ∈ Icc (x i.castSucc) (x i.succ),
        |E (p+1) i t| ≤ C*B*h^(p+1) := by
  obtain ⟨C,hc,h⟩ := frame_bound p hp
  refine ⟨C,hc,?_⟩
  intro n x E e hmax mesh B hB top i t ht
  have hn := e.pos
  let y (j : ℕ) := x ⟨min j n,by omega⟩
  let F (j k : ℕ) := E k ⟨min j (n-1), by omega⟩
  have ey (j : ℕ) (hj : j ≤ n) : y j = x ⟨j,by omega⟩ := by unfold y; simp [min_eq_left hj]
  have ef (j : ℕ) (hj : j < n) : F j = fun k => E k ⟨j,hj⟩ := by
    funext k
    simp only [F,min_eq_left (show j ≤ n-1 by omega : j ≤ n-1)]
  have g : Grid n y hmax := by
    refine ⟨hn,?_,?_⟩
    · intro j hj
      rw [ey _ hj.le,ey _ hj]
      exact e.mono (Fin.mk_lt_mk.mpr (by omega))
    · intro j hj
      rw [ey _ hj.le,ey _ hj]
      exact mesh ⟨j,hj⟩
  have f : Frame p n y F B := by
    constructor
    · intro j hj k hk u hu
      rw [ef j hj, ey _ hj.le, ey _ hj]
      rw [ey _ hj.le, ey _ hj] at hu
      exact e.deriv k (by omega) ⟨j,hj⟩ u hu
    · intro j hj
      rw [ef j hj, ey _ hj.le, ey _ hj]
      exact e.zero ⟨j,hj⟩
    · intro j hj k hk
      rw [ef (j+1) hj,ef j (by omega),ey _ hj.le]
      exact (e.matchAt k (by omega) ⟨j,by omega⟩ ⟨j+1,hj⟩ rfl).symm
    · intro j hj u hu
      rw [ef j hj, show 2*p+2=2*(p+1) by omega]
      rw [ey _ hj.le,ey _ hj] at hu
      exact top ⟨j,hj⟩ u hu
  have ends : Ends p n y F := by
    intro k hk he
    rw [ef 0 hn,ef (n-1) (by omega),ey 0 (by omega),ey n le_rfl]
    have h1 := (e.boundary k (by omega) he ⟨0,hn⟩).1 rfl
    let j : Fin n := ⟨n-1,by omega⟩
    have h2 := (e.boundary k (by omega) he j).2 (by unfold j; simp; omega)
    rw [show j.succ = Fin.last n by ext; simp [j]; omega] at h2
    exact ⟨h1,h2⟩
  have hbound := h _ _ _ _ _ g f ends hB i.val i.isLt t
  rw [ef i.val i.isLt, ey _ i.isLt.le, ey _ i.isLt] at hbound
  exact hbound ht

end Lidstone

/-!
## Return to the polynomial pieces and descend to lower derivatives
-/

namespace Lidstone
open OMA.S_mo_342881 Set

theorem spline_top_high :
    ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ), 0 < n → ∀ x : Fin (n + 1) → ℝ, StrictMono x →
      ∀ f : ℝ → ℝ, ContDiffOn ℝ (2 * m) f (interval x) →
      ∀ p : Fin n → Polynomial ℝ, IsTypeIIInterpolant m x f p →
      ∀ h : ℝ, 0 < h → (∀ i : Fin n, x i.succ - x i.castSucc ≤ h) →
      ∀ B : ℝ, 0 ≤ B →
        (∀ t ∈ interval x, |iteratedDerivWithin (2 * m) f (interval x) t| ≤ B) →
        ∀ (i : Fin n) (t : ℝ), t ∈ Set.Icc (x i.castSucc) (x i.succ) →
          |iteratedDerivWithin m f (interval x) t - polyJet m (p i) t| ≤
            C * B * h ^ m := by
  intro m hm
  cases m with
  | zero => omega
  | succ j =>
    obtain ⟨C,hc,h⟩ := chain_bound j (by omega)
    refine ⟨C,hc,?_⟩
    intro n hn x hx f hf p hp w _ mesh B hB hb
    exact h n x _ (error_chain (by omega) hn hx hf hp) w mesh B hB
      (error_chain_top (by omega) hp hb hx)

end Lidstone

open OMA.S_mo_342881 Set Lidstone

theorem OMA.solution : type_of% @OMA.S_mo_342881.main := by
  intro m hm r hr
  let Estimate (j : ℕ) : Prop := ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ), 0 < n → ∀ x : Fin (n + 1) → ℝ, StrictMono x →
      ∀ f : ℝ → ℝ, ContDiffOn ℝ (2 * m) f (interval x) →
      ∀ p : Fin n → Polynomial ℝ, IsTypeIIInterpolant m x f p →
      ∀ h : ℝ, 0 < h → (∀ i : Fin n, x i.succ - x i.castSucc ≤ h) →
      ∀ B : ℝ, 0 ≤ B →
        (∀ t ∈ interval x, |iteratedDerivWithin (2 * m) f (interval x) t| ≤ B) →
        ∀ (i : Fin n) (t : ℝ), t ∈ Set.Icc (x i.castSucc) (x i.succ) →
          |iteratedDerivWithin j f (interval x) t - polyJet j (p i) t| ≤
            C * B * h ^ (2 * m - j)
  change Estimate r
  refine Nat.decreasingInduction (motive := fun j _ => Estimate j) ?_ ?_ hr
  · intro j hj step
    obtain ⟨C, hC, bound⟩ := step
    refine ⟨(3 : ℝ) ^ j * C, by positivity, ?_⟩
    intro n hn x hx f hf p hp h hh hhMesh B hB hBTop i t ht
    have hD : 0 ≤ C * B * h ^ (2 * m - (j + 1)) := by positivity
    have hexp : 2 * m - j = (2 * m - (j + 1)) + 1 := by omega
    calc
      _ ≤ (3 : ℝ) ^ j * h * (C * B * h ^ (2 * m - (j + 1))) :=
        transfer_error_bound m hm j hj n hn x hx f hf p hp h hh hhMesh
          (C * B * h ^ (2 * m - (j + 1))) hD
          (bound n hn x hx f hf p hp h hh hhMesh B hB hBTop) i t ht
      _ = (3 : ℝ) ^ j * C * B * h ^ (2 * m - j) := by
        rw [hexp, pow_succ]
        ring
  · by_cases hm₂ : 2 ≤ m
    · simpa only [Estimate, show 2 * m - m = m by omega] using
        spline_top_high m hm₂
    · have hm₁ : m = 1 := by omega
      subst m
      refine ⟨1, by norm_num, ?_⟩
      intro n hn x hx f hf p hp h hh hmesh B hB hBTop i t ht
      simpa [mul_comm] using typeII_order_one_bound hn hx hf hp hmesh hB hBTop ht
