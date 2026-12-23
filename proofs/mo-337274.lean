import OMAStatements.S_mo_337274
import Mathlib

open OMA.S_mo_337274

section Helpers

private lemma sections_one_mem {k : Type} [Field k] {n r : ℕ}
    {a : Fin (n + 1) → Series k r} (ha0 : a 0 = 1) (t : ℕ) :
    (1 : Series k r) ∈ sections a t := by
  intro i hi
  have h1 : algebraMap (Series k r) (FractionRing (Series k r)) 1 /
      algebraMap (Series k r) (FractionRing (Series k r)) (a i) ^ t =
      (algebraMap (Series k r) (FractionRing (Series k r)) (a 0) /
        algebraMap (Series k r) (FractionRing (Series k r)) (a i)) ^ t := by
    simp [ha0]
  rw [h1]
  exact (chart a i).pow_mem (Algebra.subset_adjoin (Set.mem_range_self 0)) t

private lemma sections_mul_mem {k : Type} [Field k] {n r : ℕ}
    {a : Fin (n + 1) → Series k r} {u v : ℕ} {f g : Series k r}
    (hf : f ∈ sections a u) (hg : g ∈ sections a v) :
    f * g ∈ sections a (u + v) := by
  intro i hi
  have h : algebraMap (Series k r) (FractionRing (Series k r)) (f * g) /
      algebraMap (Series k r) (FractionRing (Series k r)) (a i) ^ (u + v) =
      (algebraMap (Series k r) (FractionRing (Series k r)) f /
        algebraMap (Series k r) (FractionRing (Series k r)) (a i) ^ u) *
      (algebraMap (Series k r) (FractionRing (Series k r)) g /
        algebraMap (Series k r) (FractionRing (Series k r)) (a i) ^ v) := by
    rw [map_mul, pow_add, div_mul_div_comm]
  rw [h]
  exact (chart a i).mul_mem (hf i hi) (hg i hi)

private lemma sections_mono {k : Type} [Field k] {n r : ℕ}
    {a : Fin (n + 1) → Series k r} (ha0 : a 0 = 1) {u v : ℕ} (h : u ≤ v) :
    sections a u ≤ sections a v := by
  intro f hf
  have : f = f * 1 := (mul_one f).symm
  rw [this, ← Nat.add_sub_of_le h]
  exact sections_mul_mem hf (sections_one_mem ha0 (v - u))

private lemma sections_coord_mem {k : Type} [Field k] {n r : ℕ}
    {a : Fin (n + 1) → Series k r} (j : Fin (n + 1)) :
    a j ∈ sections a 1 := by
  intro i _
  rw [pow_one]
  exact Algebra.subset_adjoin (Set.mem_range_self j)

private lemma sections_X_mem {k : Type} [Field k] {n r : ℕ}
    {a : Fin (n + 1) → Series k r}
    (hX : ∀ j : Fin r, ∃ i, a i = MvPowerSeries.X j) (j : Fin r) :
    (MvPowerSeries.X j : Series k r) ∈ sections a 1 := by
  obtain ⟨i, hi⟩ := hX j
  rw [← hi]
  exact sections_coord_mem i

private lemma sections_monomial_mem {k : Type} [Field k] {n r : ℕ}
    {a : Fin (n + 1) → Series k r} (ha0 : a 0 = 1)
    (hX : ∀ j : Fin r, ∃ i, a i = MvPowerSeries.X j)
    {e : Fin r →₀ ℕ} {t : ℕ} (he : Finsupp.degree e ≤ t) :
    (MvPowerSeries.monomial e (1 : k) : Series k r) ∈ sections a t := by
  rw [MvPowerSeries.monomial_one_eq]
  refine sections_mono ha0 he ?_
  rw [Finsupp.degree_apply]
  unfold Finsupp.prod
  induction e.support using Finset.cons_induction with
  | empty => simpa using sections_one_mem ha0 0
  | cons j s hj ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    have hpow : ∀ m : ℕ, (MvPowerSeries.X j : Series k r) ^ m ∈ sections a m := by
      intro m
      induction m with
      | zero => simpa using sections_one_mem ha0 0
      | succ m ihm =>
        rw [pow_succ]
        exact sections_mul_mem ihm (sections_X_mem hX j)
    exact sections_mul_mem (hpow (e j)) ih

private lemma sections_pow_mem {k : Type} [Field k] {n r : ℕ}
    {a : Fin (n + 1) → Series k r} (ha0 : a 0 = 1)
    {f : Series k r} {d : ℕ} (hf : f ∈ sections a d) (u : ℕ) :
    f ^ u ∈ sections a (u * d) := by
  induction u with
  | zero => simpa using sections_one_mem ha0 0
  | succ u ih =>
    rw [pow_succ, Nat.succ_mul]
    exact sections_mul_mem ih hf

private noncomputable def boxExp {r w : ℕ} (e : Fin r → Fin w) : Fin r →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun j => (e j : ℕ)) (fun _ _ => Finset.mem_univ _)

private lemma boxExp_injective {r w : ℕ} :
    Function.Injective (boxExp (r := r) (w := w)) := by
  intro e e' h
  funext j
  exact Fin.ext (congrArg (fun b : Fin r →₀ ℕ => b j) h)

private lemma box_degree {r w : ℕ} (e : Fin r → Fin w) :
    Finsupp.degree (boxExp e) ≤ r * w := by
  rw [Finsupp.degree_eq_sum]
  calc
    _ ≤ ∑ _j : Fin r, w := Finset.sum_le_sum fun j _ => (e j).isLt.le
    _ = _ := by simp

-- In a linear relation the coefficients in the first block can be read off
-- below the order of g. Cancel g and repeat for the remaining blocks.
private lemma independent_blocks {k : Type} [Field k] {r w : ℕ}
    {g : Series k r} (hg : g ≠ 0) (ho : ((r * w : ℕ) : ℕ∞) < g.order) (N : ℕ) :
    LinearIndependent k (fun p : Fin N × (Fin r → Fin w) =>
      g ^ (p.1 : ℕ) * MvPowerSeries.monomial (boxExp p.2) (1 : k)) := by
  classical
  induction N with
  | zero =>
    rw [Fintype.linearIndependent_iff]
    intro c _ p
    exact Fin.elim0 p.1
  | succ N ih =>
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let tail : Series k r := ∑ i : Fin N, ∑ e : Fin r → Fin w,
      c (i.succ, e) • (g ^ (i : ℕ) * MvPowerSeries.monomial (boxExp e) (1 : k))
    have heq : (∑ e : Fin r → Fin w, c (0, e) • MvPowerSeries.monomial (boxExp e) (1 : k)) +
        g * tail = 0 := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_succ] at hc
      simpa only [tail, Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ',
        Finset.mul_sum, mul_smul_comm, mul_assoc] using hc
    have hfirst : ∀ e, c (0, e) = 0 := by
      intro e
      have hl : ((Finsupp.degree (boxExp e) : ℕ) : ℕ∞) < (g * tail).order := by
        have hd : ((Finsupp.degree (boxExp e) : ℕ) : ℕ∞) ≤ ((r * w : ℕ) : ℕ∞) := by
          exact_mod_cast (show Finsupp.degree (boxExp e) ≤ r * w from box_degree e)
        exact lt_of_lt_of_le (lt_of_le_of_lt hd ho)
          (le_trans (le_add_of_nonneg_right bot_le) MvPowerSeries.le_order_mul)
      have h := congrArg (MvPowerSeries.coeff (boxExp e)) heq
      rw [map_add, MvPowerSeries.coeff_of_lt_order hl, add_zero, map_zero, map_sum,
        Finset.sum_eq_single e] at h
      · simpa only [map_smul, MvPowerSeries.coeff_monomial_same, smul_eq_mul, mul_one] using h
      · intro e' _ hne
        rw [map_smul, MvPowerSeries.coeff_monomial_ne
          (fun he => hne (boxExp_injective he.symm)), smul_zero]
      · exact fun h => (h (Finset.mem_univ e)).elim
    have htail : tail = 0 := by
      exact (mul_eq_zero.mp (show g * tail = 0 by simpa [hfirst] using heq)).resolve_left hg
    rintro ⟨i, e⟩
    refine Fin.cases (hfirst e) (fun j => ?_) i
    refine Fintype.linearIndependent_iff.mp ih (fun p => c (p.1.succ, p.2)) ?_ (j, e)
    rw [Fintype.sum_prod_type]
    exact htail

-- At all sufficiently large degrees the Hilbert function is at most
-- (δ + 1) * t^r. This coarse estimate is enough for a uniform linear bound.
private lemma eventual_bound {k : Type} [Field k] {n r δ : ℕ}
    {a : Fin (n + 1) → Series k r} (hdeg : hasDegree a δ) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → Module.finrank k (sections a t) ≤ (δ + 1) * t ^ r := by
  have hlim : (δ : ℝ) / (r.factorial : ℝ) < (δ : ℝ) + 1 := by
    have hfac : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast (show 1 ≤ r.factorial from Nat.factorial_pos r)
    exact lt_of_le_of_lt (div_le_self (by positivity) hfac) (by linarith)
  apply Filter.eventually_atTop.1
  filter_upwards [hdeg.2.eventually (Iio_mem_nhds hlim), Filter.eventually_gt_atTop 0] with t ht ht0
  have h : (Module.finrank k (sections a t) : ℝ) / (t : ℝ) ^ r < (δ : ℝ) + 1 := ht
  exact_mod_cast ((div_lt_iff₀ (by positivity : 0 < (t : ℝ) ^ r)).mp h).le

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_337274.main := by
  classical
  intro δ n
  let N := (δ + 1) * (n + 1) ^ n + 1
  refine ⟨n * N, ?_⟩
  intro k _ r hrn a ha0 _ hX hdeg d m hdm f hf hord
  by_contra hfne
  obtain ⟨T, hT⟩ := eventual_bound hdeg
  let u := T + 1
  let w := N * (d + 1) * u
  let t := (n + 1) * w
  have hu : 0 < u := Nat.succ_pos _
  have hN : 0 < N := Nat.succ_pos _
  have hw : 0 < w := by unfold w; positivity
  have ht : T ≤ t := by
    have huw : u ≤ w := Nat.le_mul_of_pos_left _ (by positivity)
    exact le_trans (Nat.le_succ T) (le_trans huw (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)))
  -- Each block consists of all monomials in a box of side w times a power of f^u.
  have hgap : ((r * w : ℕ) : ℕ∞) < (f ^ u).order := by
    have hnat : r * w < u * m := by
      calc
        _ ≤ n * w := Nat.mul_le_mul_right w hrn
        _ = u * (n * N * (d + 1)) := by unfold w; ring
        _ < _ := Nat.mul_lt_mul_of_pos_left hdm hu
    calc
      _ < ((u * m : ℕ) : ℕ∞) := by exact_mod_cast hnat
      _ = u • (m : ℕ∞) := by rw [nsmul_eq_mul, Nat.cast_mul]
      _ ≤ u • f.order := nsmul_le_nsmul_right hord u
      _ ≤ _ := MvPowerSeries.le_order_pow u
  have hmem : ∀ p : Fin N × (Fin r → Fin w),
      (f ^ u) ^ (p.1 : ℕ) * MvPowerSeries.monomial (boxExp p.2) (1 : k) ∈ sections a t := by
    intro p
    have hpow := sections_pow_mem ha0 (sections_pow_mem ha0 hf u) (p.1 : ℕ)
    have hmon := sections_monomial_mem ha0 hX (box_degree p.2)
    refine sections_mono ha0 ?_ (sections_mul_mem hpow hmon)
    have h1 : (p.1 : ℕ) * (u * d) ≤ w := by
      calc
        _ ≤ N * (u * (d + 1)) :=
          Nat.mul_le_mul p.1.isLt.le (Nat.mul_le_mul_left u (Nat.le_succ d))
        _ = w := by unfold w; ring
    calc
      _ ≤ w + n * w := Nat.add_le_add h1 (Nat.mul_le_mul_right w hrn)
      _ = t := by unfold t; ring
  let v : Fin N × (Fin r → Fin w) → sections a t := fun p => ⟨_, hmem p⟩
  have hli : LinearIndependent k v :=
    LinearIndependent.of_comp (sections a t).subtype (independent_blocks (pow_ne_zero u hfne) hgap N)
  have : Module.Finite k (sections a t) := hdeg.1 t
  have hlower : N * w ^ r ≤ Module.finrank k (sections a t) := by
    simpa [Fintype.card_fun] using hli.fintype_card_le_finrank
  have hupper : Module.finrank k (sections a t) < N * w ^ r := by
    calc
      _ ≤ (δ + 1) * t ^ r := hT t ht
      _ = (δ + 1) * (n + 1) ^ r * w ^ r := by rw [show t = (n + 1) * w from rfl, mul_pow, mul_assoc]
      _ ≤ (δ + 1) * (n + 1) ^ n * w ^ r :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hrn))
      _ < N * w ^ r := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
  exact (not_lt_of_ge hlower) hupper
