import OMAStatements.S_mo_429783

/- Credit: @bigdegenenergy -/
namespace OMA.R_mo_429783_R2

open Filter Topology
open OMA.S_mo_429783 (S tau)

/-- Equality points with a prime in the following floor-fourth-root interval. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ =>
    (((((Finset.Icc 1 n).filter fun x => S x = Nat.primeCounting x).filter fun x =>
      ((Finset.Ioc x (x + x.sqrt.sqrt)).filter Nat.Prime).Nonempty).card : ℕ) : ℝ) / n)
    atTop (𝓝 0)

/-- The remaining equality points, with no prime in the same short interval. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ =>
    (((((Finset.Icc 1 n).filter fun x => S x = Nat.primeCounting x).filter fun x =>
      ¬ ((Finset.Ioc x (x + x.sqrt.sqrt)).filter Nat.Prime).Nonempty).card : ℕ) : ℝ) / n)
    atTop (𝓝 0)

lemma sum_eq_of_sqrt_eq {x y : ℕ} (h : x.sqrt = y.sqrt) : S x = S y := by
  unfold S
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, ← Nat.le_sqrt']
  constructor
  · rintro ⟨_, hp, hpx⟩
    rw [h] at hpx
    exact ⟨Nat.lt_succ_of_le (hpx.trans (Nat.sqrt_le_self y)), hp, hpx⟩
  · rintro ⟨_, hp, hpy⟩
    rw [← h] at hpy
    exact ⟨Nat.lt_succ_of_le (hpy.trans (Nat.sqrt_le_self x)), hp, hpy⟩

private lemma primeCounting_lt_of_prime_between {x y p : ℕ}
    (hp : p.Prime) (hx : x < p) (hy : p ≤ y) : Nat.primeCounting x < Nat.primeCounting y := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨Nat.primesLE_mono (hx.le.trans hy), fun he =>
    (not_le_of_gt hx) (Nat.mem_primesLE.mp (he.symm ▸ Nat.mem_primesLE.mpr ⟨hy, hp⟩)).1⟩

/-- Within each square-root block, encode a point by its distance from the last
point of the block in the filtered set. No prime can separate two equality points
in the block, so this distance is at most the short-interval length. -/
private lemma short_count_bound (n : ℕ) :
    (((Finset.Icc 1 n).filter fun x => S x = Nat.primeCounting x).filter fun x =>
      ((Finset.Ioc x (x + x.sqrt.sqrt)).filter Nat.Prime).Nonempty).card ≤
      (n.sqrt + 1) * (n.sqrt.sqrt + 1) := by
  classical
  let A := ((Finset.Icc 1 n).filter fun x => S x = Nat.primeCounting x).filter fun x =>
    ((Finset.Ioc x (x + x.sqrt.sqrt)).filter Nat.Prime).Nonempty
  let B (k : ℕ) := insert 0 (A.filter fun x => x.sqrt = k)
  let m (k : ℕ) := (B k).max' ⟨0, Finset.mem_insert_self _ _⟩
  have hb {x : ℕ} (hx : x ∈ A) : x ∈ B x.sqrt :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx, rfl⟩)
  have hm {x : ℕ} (hx : x ∈ A) : x ≤ m x.sqrt := (B x.sqrt).le_max' x (hb hx)
  have he {x : ℕ} (hx : x ∈ A) : 1 ≤ x ∧ x ≤ n ∧ S x = Nat.primeCounting x := by
    have hg := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1)
    exact ⟨(Finset.mem_Icc.mp hg.1).1, (Finset.mem_Icc.mp hg.1).2, hg.2⟩
  let T := (Finset.range (n.sqrt + 1)) ×ˢ (Finset.range (n.sqrt.sqrt + 1))
  have hc : A.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun x => (x.sqrt, m x.sqrt - x))
    · intro x hx
      have hmB : m x.sqrt ∈ B x.sqrt := Finset.max'_mem _ _
      have hne : m x.sqrt ≠ 0 := by have := hm hx; have := (he hx).1; omega
      have hmA := Finset.mem_filter.mp ((Finset.mem_insert.mp hmB).resolve_left hne)
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
      obtain ⟨hxp, hpx⟩ := Finset.mem_Ioc.mp hpI
      have hmp : m x.sqrt < p := by
        by_contra! hh
        have hc := primeCounting_lt_of_prime_between hpP hxp hh
        rw [← (he hx).2.2, ← (he hmA.1).2.2, sum_eq_of_sqrt_eq hmA.2] at hc
        exact (lt_irrefl _ hc)
      have hsn := Nat.sqrt_le_sqrt (he hx).2.1
      have hq := Nat.sqrt_le_sqrt hsn
      change (x.sqrt, m x.sqrt - x) ∈ T
      simp only [T, Finset.mem_product, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · intro x hx y hy hxy
      have hk := congrArg Prod.fst hxy
      have hd := congrArg Prod.snd hxy
      change x.sqrt = y.sqrt at hk
      change m x.sqrt - x = m y.sqrt - y at hd
      rw [hk] at hd
      have hl := hm hx
      rw [hk] at hl
      have hr := hm hy
      omega
  simpa [T, A] using hc

private lemma sqrt_tendsto : Tendsto Nat.sqrt atTop atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  filter_upwards [eventually_ge_atTop (b ^ 2)] with n hn
  exact Nat.le_sqrt'.2 hn

/-- The elementary positive short-interval case, without an analytic prime theorem. -/
theorem short_case : H1 := by
  unfold H1
  have hq : Tendsto (fun n : ℕ => (n.sqrt.sqrt : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (sqrt_tendsto.comp sqrt_tendsto)
  have hlim : Tendsto (fun n : ℕ => 4 / (n.sqrt.sqrt : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (4 : ℝ))).mul hq.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hs : 0 < n.sqrt := Nat.sqrt_pos.mpr (by omega)
    have hq' : 0 < n.sqrt.sqrt := Nat.sqrt_pos.mpr hs
    have hmul : (n.sqrt + 1) * (n.sqrt.sqrt + 1) * n.sqrt.sqrt ≤ 4 * n := by
      calc
        (n.sqrt + 1) * (n.sqrt.sqrt + 1) * n.sqrt.sqrt ≤
            (2 * n.sqrt) * (2 * n.sqrt.sqrt) * n.sqrt.sqrt := by
              gcongr <;> omega
        _ = 4 * n.sqrt * (n.sqrt.sqrt ^ 2) := by ring
        _ ≤ 4 * n.sqrt * n.sqrt := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
        _ = 4 * n.sqrt ^ 2 := by ring
        _ ≤ 4 * n := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
    apply (div_le_div_iff₀ (by exact_mod_cast (show 0 < n by omega))
      (by exact_mod_cast hq')).2
    exact_mod_cast (Nat.mul_le_mul_right _ (short_count_bound n)).trans hmul

theorem main : H1 → H2 → type_of% @OMA.S_mo_429783.main := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  have h := h1.add h2
  rw [zero_add] at h
  refine h.congr (fun n => ?_)
  rw [← add_div, ← Nat.cast_add, Finset.card_filter_add_card_filter_not]
  rfl

end OMA.R_mo_429783_R2
