import OMAStatements.S_mo_481586

namespace OMA.P_mo_481586

open OMA.S_mo_481586
open scoped BigOperators

private theorem mem_band {Z : ℝ} {n : ℕ} :
    n ∈ band Z ↔ Z < (n : ℝ) ∧ (n : ℝ) ≤ 2 * Z := by
  classical
  constructor
  · intro hn
    exact (Finset.mem_filter.mp hn).2
  · rintro ⟨hlo, hhi⟩
    have hf : n ≤ ⌊2 * Z⌋₊ := Nat.le_floor hhi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hf), hlo, hhi⟩

private theorem mem_squareCubeBand {x h X Y : ℝ} {p : ℕ × ℕ} :
    p ∈ squareCubeBand x h X Y ↔
      p.1 ∈ band X ∧ p.2 ∈ band Y ∧
      ∃ a : ℕ, 0 < a ∧ x < (a : ℝ) * (p.1 : ℝ)^2 * (p.2 : ℝ)^3 ∧
        (a : ℝ) * (p.1 : ℝ)^2 * (p.2 : ℝ)^3 ≤ x + h := by
  classical
  simp [squareCubeBand, and_assoc]

private theorem weighted_bound (x h X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
    (squareCubeBand x h X Y).card ≤
      ∑ t ∈ squareBand x h (X * Y) ∪ squareBand x h (2 * (X * Y)), t.divisors.card := by
  classical
  let roots := squareBand x h (X * Y) ∪ squareBand x h (2 * (X * Y))
  let embed : ℕ × ℕ → Σ _ : ℕ, ℕ := fun p => ⟨p.1 * p.2, p.2⟩
  calc
    _ ≤ (roots.sigma Nat.divisors).card := by
      apply Finset.card_le_card_of_injOn embed
      · intro p hp
        obtain ⟨hu, hv, a, ha, hleft, hright⟩ := mem_squareCubeBand.mp hp
        have hu' := mem_band.mp hu
        have hv' := mem_band.mp hv
        have hu0 : 0 < (p.1 : ℝ) := hX.trans hu'.1
        have hv0 : 0 < (p.2 : ℝ) := hY.trans hv'.1
        let t : ℕ := p.1 * p.2
        have htlo : X * Y < (t : ℝ) := by
          dsimp [t]
          push_cast
          exact (mul_lt_mul_of_pos_right hu'.1 hY).trans
            (mul_lt_mul_of_pos_left hv'.1 hu0)
        have hthi : (t : ℝ) ≤ 2 * (2 * (X * Y)) := by
          dsimp [t]
          push_cast
          calc
            (p.1 : ℝ) * p.2 ≤ (2 * X) * (2 * Y) :=
              mul_le_mul hu'.2 hv'.2 hv0.le (by positivity)
            _ = _ := by ring
        have hrearrange : ((a * p.2 : ℕ) : ℝ) * (t : ℝ)^2 =
            (a : ℝ) * (p.1 : ℝ)^2 * (p.2 : ℝ)^3 := by
          dsimp [t]
          push_cast
          ring
        have ha' : 0 < a * p.2 := Nat.mul_pos ha (by exact_mod_cast hv0)
        have hroot (Z : ℝ) (hz : t ∈ band Z) : t ∈ squareBand x h Z := by
          exact Finset.mem_filter.mpr ⟨hz, a * p.2, ha',
            hrearrange.symm ▸ hleft, hrearrange.symm ▸ hright⟩
        change ⟨t, p.2⟩ ∈ roots.sigma Nat.divisors
        apply Finset.mem_sigma.mpr
        constructor
        · apply Finset.mem_union.mpr
          by_cases hsplit : (t : ℝ) ≤ 2 * (X * Y)
          · exact Or.inl (hroot _ (mem_band.mpr ⟨htlo, hsplit⟩))
          · exact Or.inr (hroot _ (mem_band.mpr ⟨lt_of_not_ge hsplit, hthi⟩))
        · apply Nat.mem_divisors.mpr
          refine ⟨⟨p.1, Nat.mul_comm _ _⟩, ?_⟩
          exact Nat.ne_of_gt (Nat.mul_pos (by exact_mod_cast hu0) (by exact_mod_cast hv0))
      · intro p hp q _ he
        have ht : p.1 * p.2 = q.1 * q.2 :=
          congrArg (fun z : Σ _ : ℕ, ℕ => z.1) he
        have hv : p.2 = q.2 := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) he
        have hv0 : 0 < p.2 := by
          exact_mod_cast hY.trans (mem_band.mp (mem_squareCubeBand.mp hp).2.1).1
        rw [← hv] at ht
        exact Prod.ext (Nat.eq_of_mul_eq_mul_right hv0 ht) hv
    _ = _ := by rw [Finset.card_sigma]

private theorem unique_square {x h X : ℝ} {k : ℝ} {u w : ℕ}
    (hX : 0 < X) (hh : h ≤ X) (hk : 1 ≤ k)
    (hu : X < (u : ℝ)) (hw : X < (w : ℝ))
    (hlu : x < k * (u : ℝ)^2) (huu : k * (u : ℝ)^2 ≤ x + h)
    (hlw : x < k * (w : ℝ)^2) (huw : k * (w : ℝ)^2 ≤ x + h) : u = w := by
  have noIncreasing {i j : ℕ} (hi : X < (i : ℝ)) (hij : i < j)
      (hlo : x < k * (i : ℝ)^2) (hhi : k * (j : ℝ)^2 ≤ x + h) : False := by
    have hgap : (i : ℝ) + 1 ≤ (j : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hij
    have hi0 : 0 < (i : ℝ) := hX.trans hi
    have hsum : X < (j : ℝ) + i := by linarith
    have hdiff : 1 ≤ (j : ℝ) - i := by linarith
    have hsquare : X < (j : ℝ)^2 - (i : ℝ)^2 := by
      calc
        X < (j : ℝ) + i := hsum
        _ = 1 * ((j : ℝ) + i) := by ring
        _ ≤ ((j : ℝ) - i) * ((j : ℝ) + i) :=
          mul_le_mul_of_nonneg_right hdiff (by linarith)
        _ = _ := by ring
    have hkdiff : (j : ℝ)^2 - (i : ℝ)^2 ≤ k * ((j : ℝ)^2 - (i : ℝ)^2) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hk (hX.trans hsquare).le
    rw [mul_sub] at hkdiff
    linarith
  rcases lt_trichotomy u w with hlt | heq | hgt
  · exact (noIncreasing hu hlt hlu huw).elim
  · exact heq
  · exact (noIncreasing hw hgt hlw huu).elim

private theorem spacing_bound (x h X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (hh : h ≤ X) :
    (squareCubeBand x h X Y).card ≤
      (band Y).card * ⌊(x + h) / (X^2 * Y^3)⌋₊ := by
  classical
  let a (p : ℕ × ℕ) : ℕ :=
    if hp : p ∈ squareCubeBand x h X Y then
      Classical.choose (mem_squareCubeBand.mp hp).2.2
    else 0
  have ha (p : ℕ × ℕ) (hp : p ∈ squareCubeBand x h X Y) :
      0 < a p ∧ x < (a p : ℝ) * (p.1 : ℝ)^2 * (p.2 : ℝ)^3 ∧
        (a p : ℝ) * (p.1 : ℝ)^2 * (p.2 : ℝ)^3 ≤ x + h := by
    simpa only [a, dif_pos hp] using Classical.choose_spec (mem_squareCubeBand.mp hp).2.2
  let B := ⌊(x + h) / (X^2 * Y^3)⌋₊
  calc
    _ ≤ ((band Y).product (Finset.Icc 1 B)).card := by
      apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (p.2, a p))
      · intro p hp
        obtain ⟨hu, hv, _⟩ := mem_squareCubeBand.mp hp
        have hu' := (mem_band.mp hu).1.le
        have hv' := (mem_band.mp hv).1.le
        obtain ⟨ha0, _, hab⟩ := ha p hp
        have ha0' : 0 ≤ (a p : ℝ) := Nat.cast_nonneg _
        have hden : 0 < X^2 * Y^3 := by positivity
        have hprod : X^2 * Y^3 ≤ (p.1 : ℝ)^2 * (p.2 : ℝ)^3 := by
          gcongr
        have hratio : (a p : ℝ) ≤ (x + h) / (X^2 * Y^3) := by
          apply (le_div_iff₀ hden).2
          calc
            (a p : ℝ) * (X^2 * Y^3) ≤ (a p : ℝ) * ((p.1 : ℝ)^2 * (p.2 : ℝ)^3) :=
              mul_le_mul_of_nonneg_left hprod ha0'
            _ ≤ x + h := by simpa only [← mul_assoc] using hab
        exact Finset.mem_product.mpr ⟨hv, Finset.mem_Icc.mpr
          ⟨ha0, Nat.le_floor hratio⟩⟩
      · intro p hp q hq he
        have hv : p.2 = q.2 := congrArg Prod.fst he
        have hae : a p = a q := congrArg Prod.snd he
        have hpv : 0 < p.2 := by
          exact_mod_cast hY.trans (mem_band.mp (mem_squareCubeBand.mp hp).2.1).1
        have hpv' : (1 : ℝ) ≤ p.2 := by exact_mod_cast hpv
        obtain ⟨ha0, hpl, hpu⟩ := ha p hp
        obtain ⟨_, hql, hqu⟩ := ha q hq
        have ha0' : (1 : ℝ) ≤ a p := by exact_mod_cast ha0
        have hk : 1 ≤ (a p : ℝ) * (p.2 : ℝ)^3 :=
          one_le_mul_of_one_le_of_one_le ha0' (one_le_pow₀ hpv')
        rw [← hae, ← hv] at hql hqu
        rw [mul_right_comm (a p : ℝ) ((p.1 : ℝ)^2) ((p.2 : ℝ)^3)] at hpl hpu
        rw [mul_right_comm (a p : ℝ) ((q.1 : ℝ)^2) ((p.2 : ℝ)^3)] at hql hqu
        exact Prod.ext (unique_square hX hh hk
          (mem_band.mp (mem_squareCubeBand.mp hp).1).1
          (mem_band.mp (mem_squareCubeBand.mp hq).1).1
          hpl hpu hql hqu) hv
    _ = _ := by simp [B]

end OMA.P_mo_481586

theorem OMA.solution : type_of% @OMA.S_mo_481586.main := by
  intro x h X Y hX hY
  exact ⟨OMA.P_mo_481586.weighted_bound x h X Y hX hY,
    OMA.P_mo_481586.spacing_bound x h X Y hX hY⟩
