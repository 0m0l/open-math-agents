import OMAReductions.R_Erdos417_erdos_417_parts_i_R1_H2_R1

-- Reduction Erdos417.erdos_417.parts.i.R1.H2.R1.H2.R1 of step Erdos417.erdos_417.parts.i.R1.H2.R1.H2
-- Credit: @MacChan1203

namespace OMA.R_Erdos417_erdos_417_parts_i_R1_H2_R1_H2_R1

open Nat Set Filter
open scoped Topology

/-!
Separate totients according to their least admissible dyadic exponent.
Only the frequency of one new layer at a time is needed. All exponents
above the cutoff share a factor, so a single scaled totient set controls
the entire remainder without summing overlapping error terms.
-/

/-- A strict contraction at one scale, weaker than regular variation. -/
def H1 : Prop :=
  let V (x : ℝ) := ({k : ℕ | k ∈ range totient ∧ (k : ℝ) ≤ x}.ncard : ℝ)
  ∃ c ∈ Ioo (0 : ℝ) 1, ∀ᶠ x in atTop, V (x / 2) ≤ c * V x

/-- Limiting frequency of the values added at a fixed exponent j.
The subtraction removes any earlier witness as well as efficient odd witnesses. -/
def H2 : Prop :=
  let V (x : ℝ) := ({k : ℕ | k ∈ range totient ∧ (k : ℝ) ≤ x}.ncard : ℝ)
  let O (t x : ℝ) := {k : ℕ | (k : ℝ) ≤ x ∧ ∃ u : ℕ, Odd u ∧ u.totient = k ∧ t * u ≤ (k : ℝ)}
  let A (t : ℝ) (J : ℕ) (x : ℝ) := {k : ℕ | (k : ℝ) ≤ x ∧
    ∃ j < J, ∃ u : ℕ, Odd u ∧ 2 ^ j * u.totient = k ∧ (2*t) * u ≤ (u.totient : ℝ)} \ O t x
  ∀ t ∈ Icc (0 : ℝ) (1/2), ∀ j : ℕ, 0 < j → ∃ a : ℝ,
    Tendsto (fun x ↦ ((A t (j+1) x \ A t j x).ncard : ℝ) / V x) atTop (𝓝 a)

/-- If the regular-variation hypothesis of the first reduction is proved,
the contraction needed here follows already at the single scale 1/2. -/
lemma contraction_from_half
    (h : let V (x : ℝ) := ({k : ℕ | k ∈ range totient ∧ (k : ℝ) ≤ x}.ncard : ℝ)
         Tendsto (fun x ↦ V ((1/2)*x) / V x) atTop (𝓝 (1/2 : ℝ))) : H1 := by
  let T (x : ℝ) := {k : ℕ | k ∈ range totient ∧ (k : ℝ) ≤ x}
  let V (x : ℝ) := ((T x).ncard : ℝ)
  change Tendsto (fun x ↦ V ((1/2)*x) / V x) atTop (𝓝 (1/2 : ℝ)) at h
  refine ⟨3/4,⟨by norm_num, by norm_num⟩,?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (show (1:ℝ)/2 < 3/4 by norm_num)),
    eventually_ge_atTop (0 : ℝ)] with x hx hx0
  have fin : (T x).Finite := (finite_Iic ⌊x⌋₊).subset fun _ hk ↦ Nat.le_floor hk.2
  have hp : 0 < V x := by
    dsimp [V]
    exact_mod_cast (ncard_pos fin).mpr ⟨totient 0, ⟨0,rfl⟩, by simpa using hx0⟩
  change V (x/2) ≤ 3/4 * V x
  change V ((1/2)*x) / V x < 3/4 at hx
  rw [one_div, inv_mul_eq_div] at hx
  exact ((div_lt_iff₀ hp).mp hx).le

/-- Factoring out the common power of two still leaves a totient. -/
lemma large_exponent (j J u : ℕ) (h : J ≤ j) (hu : Odd u) :
    ∃ v : ℕ, 2^J * v.totient = 2^j * u.totient := by
  refine ⟨2 ^ (j-J+1) * u, ?_⟩
  rw [OMA.R_Erdos417_erdos_417_parts_i_R1_H2_R1.totient_two_pow_mul_odd _ _ hu,
    ← mul_assoc, ← pow_add, Nat.add_sub_of_le h]

lemma iterate_halving (V : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ x in atTop, V (x / 2) ≤ c * V x) (J : ℕ) :
    ∀ᶠ x in atTop, V (x / 2^J) ≤ c^J * V x := by
  induction J with
  | zero => simp
  | succ J ih =>
    have ht : Tendsto (fun x : ℝ ↦ x / 2^J) atTop atTop :=
      tendsto_id.atTop_div_const (by positivity)
    filter_upwards [ih, ht.eventually h] with x hi hj
    change V (x / 2^J / 2) ≤ c * V (x / 2^J) at hj
    rw [pow_succ, ← div_div, _root_.pow_succ' c J, mul_assoc]
    exact hj.trans (mul_le_mul_of_nonneg_left hi hc.le)

theorem main : H1 → H2 → OMA.R_Erdos417_erdos_417_parts_i_R1_H2_R1.H2 := by
  intro hscale hlayers
  obtain ⟨c,⟨hc,hc1⟩,hhalf⟩ := hscale
  intro t ht
  let T (x : ℝ) := {k : ℕ | k ∈ range totient ∧ (k : ℝ) ≤ x}
  let V (x : ℝ) := ((T x).ncard : ℝ)
  let O (x : ℝ) := {k : ℕ | (k : ℝ) ≤ x ∧ ∃ u : ℕ, Odd u ∧ u.totient = k ∧ t * u ≤ (k : ℝ)}
  let A (J : ℕ) (x : ℝ) := {k : ℕ | (k : ℝ) ≤ x ∧
    ∃ j < J, ∃ u : ℕ, Odd u ∧ 2 ^ j * u.totient = k ∧ (2*t) * u ≤ (u.totient : ℝ)} \ O x
  let B (x : ℝ) := {k : ℕ | (k : ℝ) ≤ x ∧
    ∃ j u : ℕ, Odd u ∧ 2 ^ j * u.totient = k ∧ (2*t) * u ≤ (u.totient : ℝ)} \ O x
  change ∃ b : ℝ, Tendsto (fun x ↦ ((B x).ncard : ℝ) / V x) atTop (𝓝 b)
  have fin (x : ℝ) : (T x).Finite :=
    (finite_Iic ⌊x⌋₊).subset fun _ hk ↦ Nat.le_floor hk.2
  have fb (x : ℝ) : (B x).Finite :=
    (finite_Iic ⌊x⌋₊).subset fun _ hk ↦ Nat.le_floor hk.1.1
  have sub (J : ℕ) (x : ℝ) : A J x ⊆ B x := by
    rintro k ⟨⟨hx,j,_,u,h⟩,ho⟩
    exact ⟨⟨hx,j,u,h⟩,ho⟩
  have approx (J : ℕ) (x : ℝ) :
      ((B x).ncard : ℝ) - (A J x).ncard ≤ V (x / 2^J) := by
    let f (m : ℕ) := 2^J * m
    have cover : B x \ A J x ⊆ f '' T (x / 2^J) := by
      rintro k ⟨⟨⟨hx,j,u,hu,he,eff⟩,ho⟩,out⟩
      have hj : J ≤ j := le_of_not_gt fun hj ↦
        out ⟨⟨hx,j,hj,u,hu,he,eff⟩,ho⟩
      obtain ⟨v,hv⟩ := large_exponent j J u hj hu
      have eqn := hv.trans he
      refine ⟨v.totient,⟨⟨v,rfl⟩,?_⟩,eqn⟩
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2^J)).2
      rw [mul_comm, ← Nat.cast_ofNat (n := 2) (R := ℝ), ← Nat.cast_pow, ← Nat.cast_mul, eqn]
      exact hx
    have fi := fin (x / 2^J)
    have bound : (B x \ A J x).ncard ≤ (T (x / 2^J)).ncard :=
      (ncard_le_ncard cover (fi.image f)).trans (ncard_image_le fi)
    apply sub_le_iff_le_add.mpr
    dsimp only [V]
    exact_mod_cast (show (B x).ncard ≤ (T (x / 2^J)).ncard + (A J x).ncard from
      (ncard_sdiff_add_ncard_of_subset (sub J x) (fb x)).symm.le.trans (Nat.add_le_add_right bound _))
  have first (x : ℝ) : A 1 x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro k ⟨⟨hx,j,hj,u,hu,he,eff⟩,ho⟩
    have hz : j = 0 := by omega
    rw [hz, pow_zero, one_mul] at he
    subst k
    exact ho ⟨hx,u,hu,rfl,by nlinarith [mul_nonneg ht.1 (Nat.cast_nonneg (α := ℝ) u)]⟩
  have window (J : ℕ) (hJ : 1 ≤ J) :
      ∃ a : ℝ, Tendsto (fun x ↦ ((A J x).ncard : ℝ) / V x) atTop (𝓝 a) := by
    induction J, hJ using Nat.le_induction with
    | base =>
      refine ⟨0,tendsto_const_nhds.congr fun x ↦ ?_⟩
      simp [first]
    | succ J hJ ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hb⟩ := hlayers t ht J hJ
      change Tendsto (fun x ↦ ((A (J+1) x \ A J x).ncard : ℝ) / V x) atTop (𝓝 b) at hb
      refine ⟨b+a,(hb.add ha).congr fun x ↦ ?_⟩
      have inc : A J x ⊆ A (J+1) x := by
        rintro k ⟨⟨hx,j,hj,w⟩,ho⟩
        exact ⟨⟨hx,j,Nat.lt_succ_of_lt hj,w⟩,ho⟩
      rw [← add_div, ← Nat.cast_add,
        ncard_sdiff_add_ncard_of_subset inc ((fb x).subset (sub _ _))]
  apply OMA.R_Erdos417_erdos_417_parts_i_R1.squeeze_mesh
  intro n hn
  have eps : 0 < 1 / (n : ℝ) := by positivity
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc1
  obtain ⟨J,hsmall,hJ⟩ := ((decay.eventually (gt_mem_nhds eps)).and
    (eventually_ge_atTop 1)).exists
  obtain ⟨a,ha⟩ := window J hJ
  refine ⟨a,a+c^J,by linarith,?_⟩
  intro δ hδ
  filter_upwards [iterate_halving V hc hhalf J,
    ha.eventually (Ioo_mem_nhds (show a-δ < a by linarith)
      (show a < a+δ by linarith))] with x htail hw
  have hv : 0 ≤ V x := Nat.cast_nonneg _
  have low : ((A J x).ncard : ℝ) / V x ≤ ((B x).ncard : ℝ) / V x :=
    div_le_div_of_nonneg_right (by exact_mod_cast ncard_le_ncard (sub J x) (fb x)) hv
  have high : ((B x).ncard : ℝ) / V x - ((A J x).ncard : ℝ) / V x ≤ c^J := by
    rw [← sub_div]
    exact div_le_of_le_mul₀ hv (by positivity) ((approx J x).trans htail)
  exact ⟨hw.1.trans_le low, by linarith [hw.2]⟩

end OMA.R_Erdos417_erdos_417_parts_i_R1_H2_R1_H2_R1
