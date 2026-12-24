import OMAStatements.S_arxiv_2405_09134

/-!
# Contracting lattice Rips complexes by rounding once

Astra (OpenAI Codex), AI-generated work, 12 December 2026.

For t the integral part of r, prove the conjecture whenever t ≥ n and
2t ≥ n(n−1). In particular this covers dimensions one through three.
Use the real Helly estimate as in Zaremsky, arXiv:2410.11993. Choose
continuous real centers on the coordinates larger than half the maximum,
and interpolate through probabilities supported on those coordinates.
Rounding only the final real map costs n/2 plus arbitrarily little.
Integer distances allow strict upper bounds of t+1. Local finiteness
identifies the exact weak topology with the usual subspace topology.

For the remaining integer scales, use the range of the known low
dimensional results and a one-step homotopy domination problem. No weak
topology or CW structure needs to be supplied in either hypothesis.
-/

open OMA.S_arxiv_2405_09134
open Finset Filter Topology
namespace OMA.R_arxiv_2405_09134_R2

/-- Twelve integral cases covered on paper by Gupta, Sarkar and Shukla,
arXiv:2511.04238, Theorems 1.2 and 1.3. -/
def H1 : Prop :=
  ∀ n t : ℕ, 4 ≤ n → (n ≤ 5 ∨ n = 6 ∧ 10 ≤ t) → n ≤ t → 2*t < n*(n-1) →
    ContractibleSpace (Realization n t)

/-- A map to the next integer scale with a homotopy left inverse.
One can use the inclusion for the forward map, but any pair works. -/
def H2 : Prop :=
  ∀ n t : ℕ, 6 ≤ n → (n = 6 → t < 10) → n ≤ t → 2*t < n*(n-1) →
    ∃ (f : C(Realization n t, Realization n (↑(t+1 : ℕ) : ℝ)))
      (g : C(Realization n (↑(t+1 : ℕ) : ℝ), Realization n t)),
      (ContinuousMap.id _).Homotopic (g.comp f)

variable {n : ℕ} {r : ℝ}

lemma eval_cont (x : Lattice n) : Continuous (fun p : Realization n r => p.val x) :=
  (continuous_apply x).comp continuous_subtype_val

lemma nz (p : Realization n r) : ∃ x, 0 < p.val x := by
  obtain ⟨s, -, -, h, e⟩ := p.property
  obtain ⟨x,hx,hx'⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ y ∈ s, p.val y) ≠ 0 by rw [e]; exact one_ne_zero)
  exact ⟨x, lt_of_le_of_ne (h x hx) (Ne.symm hx')⟩

lemma near (p : Realization n r) {x y : Lattice n}
    (hx : p.val x ≠ 0) (hy : p.val y ≠ 0) : (l1Distance x y : ℝ) ≤ r := by
  obtain ⟨s, hs, off, -⟩ := p.property
  exact hs x (by_contra fun h => hx (off x h)) y (by_contra fun h => hy (off y h))

lemma finite_star (p : Realization n r) :
    ∃ B : Finset (Lattice n), ∀ᶠ q : Realization n r in 𝓝 p, ∀ x, q.val x ≠ 0 → x ∈ B := by
  obtain ⟨a,ha⟩ := nz p
  obtain ⟨m, hm⟩ := exists_nat_gt r
  let lo : Lattice n := fun i => a i - m
  let hi : Lattice n := fun i => a i + m
  refine ⟨Icc lo hi, ?_⟩
  filter_upwards [(isOpen_lt continuous_const (eval_cont (r := r) a)).mem_nhds ha] with q hq
  intro x hx
  have hp : 0 < q.val a := hq
  have hle : l1Distance a x < m := by exact_mod_cast (near q hp.ne' hx).trans_lt hm
  have hcoord (i) : (a i - x i).natAbs < m :=
    lt_of_le_of_lt (single_le_sum (f := fun j => (a j - x j).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ i)) hle
  rw [mem_Icc]
  constructor <;> intro i <;> dsimp [lo,hi] <;> specialize hcoord i <;> omega

/-- Weak openness on every simplex suffices locally, since only finitely
many supports occur near a probability vector with a positive coordinate. -/
theorem weak_eq (n : ℕ) (r : ℝ) :
    weakTopology n r = (inferInstance : TopologicalSpace (Realization n r)) := by
  classical
  apply le_antisymm
  · exact iSup_le fun _ => continuous_iff_coinduced_le.mp continuous_subtype_val
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨B,hB⟩ := finite_star p
  let good := B.powerset.filter (Small r)
  have step : ∀ᶠ q : Realization n r in 𝓝 p, ∀ s ∈ good, (∀ x ∉ s, q.val x = 0) → q ∈ U := by
    refine good.eventually_all.mpr ?_
    intro s hs
    let D : Set (Realization n r) := {q | ∀ x ∉ s, q.val x = 0}
    by_cases hd : p ∈ D
    · have op := isOpen_coinduced.mp
        (isOpen_iSup_iff.mp hU ⟨s,(mem_filter.mp hs).2⟩)
      obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp op
      have hv : p ∈ V := by
        change (⟨p,hd⟩ : FaceRealization (r := r) s) ∈ Subtype.val ⁻¹' V
        rw [he]
        exact hp
      filter_upwards [hV.mem_nhds hv] with q hq
      intro h
      have hm : (⟨q,h⟩ : FaceRealization (r := r) s) ∈ Subtype.val ⁻¹' V := hq
      rw [he] at hm
      exact hm
    · change ¬ ∀ x ∉ s, p.val x = 0 at hd
      push Not at hd
      obtain ⟨x,hx,h0⟩ := hd
      filter_upwards [(isOpen_ne_fun (eval_cont (r := r) x) continuous_const).mem_nhds h0] with q hq
      intro h
      exact False.elim (hq (h x hx))
  filter_upwards [hB,step] with q hq hh
  let s := B.filter (fun x => q.val x ≠ 0)
  have hs : Small r s := fun _ hu _ hv => near q (mem_filter.mp hu).2 (mem_filter.mp hv).2
  apply hh s (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),hs⟩)
  intro x hx
  by_contra e
  exact hx (mem_filter.mpr ⟨hq x e,e⟩)

lemma taxi_lift (x y : Lattice n) : (∑ i, |(x i : ℝ) - y i|) = (l1Distance x y : ℝ) := by
  unfold l1Distance
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [← Int.cast_sub, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

lemma taxi_convex (x : Lattice n) (R : ℝ) : Convex ℝ {z : Fin n → ℝ | (∑ i, |z i - (x i : ℝ)|) ≤ R} := by
  intro y hy z hz a b ha hb hab
  change (∑ i, |y i - (x i : ℝ)|) ≤ R at hy
  change (∑ i, |z i - (x i : ℝ)|) ≤ R at hz
  calc
    (∑ i, |(a • y + b • z) i - (x i : ℝ)|) ≤ a * (∑ i, |y i - (x i : ℝ)|) + b * (∑ i, |z i - (x i : ℝ)|) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have e : (a • y + b • z) i - (x i : ℝ) =
          a * (y i - x i) + b * (z i - x i) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (x i : ℝ) * hab
      rw [e]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * R + b * R := add_le_add (mul_le_mul_of_nonneg_left hy ha)
      (mul_le_mul_of_nonneg_left hz hb)
    _ = R := by rw [← add_mul, hab, one_mul]

lemma avg_bound {t : ℕ} {s : Finset (Lattice n)} (hs : Small t s) (hc : s.card ≤ n + 1)
    {x} (hx : x ∈ s) :
    (∑ i, |(∑ z ∈ s, (z i : ℝ)) / s.card - x i|) ≤ ((n:ℝ) * t / (n + 1 : ℝ)) := by
  have p : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
  have h : (s.card : ℝ) ≤ n + 1 := by exact_mod_cast hc
  calc
    _ ≤ ∑ i, (∑ z ∈ s, |(z i : ℝ) - x i|) / s.card := by
      refine sum_le_sum fun i _ => ?_
      have e : (∑ z ∈ s, (z i : ℝ)) / s.card - x i =
          (∑ z ∈ s, ((z i : ℝ) - (x i : ℝ))) / s.card := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
        field_simp
      rw [e, abs_div, abs_of_pos p]
      exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) p.le
    _ = (∑ z ∈ s, (∑ i, |(z i : ℝ) - x i|)) / s.card := by
      rw [← sum_div, sum_comm]
    _ ≤ ((s.card : ℝ) - 1) * t / s.card := by
      apply div_le_div_of_nonneg_right _ p.le
      rw [← sum_erase_add _ _ hx, show (∑ i, |(x i : ℝ) - x i|) = 0 by simp, add_zero]
      calc
        _ ≤ ∑ _z ∈ s.erase x, (t:ℝ) := by
          exact sum_le_sum fun z hz => (taxi_lift z x).trans_le (hs z (mem_of_mem_erase hz) x hx)
        _ = _ := by
          rw [sum_const, nsmul_eq_mul, card_erase_of_mem hx, Nat.cast_sub (card_pos.mpr ⟨x,hx⟩),
              Nat.cast_one]
    _ ≤ ((n:ℝ) * t / (n + 1 : ℝ)) := by
      rw [div_le_div_iff₀ p (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) t)]

theorem centers {t : ℕ} {s : Finset (Lattice n)} (hs : Small t s) :
    ∃ z : (Fin n → ℝ), ∀ x ∈ s, (∑ i, |z i - (x i : ℝ)|) ≤ ((n:ℝ) * t / (n + 1 : ℝ)) := by
  classical
  let F (x : Lattice n) := {z : Fin n → ℝ | (∑ i, |z i - (x i : ℝ)|) ≤ ((n:ℝ) * t / (n + 1 : ℝ))}
  have c : (⋂ x ∈ s, F x).Nonempty := by
    refine Convex.helly_theorem' (𝕜 := ℝ) (fun x _ => taxi_convex x _) ?_
    intro I hi hc
    simp only [Module.finrank_pi, Fintype.card_fin] at hc
    have hsmall : Small t I := fun x hx y hy => hs x (hi hx) y (hi hy)
    exact ⟨fun i => (∑ z ∈ I, (z i : ℝ)) / I.card,
      Set.mem_iInter₂.mpr fun _ hx => avg_bound hsmall hc hx⟩
  have hd := Set.mem_iInter₂.mp c.choose_spec
  exact ⟨c.choose, fun i hi => hd i hi⟩

lemma active_pos {p : Realization n r} {x} (h : (∀ y, p.val y < 2 * p.val x)) : 0 < p.val x := by
  linarith [h x]

lemma local_active (p : Realization n r) :
    ∃ x, ∀ᶠ q in 𝓝 p, (∀ y, q.val y < 2 * q.val x) := by
  obtain ⟨B,hB⟩ := finite_star p
  obtain ⟨u,hu⟩ := nz p
  have hub : u ∈ B := hB.self_of_nhds u hu.ne'
  obtain ⟨x,_,hm⟩ := exists_max_image B p.val ⟨u,hub⟩
  have hx := lt_of_lt_of_le hu (hm u hub)
  have hh : ∀ᶠ q : Realization n r in 𝓝 p, ∀ y ∈ B, q.val y < 2 * q.val x := by
    apply B.eventually_all.mpr
    intro y hy
    apply (isOpen_lt (eval_cont y) (continuous_const.mul (eval_cont x))).mem_nhds
    change p.val y < 2 * p.val x
    linarith [hm y hy]
  refine ⟨x,?_⟩
  filter_upwards [hh,hB,(isOpen_lt continuous_const (eval_cont (r := r) x)).mem_nhds hx]
    with q hq hb hxq
  intro y
  by_cases h : q.val y = 0
  · change 0 < q.val x at hxq
    linarith
  exact hq y (hb y h)

lemma active_sub (p : Realization n r) {s : Finset (Lattice n)}
    (off : ∀ x ∉ s, p.val x = 0) :
    ∀ᶠ q in 𝓝 p, ∀ x, (∀ y, q.val y < 2 * q.val x) → x ∈ s := by
  obtain ⟨a, ha⟩ := nz p
  obtain ⟨B,hB⟩ := finite_star p
  have hh : ∀ᶠ q : Realization n r in 𝓝 p, ∀ y ∈ B \ s, 2 * q.val y < q.val a := by
    refine (B \ s).eventually_all.mpr ?_
    intro y hy
    apply (isOpen_lt (continuous_const.mul (eval_cont y)) (eval_cont a)).mem_nhds
    change 2 * p.val y < p.val a
    simpa only [off y (mem_sdiff.mp hy).2, mul_zero] using ha
  filter_upwards [hh,hB] with q hq hb
  intro x h
  by_contra he
  exact (h a).not_ge (hq x (mem_sdiff.mpr ⟨hb x (active_pos h).ne',he⟩)).le

theorem para (n : ℕ) (r : ℝ) : ParacompactSpace (Realization n r) := by
  have : Countable (Lattice n) := by unfold OMA.S_arxiv_2405_09134.Lattice; infer_instance
  have : TopologicalSpace.MetrizableSpace (Lattice n → ℝ) := inferInstance
  have : TopologicalSpace.MetrizableSpace (Realization n r) :=
    Topology.IsEmbedding.subtypeVal.metrizableSpace
  let : MetricSpace (Realization n r) := TopologicalSpace.metrizableSpaceMetric _
  infer_instance

theorem continuous_center (n : ℕ) (r : ℝ) :
    ∃ g : C(Realization n r, (Fin n → ℝ)), ∀ p x, (∀ y, p.val y < 2 * p.val x) → (∑ i, |(g p) i - (x i : ℝ)|) ≤ ((n:ℝ) * (⌊r⌋₊ : ℝ) / (n + 1 : ℝ)) := by
  classical
  have := para n r
  let F : Realization n r → Set ((Fin n → ℝ)) :=
    fun p => {z | ∀ x, (∀ y, p.val y < 2 * p.val x) → (∑ i, |z i - (x i : ℝ)|) ≤ ((n:ℝ) * (⌊r⌋₊ : ℝ) / (n + 1 : ℝ))}
  have hc (p) : Convex ℝ (F p) := fun _ hy _ hz _ _ ha hb e x hx =>
    taxi_convex x _ (hy x hx) (hz x hx) ha hb e
  apply exists_continuous_forall_mem_convex_of_local_const (t := F) hc
  intro p
  obtain ⟨s,hs,off,-⟩ := p.property
  have hf : Small ⌊r⌋₊ s := by
    intro x hx y hy
    exact_mod_cast Nat.le_floor (hs x hx y hy)
  obtain ⟨z,hz⟩ := centers hf
  exact ⟨z,(active_sub p off).mono fun _ hh x hx => hz x (hh x hx)⟩

lemma conv_probs (A : Lattice n → Prop) : Convex ℝ ({w : Lattice n → ℝ | (∀ x, 0 ≤ w x) ∧ (∀ x, w x ≠ 0 → A x) ∧
      ∃ s : Finset (Lattice n), (∀ x ∉ s, w x = 0) ∧ ∑ x ∈ s, w x = 1}) := by
  classical
  rintro p ⟨hp,hpa,s,hs,he⟩ q ⟨hq,hqa,t,ht,hf⟩ a b ha hb hab
  refine ⟨fun x => add_nonneg (mul_nonneg ha (hp x)) (mul_nonneg hb (hq x)),
    fun x hx => ?_, s ∪ t, fun x h => ?_, ?_⟩
  · by_contra h
    have u : p x = 0 := by_contra fun hp' => h (hpa _ hp')
    have v : q x = 0 := by_contra fun hq' => h (hqa _ hq')
    exact hx (by simp [u,v])
  · rw [mem_union,not_or] at h
    simp [hs _ h.1,ht _ h.2]
  · have hp' : ∑ x ∈ s ∪ t, p x = 1 := (sum_subset subset_union_left
      (fun x _ hx => hs x hx)).symm.trans he
    have hq' : ∑ x ∈ s ∪ t, q x = 1 := (sum_subset subset_union_right
      (fun x _ hx => ht x hx)).symm.trans hf
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
      ← mul_sum, hp', hq', mul_one, hab]

lemma prob_of (p : Realization n r) (A : Lattice n → Prop)
    (hp : ∀ x, p.val x ≠ 0 → A x) : p.val ∈ {w : Lattice n → ℝ | (∀ x, 0 ≤ w x) ∧ (∀ x, w x ≠ 0 → A x) ∧
      ∃ s : Finset (Lattice n), (∀ x ∉ s, w x = 0) ∧ ∑ x ∈ s, w x = 1} := by
  obtain ⟨s,_,ho,hn,he⟩ := p.property
  exact ⟨fun x => by
    by_cases h : x ∈ s
    · exact hn x h
    · exact (ho x h).ge, hp, s, ho, he⟩

lemma realize {A : Lattice n → Prop} {p : Lattice n → ℝ} (hp : p ∈ {w : Lattice n → ℝ | (∀ x, 0 ≤ w x) ∧ (∀ x, w x ≠ 0 → A x) ∧
      ∃ s : Finset (Lattice n), (∀ x ∉ s, w x = 0) ∧ ∑ x ∈ s, w x = 1})
    (hd : ∀ x, A x → ∀ y, A y → (l1Distance x y : ℝ) ≤ r) :
    ∃ s : Finset (Lattice n), Small r s ∧
      (∀ x ∉ s, p x = 0) ∧ (∀ x ∈ s, 0 ≤ p x) ∧ ∑ x ∈ s, p x = 1 := by
  classical
  obtain ⟨hn,hA,s,ho,he⟩ := hp
  have h (x) (hx : x ∈ s.filter (fun y => p y ≠ 0)) := hA x (mem_filter.mp hx).2
  refine ⟨s.filter (fun x => p x ≠ 0), fun x hx y hy => hd x (h x hx) y (h y hy),
    fun x hx => ?_, fun x _ => hn x, ?_⟩
  · by_contra e
    exact hx (mem_filter.mpr ⟨by_contra fun he' => e (ho x he'),e⟩)
  · rw [← he]
    exact sum_subset (filter_subset _ _) (fun x hx h' => by_contra fun e =>
      h' (mem_filter.mpr ⟨hx, e⟩))

theorem choose_prob {X : Type} [TopologicalSpace X] [NormalSpace X] [ParacompactSpace X]
    (A : X → Lattice n → Prop)
    (h : ∀ p, ∃ x, ∀ᶠ q in 𝓝 p, A q x)
    (hd : ∀ p x, A p x → ∀ y, A p y → (l1Distance x y : ℝ) ≤ r) :
    ∃ f : C(X, Realization n r), ∀ p x, (f p).val x ≠ 0 → A p x := by
  classical
  have loc (p) : ∃ c, ∀ᶠ q in 𝓝 p, c ∈ {w : Lattice n → ℝ | (∀ x, 0 ≤ w x) ∧ (∀ x, w x ≠ 0 → A q x) ∧
      ∃ s : Finset (Lattice n), (∀ x ∉ s, w x = 0) ∧ ∑ x ∈ s, w x = 1} := by
    obtain ⟨x,hx⟩ := h p
    refine ⟨fun y => if y = x then (1:ℝ) else 0, ?_⟩
    filter_upwards [hx] with q hq
    refine ⟨fun y => by by_cases e : y = x <;> simp [e], fun y hy => ?_, {x}, fun y hy => ?_, by simp⟩
    · by_cases he : y = x
      · exact he ▸ hq
      · simp [he] at hy
    · exact if_neg (show y ≠ x from by simpa using hy)
  obtain ⟨f,hf⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun p => {w : Lattice n → ℝ | (∀ x, 0 ≤ w x) ∧ (∀ x, w x ≠ 0 → A p x) ∧
      ∃ s : Finset (Lattice n), (∀ x ∉ s, w x = 0) ∧ ∑ x ∈ s, w x = 1}) (fun p => conv_probs _) loc
  exact ⟨⟨fun p => ⟨f p, realize (hf p) (hd p)⟩, f.continuous.subtype_mk _⟩,
    fun p => (hf p).2.1⟩

theorem slide {X : Type} [TopologicalSpace X] (f g : C(X, Realization n r))
    (cross : ∀ p x y, (f p).val x ≠ 0 → (g p).val y ≠ 0 → (l1Distance x y : ℝ) ≤ r) :
    f.Homotopic g := by
  classical
  let H (u : unitInterval × X) : Lattice n → ℝ :=
    (1 - u.1.val) • (f u.2).val + u.1.val • (g u.2).val
  have hc : Continuous H := by
    unfold H
    fun_prop
  have h (u) : ∃ s : Finset (Lattice n), Small r s ∧
      (∀ x ∉ s, H u x = 0) ∧ (∀ x ∈ s, 0 ≤ H u x) ∧ ∑ x ∈ s, H u x = 1 := by
    let A (x) := (f u.2).val x ≠ 0 ∨ (g u.2).val x ≠ 0
    refine realize (A := A) (conv_probs A (prob_of _ A (fun _ h => Or.inl h))
      (prob_of _ A (fun _ h => Or.inr h)) (sub_nonneg.mpr u.1.property.2)
      u.1.property.1 (sub_add_cancel _ _)) ?_
    rintro x (hx|hx) y (hy|hy)
    · exact near _ hx hy
    · exact cross _ _ _ hx hy
    · have e : l1Distance x y = l1Distance y x := by
        unfold l1Distance
        refine sum_congr rfl fun i _ => ?_
        omega
      rw [e]
      exact cross _ _ _ hy hx
    · exact near _ hx hy
  refine ⟨⟨⟨fun u => ⟨H u,h u⟩, hc.subtype_mk _⟩,fun p => Subtype.ext ?_,fun p => Subtype.ext ?_⟩⟩
  · change H (0,p) = (f p).val
    simp [H]
  · change H (1,p) = (g p).val
    simp [H]

lemma pair_near {b : ℝ} (hb : b < 1) {p : (Fin n → ℝ)} {x y : Lattice n}
    (hx : (∀ i, |p i - (x i : ℝ)| < b)) (hy : (∀ i, |p i - (y i : ℝ)| < b)) : l1Distance x y ≤ n := by
  calc
    _ ≤ ∑ _i : Fin n, (1:ℕ) := by
      refine sum_le_sum fun i _ => ?_
      have h : |(x i : ℝ) - (y i : ℝ)| < 2 := by
        rw [abs_lt]
        have h1 := abs_lt.mp (hx i)
        have h2 := abs_lt.mp (hy i)
        constructor <;> linarith
      have hi : |x i - y i| < 2 := by exact_mod_cast h
      rw [abs_lt] at hi
      omega
    _ = n := by simp

lemma rounding {b : ℝ} (hb : 1/2 < b) (hb' : b < 1) (hr : (n:ℝ) ≤ r) :
    ∃ f : C((Fin n → ℝ), Realization n r), ∀ p x, (f p).val x ≠ 0 → (∀ i, |p i - (x i : ℝ)| < b) := by
  apply choose_prob (n := n) (X := Fin n → ℝ) (A := fun p x => ∀ i, |p i - (x i : ℝ)| < b)
  · intro p
    let x : Lattice n := fun i => round (p i)
    refine ⟨x, Filter.eventually_all.mpr fun i => ?_⟩
    exact (isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const).mem_nhds
      ((abs_sub_round (p i)).trans_lt hb)
  · exact fun _ _ hx _ hy => le_trans (by exact_mod_cast pair_near hb' hx hy :
        (l1Distance _ _ : ℝ) ≤ (n:ℝ)) hr

lemma one_error (hr : 0 ≤ r) {b : ℝ}
    (hb : ((n:ℝ) * (⌊r⌋₊ : ℝ) / (n + 1 : ℝ)) + n * b < (⌊r⌋₊ : ℝ) + 1)
    {p : (Fin n → ℝ)} {x y : Lattice n} (hx : (∑ i, |p i - (x i : ℝ)|) ≤ ((n:ℝ) * (⌊r⌋₊ : ℝ) / (n + 1 : ℝ))) (hy : (∀ i, |p i - (y i : ℝ)| < b)) :
    (l1Distance x y : ℝ) ≤ r := by
  have h : (l1Distance x y : ℝ) < (⌊r⌋₊ : ℝ) + 1 := by
    refine lt_of_le_of_lt ?_ hb
    rw [← taxi_lift]
    calc
      _ ≤ ∑ i, (|p i - (x i : ℝ)| + b) := by
        refine sum_le_sum fun i _ => ?_
        exact (abs_sub_le (x i : ℝ) (p i) (y i : ℝ)).trans
          (add_le_add (abs_sub_comm _ _).le (hy i).le)
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
        exact add_le_add_left hx _
  have hn : l1Distance x y < ⌊r⌋₊ + 1 := by exact_mod_cast h
  exact le_trans (by exact_mod_cast Nat.le_of_lt_succ hn :
    (l1Distance x y : ℝ) ≤ (⌊r⌋₊ : ℝ)) (Nat.floor_le hr)

/-- A continuous real map close to the large coordinates suffices. -/
theorem via_centers (hr : (n:ℝ) ≤ r) {b : ℝ} (hb : 1/2 < b) (hb' : b < 1)
    (h : ((n:ℝ) * (⌊r⌋₊ : ℝ) / (n + 1 : ℝ)) + n * b < (⌊r⌋₊ : ℝ) + 1) :
    @ContractibleSpace (Realization n r) (weakTopology n r) := by
  rw [weak_eq]
  have := para n r
  obtain ⟨f,hf⟩ := rounding hb hb' hr
  obtain ⟨g,hg⟩ := continuous_center n r
  obtain ⟨m,hm⟩ := choose_prob (n := n) (X := Realization n r) (r := r)
    (fun p x => ∀ y, p.val y < 2 * p.val x) local_active (fun p _ hx _ hy =>
    near p (active_pos hx).ne' (active_pos hy).ne')
  have h1 : (ContinuousMap.id _).Homotopic m :=
    slide _ _ fun p _ _ hx hy => near p hx (active_pos (hm p _ hy)).ne'
  have h2 : m.Homotopic (f.comp g) :=
    slide _ _ fun p x y hx hy => one_error ((Nat.cast_nonneg n).trans hr) h
      (hg p x (hm p x hx)) (hf (g p) y hy)
  obtain ⟨x,hx⟩ := ((id_nullhomotopic ((Fin n → ℝ))).comp_left g).comp_right f
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨x,h1.trans (h2.trans hx)⟩

lemma slack (n t : ℕ) (ht : n * (n - 1) ≤ 2 * t) :
    ∃ b : ℝ, 1/2 < b ∧ b < 1 ∧ ((n:ℝ) * t / (n + 1 : ℝ)) + n * b < (t:ℝ) + 1 := by
  have htn : n * n ≤ 2 * t + n := by
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_one_sub_one] at ht
      nlinarith
  have htr : (n : ℝ) * n ≤ 2 * t + n := by exact_mod_cast htn
  have h : ((n:ℝ) * t / (n + 1 : ℝ)) + n * (1/2) < (t:ℝ) + 1 := by
    rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
    nlinarith
  have v : ∀ᶠ b : ℝ in 𝓝 (1/2:ℝ), b < 1 :=
    (isOpen_lt continuous_id continuous_const).mem_nhds (show (1/2:ℝ) < 1 by norm_num)
  have w : ∀ᶠ b : ℝ in 𝓝 (1/2:ℝ), ((n:ℝ) * t / (n + 1 : ℝ)) + n * b < (t:ℝ) + 1 :=
    (isOpen_lt (continuous_const.add (continuous_const.mul continuous_id))
        continuous_const).mem_nhds h
  have u : ∀ᶠ b : ℝ in 𝓝[>] (1/2:ℝ), 1/2 < b := self_mem_nhdsWithin
  exact (u.and ((v.and w).filter_mono nhdsWithin_le_nhds)).exists

/-- Contractibility at scales at least n and at least n choose 2. -/
theorem contract (n : ℕ) (r : ℝ) (hr : (n:ℝ) ≤ r) (hq : n * (n - 1) ≤ 2 * ⌊r⌋₊) :
    @ContractibleSpace (Realization n r) (weakTopology n r) := by
  obtain ⟨b,hb,hb',h⟩ := slack _ _ hq
  exact via_centers hr hb hb' h

theorem through_three (n : ℕ) (r : ℝ) (hd : n ≤ 3) (hr : (n:ℝ) ≤ r) :
    @ContractibleSpace (Realization n r) (weakTopology n r) := by
  apply contract _ _ hr
  have hx := Nat.le_floor hr
  have h : n * (n - 1) ≤ n * 2 := Nat.mul_le_mul_left n (by omega)
  omega

/-- Downward induction over just the untreated integers. -/
lemma integers (h₁ : H1) (h₂ : H2) (n t : ℕ) (hnt : n ≤ t) :
    ContractibleSpace (Realization n t) := by
  suffices ∀ k a : ℕ, n ≤ a → n * (n - 1) ≤ 2 * a + k →
      ContractibleSpace (Realization n a) from this (n*(n-1)) t hnt (by omega)
  intro k
  induction k with
  | zero =>
    intro a ha h
    have h' := contract n a (by exact_mod_cast ha) (by simpa using h)
    rwa [weak_eq] at h'
  | succ k ih =>
    intro a ha h
    by_cases hi : n * (n - 1) ≤ 2 * a
    · have h' := contract n a (by exact_mod_cast ha) (by simpa using hi)
      rwa [weak_eq] at h'
    have hn : 4 ≤ n := by
      by_contra! hf
      have := Nat.mul_le_mul_left n (show n-1 ≤ 2 by omega)
      omega
    by_cases lo : n ≤ 5 ∨ n = 6 ∧ 10 ≤ a
    · exact h₁ n a hn lo ha (by omega)
    obtain ⟨f,g,he⟩ := h₂ n a (by omega) (by omega) ha (by omega)
    have := ih (a+1) (by omega) (by omega)
    obtain ⟨x,hx⟩ := ((id_nullhomotopic (Realization n (↑(a+1 : ℕ) : ℝ))).comp_left f).comp_right g
    exact (contractible_iff_id_nullhomotopic _).mpr ⟨x, he.trans hx⟩

lemma scales (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    Nonempty (Realization n r ≃ₜ Realization n (⌊r⌋₊ : ℝ)) := by
  have h (s : Finset (Lattice n)) : Small r s ↔ Small (⌊r⌋₊ : ℝ) s := by
    constructor
    · intro hs x hx y hy
      exact_mod_cast Nat.le_floor (hs x hx y hy)
    · intro hs x hx y hy
      exact (hs x hx y hy).trans (Nat.floor_le hr)
  refine ⟨{ toFun := fun p => ⟨p.val, ?_⟩
            invFun := fun q => ⟨q.val, ?_⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := continuous_induced_rng.mpr continuous_subtype_val
            continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val }⟩
  · obtain ⟨s,hs,he⟩ := p.property
    exact ⟨s,(h s).mp hs,he⟩
  · obtain ⟨s,hs,he⟩ := q.property
    exact ⟨s,(h s).mpr hs,he⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2405_09134.main := by
  intro h₁ h₂ n r _ hr
  rw [weak_eq]
  obtain ⟨e⟩ := scales n r ((Nat.cast_nonneg n).trans hr)
  have := integers h₁ h₂ n ⌊r⌋₊ (Nat.le_floor hr)
  exact e.toHomotopyEquiv.contractibleSpace

end OMA.R_arxiv_2405_09134_R2
