import OMAReductions.R_Arxiv_2406_10319_pittel_hyperbola_threshold_R1
import Mathlib

-- Adapted from skyho0526's Apache-2.0 licensed proof of Pittel's stable-matching hyperbola threshold
-- (github.com/skyho0526/pittel-hyperbola, Palomar PALOMAR-2026-12-08-000033,
-- Apache License Version 2.0, https://www.apache.org/licenses/LICENSE-2.0).
-- Credit: @chenran818

open Filter MeasureTheory StableMarriage Arxiv.«2406.10319»
open scoped Topology

namespace PittelHyperbola

noncomputable def f80 (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ ↦ (Fintype.card α : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))
lemma e3 {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    f80 α a = (Fintype.card α : ENNReal)⁻¹ := rfl
lemma f48 (n : ℕ) (p : unitInterval) (ε : ℝ) :
    Finite (Profile n × Admissibility n) ∧ Finite (PartialMatching n) ∧
      MeasurableSet (hyperbolaEvent n p ε) ∧
      MeasurableSet (hyperbolaEvent n p ε)ᶜ ∧ IsProbabilityMeasure (marketLaw n p) := by
  classical
  have hmatching : Finite (PartialMatching n) :=
    Finite.of_injective PartialMatching.pairs (fun _ _ h => PartialMatching.ext h)
  have hevent : MeasurableSet (hyperbolaEvent n p ε) := MeasurableSet.of_discrete
  exact ⟨inferInstance, hmatching, hevent, hevent.compl, by unfold marketLaw; infer_instance⟩
lemma d37 {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (I : Finset ι) (E : ι → Set Ω) (hE : ∀ i ∈ I, MeasurableSet (E i)) :
    (∫⁻ ω, ∑ i ∈ I, (E i).indicator (1 : Ω → ENNReal) ω ∂μ) =
        ∑ i ∈ I, μ (E i) ∧
      μ (⋃ i ∈ I, E i) ≤ ∫⁻ ω, ∑ i ∈ I, (E i).indicator (1 : Ω → ENNReal) ω ∂μ := by
  have hsum : (∫⁻ ω, ∑ i ∈ I, (E i).indicator (1 : Ω → ENNReal) ω ∂μ) =
      ∑ i ∈ I, μ (E i) := by
    have hm (i : ι) (hi : i ∈ I) : Measurable ((E i).indicator (1 : Ω → ENNReal)) :=
      (show Measurable (1 : Ω → ENNReal) from measurable_const).indicator (hE i hi)
    rw [lintegral_finsetSum I hm]
    exact Finset.sum_congr rfl fun i hi => lintegral_indicator_one (hE i hi)
  exact ⟨hsum, hsum.symm ▸ measure_biUnion_finset_le I E⟩
lemma e33 {C : ℝ} (hC : 0 < C) (hC' : C < 9 / 4) :
    ∃ h v : ℝ, 0 < h ∧ 0 < v ∧ h < (3 / 2 : ℝ)⁻¹ ∧
      (1 + v) / (3 / 2 - h) < (3 / 2 + (3 / 2 : ℝ)⁻¹ - 2 * h) / 2 ∧
      (1 + v) / (3 / 2 - h) * Real.sqrt C < 1 := by
  have hs : Real.sqrt C < 3 / 2 := by
    have hsq := Real.sq_sqrt hC.le
    nlinarith [Real.sqrt_nonneg C, sq_nonneg (Real.sqrt C - 3 / 2)]
  let h := min (1 / 12 : ℝ) ((3 / 2 - Real.sqrt C) / (2 * (1 + Real.sqrt C)))
  have hh : 0 < h := lt_min (by norm_num) (div_pos (sub_pos.mpr hs) (by positivity))
  have h12 : h ≤ 1 / 12 := min_le_left _ _
  have hd : (0 : ℝ) < 3 / 2 - h := by linarith
  refine ⟨h, h, hh, hh, by norm_num; linarith, ?_, ?_⟩
  · have hα : (1 + h) / (3 / 2 - h) < 1 := (div_lt_iff₀ hd).mpr (by linarith)
    have hβ : 1 ≤ (3 / 2 + (3 / 2 : ℝ)⁻¹ - 2 * h) / 2 := by norm_num; linarith
    exact hα.trans_le hβ
  · have hb := (le_div_iff₀ (show 0 < 2 * (1 + Real.sqrt C) by positivity)).mp
      (min_le_right (1 / 12 : ℝ) ((3 / 2 - Real.sqrt C) / (2 * (1 + Real.sqrt C))))
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ hd).mpr (by linarith)
lemma aux_sequence_to_isup {S : ℕ → Type*} (f : ∀ n, S n → ENNReal)
    (h : ∀ (ns : ℕ → ℕ), StrictMono ns → ∀ p : ∀ i, S (ns i),
      Tendsto (fun i => f (ns i) (p i)) atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ p : S n, f n p) atTop (𝓝 0) := by
  classical
  refine tendsto_order.2 ⟨fun a ha => (not_lt_bot ha).elim, ?_⟩
  intro b hb
  by_contra he
  have hfreq : ∃ᶠ n : ℕ in atTop, b ≤ ⨆ p : S n, f n p := by
    simpa only [Filter.Frequently, not_le] using he
  obtain ⟨a, ha, hab⟩ := exists_between hb
  obtain ⟨ns, hns, hnsb⟩ : ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ i, b ≤ ⨆ p : S (ns i), f (ns i) p := by
    choose u hu hub using frequently_atTop.mp hfreq
    obtain ⟨v, hv, huv⟩ := strictMono_subseq_of_id_le hu
    exact ⟨u ∘ v, huv, fun i => hub (v i)⟩
  have hp (i : ℕ) : ∃ p : S (ns i), a < f (ns i) p := by
    by_contra! hevery
    exact (not_lt_of_ge (iSup_le hevery)) (hab.trans_le (hnsb i))
  choose p hp using hp
  obtain ⟨i, hi⟩ := ((tendsto_order.mp (h ns hns p)).2 a ha).exists
  exact (not_lt_of_ge (hp i).le) hi
def f77 {n : ℕ} (p : Profile n) (M : PartialMatching n) (m w : Fin n) : Prop :=
  ∀ v, (m, v) ∈ M.pairs → p.manRank m w ≤ p.manRank m v
def f40 {n : ℕ} (p : Profile n) (M : PartialMatching n) (m w : Fin n) : Prop :=
  ∀ u, (u, w) ∈ M.pairs → p.womanRank w m ≤ p.womanRank w u
lemma f28 {n : ℕ} {p : Profile n} {A : Admissibility n}
    {M : PartialMatching n} (hM : IsPartialStable p A M) (m w : Fin n) :
    (f77 p M m w ↔
      ∀ v, A (m, v) → p.manRank m v < p.manRank m w → ¬ f40 p M m v) ∧
    (f40 p M m w ↔
      ∀ u, A (u, w) → p.womanRank w u < p.womanRank w m → ¬ f77 p M u w) ∧
    (A (m, w) → ((m, w) ∈ M.pairs ↔ f77 p M m w ∧ f40 p M m w)) := by
  classical
  have hm : ∀ {u v}, ¬ (u, v) ∈ M.pairs → f77 p M u v →
      ∀ v', (u, v') ∈ M.pairs → p.manRank u v < p.manRank u v' := by
    intro u v huv h v' hv'
    apply lt_of_le_of_ne (h v' hv')
    intro heq
    exact huv ((p.manRank u).injective heq ▸ hv')
  have hw : ∀ {u v}, ¬ (u, v) ∈ M.pairs → f40 p M u v →
      ∀ u', (u', v) ∈ M.pairs → p.womanRank v u < p.womanRank v u' := by
    intro u v huv h u' hu'
    apply lt_of_le_of_ne (h u' hu')
    intro heq
    exact huv ((p.womanRank v).injective heq ▸ hu')
  have hselfM {u v} (h : (u, v) ∈ M.pairs) : f77 p M u v := by
    intro v' hv'
    have he := congrArg Prod.snd (M.left_inj h hv' rfl)
    change v = v' at he
    rw [he]
  have hselfW {u v} (h : (u, v) ∈ M.pairs) : f40 p M u v := by
    intro u' hu'
    have he := congrArg Prod.fst (M.right_inj h hu' rfl)
    change u = u' at he
    rw [he]
  refine ⟨?_, ?_, fun ha => ⟨fun h => ⟨hselfM h, hselfW h⟩, ?_⟩⟩
  · constructor
    · intro h v ha hlt hb
      have hnot : (m, v) ∉ M.pairs := fun hv => (not_lt_of_ge (h v hv)) hlt
      have hyes : f77 p M m v := fun v' hv' => hlt.le.trans (h v' hv')
      exact hM.2 m v ⟨ha, hm hnot hyes, hw hnot hb⟩
    · intro h v hv
      exact le_of_not_gt fun hlt => h v (hM.1 _ hv) hlt (hselfW hv)
  · constructor
    · intro h u ha hlt hb
      have hnot : (u, w) ∉ M.pairs := fun hu => (not_lt_of_ge (h u hu)) hlt
      have hyes : f40 p M u w := fun u' hu' => hlt.le.trans (h u' hu')
      exact hM.2 u w ⟨ha, hm hnot hb, hw hnot hyes⟩
    · intro h u hu
      exact le_of_not_gt fun hlt => h u (hM.1 _ hu) hlt (hselfM hu)
  · rintro ⟨h₁, h₂⟩
    by_contra hnot
    exact hM.2 m w ⟨ha, hm hnot h₁, hw hnot h₂⟩
def f29 {E : Type*} (better : E → E → Prop) (a : E → Prop) (e : E) : Prop :=
  ∀ f, better e f → ¬ a f
def f17 {E : Type*} (better : E → E → Prop) : ℕ → (E → Prop) × (E → Prop)
  | 0 => (fun _ => False, fun _ => True)
  | k + 1 => (f29 better (f17 better k).2,
      f29 better (f17 better k).1)
lemma e7 {E : Type*} (better : E → E → Prop) :
    Antitone (f29 better) :=
  fun _ _ hab _ h f hf haf => h f hf (hab f haf)
lemma e90 {E : Type*} (better : E → E → Prop) {a : E → Prop}
    (ha : f29 better a = a) :
    Monotone (fun k => (f17 better k).1) ∧
    Antitone (fun k => (f17 better k).2) ∧
    ∀ k, (f17 better k).1 ≤ a ∧ a ≤ (f17 better k).2 := by
  have hanti := e7 better
  have hstep (k : ℕ) :
      (f17 better k).1 ≤ (f17 better (k + 1)).1 ∧
      (f17 better (k + 1)).2 ≤ (f17 better k).2 := by
    induction k with
    | zero => exact ⟨fun _ h => h.elim, fun _ _ => trivial⟩
    | succ k ih => exact ⟨hanti ih.2, hanti ih.1⟩
  refine ⟨monotone_nat_of_le_succ fun k => (hstep k).1,
    antitone_nat_of_succ_le fun k => (hstep k).2, ?_⟩
  intro k
  induction k with
  | zero => exact ⟨fun _ h => h.elim, fun _ _ => trivial⟩
  | succ k ih =>
    change f29 better (f17 better k).2 ≤ a ∧
      a ≤ f29 better (f17 better k).1
    exact ⟨by simpa [ha] using hanti ih.2, by simpa [ha] using hanti ih.1⟩
def c31 {n : ℕ} (p : Profile n) (A : Admissibility n) :
    ((Fin n × Fin n) ⊕ (Fin n × Fin n)) → ((Fin n × Fin n) ⊕ (Fin n × Fin n)) → Prop
  | .inl (m, w), .inr (m', v) => m = m' ∧ A (m, v) ∧ p.manRank m v < p.manRank m w
  | .inr (m, w), .inl (u, w') => w = w' ∧ A (u, w) ∧ p.womanRank w u < p.womanRank w m
  | _, _ => False
def f26 {n : ℕ} (p : Profile n) (M : PartialMatching n) :
    ((Fin n × Fin n) ⊕ (Fin n × Fin n)) → Prop
  | .inl (m, w) => f77 p M m w
  | .inr (m, w) => f40 p M m w
lemma c94 {n : ℕ} {p : Profile n} {A : Admissibility n}
    {M : PartialMatching n} (hM : IsPartialStable p A M) :
    f29 (c31 p A) (f26 p M) =
      f26 p M := by
  funext e
  apply propext
  rcases e with ⟨m, w⟩ | ⟨m, w⟩
  · constructor
    · intro h
      exact (f28 hM m w).1.mpr fun v ha hv => h (.inr (m, v)) ⟨rfl, ha, hv⟩
    · intro h f hf
      rcases f with ⟨u, v⟩ | ⟨u, v⟩
      · exact hf.elim
      · obtain ⟨rfl, ha, hv⟩ := hf
        exact (f28 hM m w).1.mp h v ha hv
  · constructor
    · intro h
      exact (f28 hM m w).2.1.mpr fun u ha hu => h (.inl (u, w)) ⟨rfl, ha, hu⟩
    · intro h f hf
      rcases f with ⟨u, v⟩ | ⟨u, v⟩
      · obtain ⟨rfl, ha, hu⟩ := hf
        exact (f28 hM m w).2.1.mp h u ha hu
      · exact hf.elim
noncomputable def f23 (m : ℕ) (z : ℝ) : ℝ :=
  z ^ (m - 1) * Real.exp (-z) / ((m - 1).factorial : ℝ)
lemma f92 (m : ℕ) (hm : 1 ≤ m) {l : ℝ} (hl : l < 1) :
    (∫ z : ℝ in Set.Ioi 0, Real.exp (l * z) * f23 m z) =
      (1 - l)⁻¹ ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hr : 0 < 1 - l := by linarith
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hk hr
  rw [Real.Gamma_nat_eq_factorial, one_div] at h
  have hleft (t : ℝ) : t ^ ((k : ℝ) + 1 - 1) = t ^ k := by
    rw [show (k : ℝ) + 1 - 1 = k by ring, Real.rpow_natCast]
  have hright : (1 - l)⁻¹ ^ ((k : ℝ) + 1) = (1 - l)⁻¹ ^ k.succ := by
    rw [← Nat.cast_succ, Real.rpow_natCast]
  simp_rw [hleft, hright] at h
  have heq : ∀ z : ℝ, Real.exp (l * z) * f23 k.succ z =
      (z^k * Real.exp (-((1 - l) * z))) / (k.factorial : ℝ) := by
    intro z
    rw [f23, Nat.succ_sub_one, ← mul_div_assoc,
      mul_left_comm, ← Real.exp_add]
    congr 4
    ring
  simp_rw [heq]
  rw [integral_div, h]
  field_simp
lemma d68 (m : ℕ) (hm : 2 ≤ m) :
    (∫ z : ℝ in Set.Ioi 0, Real.exp ((Real.exp 1 - 1) / m * z) * f23 m z) =
      (1 - (Real.exp 1 - 1) / m)⁻¹ ^ m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h := Real.exp_one_lt_three
  exact f92 m (by omega) ((div_lt_one (by positivity)).mpr (by linarith))
lemma b58 (m : ℕ) (hm : 2 ≤ m)
    (hlarge : 2 * (Real.exp 1 - 1) ≤ m) :
    (∫ z : ℝ in Set.Ioi 0, Real.exp ((Real.exp 1 - 1) / m * z) * f23 m z) ≤
      Real.exp (2 * (Real.exp 1 - 1)) := by
  rw [d68 m hm]
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  set b := Real.exp 1 - 1
  have hb : 0 ≤ b := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  have hx : b / (m : ℝ) ≤ 1 / 2 := (div_le_iff₀ hm').mpr (by linarith)
  have hr : 0 < 1 - b / (m : ℝ) := by linarith
  have he : -Real.log (1 - b / (m : ℝ)) ≤ 2 * (b / m) := by
    have hl := Real.one_sub_inv_le_log_of_pos hr
    have hi : (1 - b / (m : ℝ))⁻¹ - 1 ≤ 2 * (b / m) := by
      rw [sub_le_iff_le_add]
      rw [← one_div]
      apply (div_le_iff₀ hr).2
      nlinarith [mul_nonneg (div_nonneg hb hm'.le) (show 0 ≤ 1 - 2 * (b / m) by linarith)]
    linarith
  calc
    _ = Real.exp ((m : ℝ) * (-Real.log (1 - b / (m : ℝ)))) := by
      rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log hr]
    _ ≤ Real.exp (2 * b) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ (m : ℝ) * (2 * (b / m)) := mul_le_mul_of_nonneg_left he hm'.le
        _ = _ := by field_simp
lemma f79 {R : Type*} [CommSemiring R] (x : R) (s : Multiset R) (k : ℕ) :
    (x ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + x * s.esymm k := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.prod_cons, ← Multiset.sum_map_mul_left]
lemma f39 {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 ≤ x) (k : ℕ) :
    0 ≤ s.esymm k := by
  unfold Multiset.esymm
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
  exact Multiset.prod_nonneg fun a ha => hs a (Multiset.mem_of_le (Multiset.mem_powersetCard.mp ht).1 ha)
lemma f21 (a b : ℝ) {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 ≤ x) (k : ℕ) :
    (a ::ₘ b ::ₘ s).esymm k ≤ (((a + b) / 2) ::ₘ ((a + b) / 2) ::ₘ s).esymm k := by
  rcases k with _ | _ | k
  · simp [Multiset.esymm]
  · have hzero (t : Multiset ℝ) : t.esymm 0 = 1 := by simp [Multiset.esymm]
    simp only [f79, hzero, mul_one]
    linarith
  · simp only [f79]
    have h := mul_nonneg (sq_nonneg (a - b)) (f39 hs k)
    nlinarith only [h]
noncomputable def f90 {ι : Type*} [Fintype ι] (k : ℕ) (v : ι → ℝ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset ι).powersetCard k, ∏ i ∈ s, v i
lemma b82 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (i j : ι) (hij : i ≠ j) (k : ℕ) :
    let u := (v i + v j) / 2
    let w := Function.update (Function.update v i u) j u
    (∀ a, 0 ≤ w a) ∧ (∑ a, w a) = (∑ a, v a) ∧
      f90 k v ≤ f90 k w ∧
      (v i ≠ v j → (∑ a, (w a)^2) < (∑ a, (v a)^2)) := by
  dsimp only
  let u := (v i + v j) / 2
  let w := Function.update (Function.update v i u) j u
  let s := (Finset.univ.erase j).erase i
  have his : i ∉ s := Finset.notMem_erase _ _
  have hjs : j ∉ s := fun h => Finset.notMem_erase _ _ (Finset.mem_erase.mp h).2
  have hji : j ∉ Finset.cons i s his := by simp [hij.symm, hjs]
  have hu : (Finset.univ : Finset ι) = Finset.cons j (Finset.cons i s his) hji := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_cons, true_iff]
    by_cases h₁ : a = j
    · exact Or.inl h₁
    by_cases h₂ : a = i
    · exact Or.inr (Or.inl h₂)
    exact Or.inr (Or.inr (by simp [s, h₁, h₂]))
  have hwi : w i = u := by simp [w, hij]
  have hwj : w j = u := by simp [w]
  have hwother (a : ι) (ha : a ∈ s) : w a = v a := by
    have h₁ := (Finset.mem_erase.mp ha).1
    have h₂ := (Finset.mem_erase.mp ((Finset.mem_erase.mp ha).2)).1
    simp [w, Function.update_of_ne h₁, Function.update_of_ne h₂]
  have hsum (g : ℝ → ℝ) :
      (∑ a, g (w a)) = g u + g u + ∑ a ∈ s, g (v a) := by
    conv_lhs => rw [show (Finset.univ : Finset ι) = _ from hu]
    simp only [Finset.sum_cons, hwi, hwj]
    rw [Finset.sum_congr rfl (fun a ha => congrArg g (hwother a ha))]
    ring
  have hsum' (g : ℝ → ℝ) :
      (∑ a, g (v a)) = g (v j) + g (v i) + ∑ a ∈ s, g (v a) := by
    conv_lhs => rw [show (Finset.univ : Finset ι) = _ from hu]
    simp only [Finset.sum_cons]
    ring
  have hval (f : ι → ℝ) : f90 k f =
      (f j ::ₘ f i ::ₘ s.val.map f).esymm k := by
    unfold f90
    rw [← Finset.esymm_map_val, hu]
    simp only [Finset.cons_val, Multiset.map_cons]
  have hmap : s.val.map w = s.val.map v :=
    Multiset.map_congr rfl fun a ha => hwother a (Finset.mem_def.mpr ha)
  change (∀ a, 0 ≤ w a) ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    by_cases h₁ : a = j
    · rw [h₁, hwj]; exact div_nonneg (add_nonneg (hv i) (hv j)) (by norm_num)
    by_cases h₂ : a = i
    · rw [h₂, hwi]; exact div_nonneg (add_nonneg (hv i) (hv j)) (by norm_num)
    rw [hwother a (by simp [s, h₁, h₂])]
    exact hv a
  · have h₁ := hsum id
    have h₂ := hsum' id
    dsimp [id] at h₁ h₂
    rw [h₁, h₂]
    dsimp [u]
    ring
  · rw [hval v, hval w, hmap, hwi, hwj]
    have h := f21 (v j) (v i) (s := s.val.map v)
      (fun a ha => by obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha; exact hv b) k
    simpa only [add_comm (v j) (v i)] using h
  · intro hne
    rw [hsum (fun x => x^2), hsum' (fun x => x^2)]
    have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    dsimp [u]
    nlinarith only [hp]
lemma g13 {m : ℕ} (hm : 0 < m) (k : ℕ) (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) :
    f90 k v ≤ (m.choose k : ℝ) * ((∑ i, v i) / m)^k := by
  classical
  let T := ∑ i, v i
  let S : Set (Fin m → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = T}
  have hSv : v ∈ S := ⟨hv, rfl⟩
  have hcSum : Continuous (fun w : Fin m → ℝ => ∑ i, w i) := by fun_prop
  have hcE : Continuous (f90 (ι := Fin m) k) := by
    unfold f90
    fun_prop
  have hScompact : IsCompact S := by
    have he : S = Set.univ.pi (fun _ => Set.Icc 0 T) ∩ {w | (∑ i, w i) = T} := by
      ext w
      constructor
      · rintro ⟨hw, ht⟩
        exact ⟨fun i _ => ⟨hw i, ht ▸ Finset.single_le_sum (f := w)
          (fun a _ => hw a) (Finset.mem_univ i)⟩, ht⟩
      · rintro ⟨hw, ht⟩
        exact ⟨fun i => (hw i (Set.mem_univ _)).1, ht⟩
    rw [he]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_eq hcSum continuous_const)
  obtain ⟨v₀, hv₀, hmax₀⟩ := hScompact.exists_isMaxOn ⟨v, hSv⟩ hcE.continuousOn
  let Smax := S ∩ {w | f90 k w = f90 k v₀}
  have hSc : IsCompact Smax := hScompact.inter_right (isClosed_eq hcE continuous_const)
  have hcont : Continuous (fun w : Fin m → ℝ => ∑ i, (w i)^2) := by fun_prop
  obtain ⟨z, hz, hzmin⟩ := hSc.exists_isMinOn ⟨v₀, hv₀, rfl⟩ hcont.continuousOn
  have hzS : z ∈ S := hz.1
  have hzmax : f90 k z = f90 k v₀ := hz.2
  have hzconst (i j : Fin m) : z i = z j := by
    by_contra hne
    have hij : i ≠ j := fun he => hne (congrArg z he)
    obtain ⟨hp, hsum, he, hsq⟩ := b82 z hzS.1 i j hij k
    let w := Function.update (Function.update z i ((z i + z j) / 2)) j ((z i + z j) / 2)
    have hwS : w ∈ S := ⟨hp, hsum.trans hzS.2⟩
    have hwMax : w ∈ Smax := ⟨hwS, le_antisymm (isMaxOn_iff.mp hmax₀ w hwS)
      (hzmax ▸ he)⟩
    exact (not_lt_of_ge (isMinOn_iff.mp hzmin w hwMax)) (hsq hne)
  have hzavg (j : Fin m) : z j = T / m := by
    have hs : (∑ i, z i) = (m : ℝ) * z j := by
      rw [Finset.sum_congr rfl (fun i _ => hzconst i j)]
      simp
    apply (eq_div_iff (by exact_mod_cast hm.ne')).2
    rw [mul_comm, ← hs]
    exact hzS.2
  calc
    _ ≤ f90 k v₀ := isMaxOn_iff.mp hmax₀ _ hSv
    _ = f90 k z := hzmax.symm
    _ = _ := by
      unfold f90
      have hprod (s : Finset (Fin m)) : (∏ i ∈ s, z i) = (T / m) ^ s.card := by
        simp_rw [hzavg, Finset.prod_const]
      rw [Finset.sum_congr rfl (fun s hs => by
        rw [hprod, (Finset.mem_powersetCard.mp hs).2])]
      simp [T]
def g8 (d : ℕ) (T : ℝ) : Set (Fin d → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ T}
lemma d39 (d : ℕ) (T : ℝ) : MeasurableSet (g8 d T) := by
  change MeasurableSet ({x : Fin d → ℝ | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i ≤ T})
  apply MeasurableSet.inter
  · rw [show {x : Fin d → ℝ | ∀ i, 0 ≤ x i} = ⋂ i, {x | 0 ≤ x i} by ext; simp]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  · apply measurableSet_le _ measurable_const
    fun_prop
lemma e85 (d : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    volume (g8 d T) = ENNReal.ofReal (T^d / d.factorial) := by
  classical
  induction d generalizing T with
  | zero =>
    have h : g8 0 T = Set.univ := by
      ext x
      simp [g8, hT]
    rw [h, Measure.volume_pi_eq_dirac]
    simp
  | succ d ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (0 : Fin (d + 1))
    have he : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
    let S : Set (ℝ × (Fin d → ℝ)) :=
      {y | 0 ≤ y.1 ∧ y.2 ∈ g8 d (T - y.1)}
    have hS : S = e.symm ⁻¹' g8 (d + 1) T := by
      ext ⟨t, x⟩
      simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, g8,
        MeasurableEquiv.piFinSuccAbove_symm_apply, e, Fin.insertNthEquiv, Equiv.coe_fn_mk]
      rw [Fin.forall_fin_succ, Fin.sum_univ_succ]
      simp only [Fin.insertNth_apply_same, ← Fin.succAbove_zero, Fin.insertNth_apply_succAbove]
      constructor
      · rintro ⟨ht, hx, hs⟩
        exact ⟨⟨ht, hx⟩, by linarith⟩
      · rintro ⟨⟨ht, hx⟩, hs⟩
        exact ⟨ht, hx, by linarith⟩
    have hSm : MeasurableSet S := hS ▸ (e.symm.measurable (d39 _ _))
    have hvol : volume (g8 (d + 1) T) =
        ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) S := by
      rw [hS]
      exact ((he.symm e).measure_preimage (d39 _ _).nullMeasurableSet).symm
    rw [hvol, Measure.prod_apply hSm]
    have hf (t : ℝ) : (volume : Measure (Fin d → ℝ)) (Prod.mk t ⁻¹' S) =
        (Set.Icc 0 T).indicator (fun y => ENNReal.ofReal ((T - y)^d / d.factorial)) t := by
      by_cases ht : t ∈ Set.Icc 0 T
      · rw [Set.indicator_of_mem ht, ← ih _ (sub_nonneg.mpr ht.2)]
        congr 1
        ext y
        simp [S, ht.1]
      · rw [Set.indicator_of_notMem ht]
        have hE : Prod.mk t ⁻¹' S = ∅ := by
          refine Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_
          obtain ⟨h₁, h₂⟩ := hy
          have h₃ : t ≤ T := by
            have hsum := h₂.2
            have hsum₀ : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => h₂.1 i
            linarith
          exact ht ⟨h₁, h₃⟩
        rw [hE, measure_empty]
    simp_rw [hf]
    rw [lintegral_indicator measurableSet_Icc]
    have hc : Continuous (fun y : ℝ => (T - y)^d / (d.factorial : ℝ)) := by fun_prop
    have hi : IntegrableOn (fun y : ℝ => (T - y)^d / (d.factorial : ℝ)) (Set.Icc 0 T) :=
      hc.continuousOn.integrableOn_compact isCompact_Icc
    have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Icc 0 T)]
        (fun y : ℝ => (T - y)^d / (d.factorial : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact div_nonneg (pow_nonneg (sub_nonneg.mpr hy.2) _) (by positivity)
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← restrict_Ioc_eq_restrict_Icc,
      ← intervalIntegral.integral_of_le hT, intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^d) T,
      sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    norm_cast
    rw [Nat.factorial_succ, Nat.cast_mul, ← div_div]
def g4 (d : ℕ) : Set (Fin d → ℝ) := Set.univ.pi fun _ => Set.Icc 0 1
def f35 (d : ℕ) (T : ℝ) : Set (Fin d → ℝ) :=
  g4 d ∩ {x | T - ∑ i, x i ∈ Set.Icc (0 : ℝ) 1}
lemma b31 (d : ℕ) (T : ℝ) : MeasurableSet (f35 d T) := by
  apply MeasurableSet.inter (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
  exact measurableSet_Icc.preimage (show Measurable (fun x : Fin d → ℝ => T - ∑ i, x i)
    by fun_prop)
lemma c74 (d : ℕ) (T : ℝ) :
    f35 d T ⊆ g8 d T := by
  rintro x ⟨hx, hT⟩
  refine ⟨fun i => (hx i (Set.mem_univ i)).1, ?_⟩
  exact sub_nonneg.mp hT.1
noncomputable def f65 (d : ℕ) (T : ℝ) : ENNReal :=
  if T = 0 then 1 else volume (f35 d T) / volume (g8 d T)
lemma c48 (d : ℕ) {T : ℝ} (hT : 0 < T) :
    volume (f35 d T) =
      ENNReal.ofReal (T^d / d.factorial) * f65 d T := by
  rw [f65, if_neg hT.ne', ← e85 d T hT.le, mul_comm,
    ENNReal.div_mul_cancel]
  · rw [e85 d T hT.le]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · rw [e85 d T hT.le]
    exact ENNReal.ofReal_ne_top
lemma c62 (d : ℕ) :
    MeasurePreserving (fun y : ℝ × (Fin d → ℝ) => (y.1 + ∑ i, y.2 i, y.2)) := by
  let f (x : Fin d → ℝ) := ∑ i, x i
  have hf : Measurable f := by unfold f; fun_prop
  let g := fun y : ℝ × (Fin d → ℝ) => (y.1 + f y.2, y.2)
  have hg : Measurable g := (measurable_fst.add (hf.comp measurable_snd)).prodMk measurable_snd
  refine ⟨hg, ?_⟩
  change (Measure.prod volume volume).map g = Measure.prod volume volume
  ext E hE
  rw [Measure.map_apply hg hE, Measure.prod_apply_symm (hg hE), Measure.prod_apply_symm hE]
  apply lintegral_congr
  intro x
  have he : (fun t : ℝ => (t, x)) ⁻¹' (g ⁻¹' E) =
      (fun t : ℝ => t + f x) ⁻¹' ((fun t : ℝ => (t, x)) ⁻¹' E) := rfl
  rw [he, measure_preimage_add_right]
lemma d41 (d : ℕ) (B : Set ℝ) (hB : MeasurableSet B) :
    ((volume : Measure (Fin (d + 1) → ℝ)).restrict (g4 (d + 1))).map
        (fun x => ∑ i, x i) B =
      ∫⁻ T in B, volume (f35 d T) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (0 : Fin (d + 1))
  let g := fun y : ℝ × (Fin d → ℝ) => (y.1 + ∑ i, y.2 i, y.2)
  let S : Set (ℝ × (Fin d → ℝ)) := {y | y.1 ∈ B ∧ y.2 ∈ f35 d y.1}
  have hS : MeasurableSet S := by
    have hsum : Measurable (fun y : ℝ × (Fin d → ℝ) => y.1 - ∑ i, y.2 i) := by fun_prop
    have hcube : MeasurableSet (g4 d) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    exact (measurable_fst hB).inter ((measurable_snd hcube).inter (hsum measurableSet_Icc))
  have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ _
  have hg : MeasurePreserving g volume volume := c62 d
  have hcomp := hg.comp he
  have hr : (fun x : Fin (d + 1) → ℝ => ∑ i, x i) ⁻¹' B ∩ g4 (d + 1) =
      (g ∘ e) ⁻¹' S := by
    ext x
    simp only [g, e, Function.comp_apply, Set.mem_preimage, Set.mem_inter_iff, S,
      Set.mem_ofPred_eq, f35, g4, Set.mem_pi, Set.mem_univ, true_implies,
      MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]
    rw [Fin.sum_univ_succ, Fin.forall_fin_succ]
    simp only [add_sub_cancel_right]
    tauto
  have hsum : Measurable (fun x : Fin (d + 1) → ℝ => ∑ i, x i) := by fun_prop
  rw [Measure.map_apply hsum hB, Measure.restrict_apply (hsum hB), hr,
    hcomp.measure_preimage hS.nullMeasurableSet]
  change ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) S = _
  rw [Measure.prod_apply hS, ← lintegral_indicator hB]
  apply lintegral_congr
  intro T
  by_cases h : T ∈ B <;> simp [S, h]
lemma c20 (d : ℕ) (T : ℝ)
    (h : ¬ T ∈ Set.Icc (0 : ℝ) (d + 1)) :
    f35 d T = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  have h₁ : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => (hx.1 i (Set.mem_univ i)).1
  have h₂ : (∑ i, x i) ≤ d := by
    calc
      _ ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hx.1 i (Set.mem_univ i)).2
      _ = _ := by simp
  have h₃ : T - ∑ i, x i ∈ Set.Icc (0 : ℝ) 1 := hx.2
  exact h ⟨by linarith [h₃.1], by linarith [h₃.2]⟩
lemma f20 (d : ℕ) (B : Set ℝ) (hB : MeasurableSet B) :
    ((volume : Measure (Fin (d + 1) → ℝ)).restrict (g4 (d + 1))).map
        (fun x => ∑ i, x i) B =
      ∫⁻ T in B ∩ Set.Ioc 0 ((d : ℝ) + 1),
        ENNReal.ofReal (T^d / d.factorial) * f65 d T := by
  rw [d41 d B hB, Set.inter_comm B, ← Measure.restrict_restrict measurableSet_Ioc,
    ← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr_ae
  have hz : ∀ᵐ T : ℝ ∂(volume : Measure ℝ).restrict B, T ≠ 0 := by
    apply ae_iff.mpr
    simpa using (measure_singleton (μ := (volume : Measure ℝ).restrict B) (0 : ℝ))
  filter_upwards [hz] with T hT
  by_cases h : T ∈ Set.Ioc (0 : ℝ) (d + 1)
  · rw [Set.indicator_of_mem h, c48 d h.1]
  · rw [Set.indicator_of_notMem h, c20 d T, measure_empty]
    intro h'
    exact h ⟨lt_of_le_of_ne h'.1 (Ne.symm hT), h'.2⟩
def f11 {ι α : Type*} (policy : List (ι × α) → Option ι)
    (history : List (ι × α)) : Set (ι → α) :=
  {x | (∀ k (hk : k < history.length), policy (history.take k) = some (history[k].1)) ∧
    ∀ e ∈ history, x e.1 = e.2}
lemma d83 {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (seen : ι → Prop) [DecidablePred seen] (H : Set ((i : {i // seen i}) → α))
    (hH : MeasurableSet H)
    (hpos : Measure.pi (fun i : {i // seen i} => μ i) H ≠ 0) :
    (ProbabilityTheory.cond (Measure.pi μ) ((fun x i => x i.1) ⁻¹' H)).map
      (fun x (i : {i // ¬ seen i}) => x i.1) = Measure.pi (fun i : {i // ¬ seen i} => μ i.1) := by
  let α₁ := (i : {i // seen i}) → α
  let α₂ := (i : {i // ¬ seen i}) → α
  let μ₁ : Measure α₁ := Measure.pi (fun i => μ i)
  let μ₂ : Measure α₂ := Measure.pi (fun i => μ i)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) seen
  have he : MeasurePreserving e (Measure.pi μ) (μ₁.prod μ₂) :=
    measurePreserving_piEquivPiSubtypeProd μ seen
  have hfinite : μ₁ H ≠ ⊤ := measure_ne_top _ _
  have hpre : (fun x : ι → α => fun i : {i // seen i} => x i.1) ⁻¹' H =
      e ⁻¹' (H ×ˢ (Set.univ : Set α₂)) := by ext x; simp [e]
  have hproj (E : Set α₂) : (fun x : ι → α => fun i : {i // ¬ seen i} => x i.1) ⁻¹' E =
      e ⁻¹' ((Set.univ : Set α₁) ×ˢ E) := by ext x; simp [e]
  have hm : Measurable (fun x : ι → α => fun i : {i // ¬ seen i} => x i.1) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
  ext E hE
  rw [Measure.map_apply hm hE, hpre, hproj,
    ProbabilityTheory.cond_apply (he.measurable (hH.prod MeasurableSet.univ)),
    ← Set.preimage_inter,
    show (H ×ˢ Set.univ) ∩ (Set.univ ×ˢ E) = H ×ˢ E by ext x; simp,
    he.measure_preimage (hH.prod MeasurableSet.univ).nullMeasurableSet,
    he.measure_preimage (hH.prod hE).nullMeasurableSet, Measure.prod_prod, Measure.prod_prod]
  change (μ₁ H * μ₂ Set.univ)⁻¹ * (μ₁ H * μ₂ E) = μ₂ E
  rw [measure_univ, mul_one, ← mul_assoc, ENNReal.inv_mul_cancel hpos hfinite, one_mul]
lemma e68 {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (policy : List (ι × α) → Option ι) (h : List (ι × α))
    (hpos : Measure.pi μ (f11 policy h) ≠ 0) :
    (ProbabilityTheory.cond (Measure.pi μ) (f11 policy h)).map
      (fun x (i : {i // i ∉ h.map Prod.fst}) => x i.1) =
      Measure.pi (fun i : {i // i ∉ h.map Prod.fst} => μ i.1) := by
  classical
  let seen (i : ι) : Prop := i ∈ h.map Prod.fst
  let idx (k : Fin h.length) : {i // seen i} :=
    ⟨h[k].1, List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩⟩
  let H : Set ({i // seen i} → α) :=
    {x | ∀ k : Fin h.length, x (idx k) = h[k].2}
  have hH : MeasurableSet H := by
    rw [show H = ⋂ k : Fin h.length, (fun x => x (idx k)) ⁻¹' {h[k].2} by
      ext x
      simp [H]]
    exact MeasurableSet.iInter fun k => (measurable_pi_apply _)
      (measurableSet_singleton _)
  have hlegal : ∀ k (hk : k < h.length), policy (h.take k) = some (h[k].1) := by
    have hne : f11 policy h ≠ ∅ := fun he => hpos (by rw [he, measure_empty])
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    exact hx.1
  have hsame : f11 policy h = (fun x i => x i.1) ⁻¹' H := by
    ext x
    constructor
    · intro hx k
      exact hx.2 _ (List.getElem_mem _)
    · intro hx
      refine ⟨hlegal, ?_⟩
      intro e he
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
      exact hx ⟨k, hk⟩
  rw [hsame]
  apply d83 μ seen H hH
  intro he
  apply hpos
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) seen
  have hp := measurePreserving_piEquivPiSubtypeProd μ seen
  rw [hsame]
  rw [show (fun x : ι → α => fun i : {i // seen i} => x i.1) ⁻¹' H =
      e ⁻¹' (H ×ˢ Set.univ) by ext x; simp [e]]
  rw [hp.measure_preimage (hH.prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod, he, zero_mul]
lemma d82 {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (E : ∀ i, Set (α i)) (hE : ∀ i, MeasurableSet (E i)) :
    ProbabilityTheory.cond (Measure.pi μ) (Set.univ.pi E) =
      Measure.pi (fun i => ProbabilityTheory.cond (μ i) (E i)) := by
  classical
  have (i : ι) : IsFiniteMeasure (ProbabilityTheory.cond (μ i) (E i)) := by
    refine ⟨?_⟩
    rw [ProbabilityTheory.cond_apply (hE i), Set.inter_univ]
    exact lt_of_le_of_lt (ENNReal.inv_mul_le_one _) ENNReal.one_lt_top
  symm
  apply Measure.pi_eq
  intro G hG
  rw [ProbabilityTheory.cond_apply (MeasurableSet.univ_pi hE), ← Set.pi_inter_distrib,
    Measure.pi_pi, Measure.pi_pi, ENNReal.prod_inv_distrib (fun i _ j _ _ => Or.inr (measure_ne_top _ _)),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (ProbabilityTheory.cond_apply (hE i) (μ i) (G i)).symm
lemma d42 (n u : ℕ) (hu : 0 < u) (hun : u ≤ n) :
    (n.choose u : ℝ) ≤ (Real.exp 1 * n / u)^u := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (hu.trans_le hun)
  have hu' : 0 < (u : ℝ) := by exact_mod_cast hu
  let x := (u : ℝ) / n
  have hx : 0 < x := div_pos hu' hn
  have hterm : (n.choose u : ℝ) * x^u ≤ (x + 1)^n := by
    rw [add_pow]
    have hs := Finset.single_le_sum (f := fun j : ℕ =>
      x ^ j * (1 : ℝ) ^ (n - j) * ↑(n.choose j))
      (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hun))
    simpa [mul_comm] using hs
  have hpow : (x + 1)^n ≤ Real.exp u := by
    calc
      (x + 1)^n ≤ (Real.exp x)^n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) _
      _ = Real.exp u := by
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp [x]
        field_simp
  have h := (le_div_iff₀ (pow_pos hx u)).mpr (hterm.trans hpow)
  rw [← Real.exp_one_pow, ← div_pow] at h
  rwa [show Real.exp 1 / x = Real.exp 1 * n / u by dsimp [x]; field_simp] at h
lemma e39 (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))] :
    Measurable (Tuple.sort : (Fin n → ℝ) → Equiv.Perm (Fin n)) := by
  apply measurable_to_countable'
  intro σ
  have hm : MeasurableSet {x : Fin n → ℝ | Monotone (x ∘ σ)} := by
    rw [show {x : Fin n → ℝ | Monotone (x ∘ σ)} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {x | x (σ i) ≤ x (σ j)} by
        ext x
        simp [Monotone]]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter
      fun _ => measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
  have ht : MeasurableSet {x : Fin n → ℝ |
      ∀ i j, i < j → x (σ i) = x (σ j) → σ i < σ j} := by
    rw [show {x : Fin n → ℝ | ∀ i j, i < j → x (σ i) = x (σ j) → σ i < σ j} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), ⋂ (_ : ¬ σ i < σ j),
        {x | x (σ i) ≠ x (σ j)} by
          ext x
          simp only [Set.mem_iInter, Set.mem_ofPred_eq]
          exact ⟨fun h i j hij hn he => hn (h i j hij he),
            fun h i j hij he => by by_contra hn; exact h i j hij hn he⟩]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter
      fun _ => MeasurableSet.iInter fun _ =>
        (measurableSet_eq_fun (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).compl
  convert hm.inter ht using 1
  ext x
  exact eq_comm.trans Tuple.eq_sort_iff
lemma e64 {ι : Type*} [Fintype ι] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    ∀ᵐ x : ι → ℝ ∂Measure.pi (fun _ : ι => ν), Function.Injective x := by
  let μ : Measure (ι → ℝ) := Measure.pi (fun _ : ι => ν)
  have hpair (i j : ι) (hij : i ≠ j) : ∀ᵐ x ∂μ, x i ≠ x j := by
    have hi := measurable_pi_apply (X := fun _ : ι => ℝ) i
    have hj := measurable_pi_apply (X := fun _ : ι => ℝ) j
    have hind : ProbabilityTheory.iIndepFun (fun i (x : ι → ℝ) => x i) μ :=
      ProbabilityTheory.iIndepFun_pi (fun _ => aemeasurable_id)
    have hmap := (hind.indepFun hij).map_prod_eq_prod_map_map hi.aemeasurable hj.aemeasurable
    have heval (i : ι) : μ.map (fun x => x i) = ν := (measurePreserving_eval _ i).map_eq
    rw [heval i, heval j] at hmap
    let D := {xy : ℝ × ℝ | xy.1 = xy.2}
    have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
    have hzero : (ν.prod ν) D = 0 := by
      rw [Measure.prod_apply hD]
      have hf (x : ℝ) : ν (Prod.mk x ⁻¹' D) = 0 := by
        rw [show Prod.mk x ⁻¹' D = {x} by ext y; exact eq_comm, measure_singleton]
      simp_rw [hf, lintegral_zero]
    apply ae_iff.mpr
    rw [show {x : ι → ℝ | ¬ x i ≠ x j} = (fun x => (x i, x j)) ⁻¹' D by ext x; simp [D]]
    rw [← Measure.map_apply (hi.prodMk hj) hD, hmap, hzero]
  refine (ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_)
  by_cases hij : i = j
  · exact .of_forall fun x _ => hij
  · exact (hpair i j hij).mono fun x hx he => (hx he).elim
lemma f56 (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (ν : Measure ℝ)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    (Measure.pi (fun _ : Fin n => ν)).map (Tuple.sort : (Fin n → ℝ) → Equiv.Perm (Fin n)) =
      (f80 (Equiv.Perm (Fin n))).toMeasure := by
  classical
  let μ : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ν)
  let Q : Measure (Equiv.Perm (Fin n)) := μ.map (Tuple.sort : (Fin n → ℝ) → _)
  have hsort := e39 n
  have : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hsort.aemeasurable
  have hsame (σ : Equiv.Perm (Fin n)) : Q {σ} = Q {Equiv.refl _} := by
    have hpres : MeasurePreserving (fun x : Fin n → ℝ => x ∘ σ) μ μ := by
      convert measurePreserving_piCongrLeft (α := fun _ : Fin n => ℝ) (fun _ => ν) σ.symm using 1
      funext x i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    have hE : μ (Tuple.sort ⁻¹' {Equiv.refl (Fin n)}) =
        μ ((fun x : Fin n → ℝ => x ∘ σ) ⁻¹' (Tuple.sort ⁻¹' {Equiv.refl (Fin n)})) :=
      (hpres.measure_preimage (hsort (measurableSet_singleton _)).nullMeasurableSet).symm
    change μ.map Tuple.sort {σ} = μ.map Tuple.sort {Equiv.refl _}
    rw [Measure.map_apply hsort (measurableSet_singleton _),
      Measure.map_apply hsort (measurableSet_singleton _), hE]
    apply measure_congr
    filter_upwards [e64 (ι := Fin n) ν] with x hx
    apply propext
    change Tuple.sort x = σ ↔ Tuple.sort (x ∘ σ) = Equiv.refl _
    rw [Tuple.sort_eq_refl_iff_monotone, eq_comm, Tuple.eq_sort_iff]
    refine ⟨And.left, fun hm => ⟨hm, ?_⟩⟩
    intro i j hij he
    exact (hij.ne (σ.injective (hx he))).elim
  apply Measure.ext_of_singleton
  intro σ
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), e3]
  change Q {σ} = _
  have hsum : (Fintype.card (Equiv.Perm (Fin n)) : ENNReal) * Q {Equiv.refl _} = 1 := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin n), Q {Equiv.refl _} := by simp
      _ = ∑ σ : Equiv.Perm (Fin n), Q {σ} := Finset.sum_congr rfl fun τ _ => (hsame τ).symm
      _ = 1 := by simp
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ENNReal) ≠ 0 := by positivity
  rw [hsame σ, ← one_mul (Q {Equiv.refl _}), ← ENNReal.inv_mul_cancel hcard (ENNReal.natCast_ne_top _),
    mul_assoc, hsum, mul_one]
noncomputable def f89 : Measure ℝ := volume.restrict (Set.Icc 0 1)
lemma c33 : IsProbabilityMeasure f89 := by
  constructor
  simp [f89, Real.volume_Icc]
noncomputable def f93 (n : ℕ) : Measure (Fin n → Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => f89))
noncomputable def f47 {n : ℕ} (xy : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) :
    Profile n :=
  ⟨fun m => (Tuple.sort (xy.1 m)).symm, fun w => (Tuple.sort (xy.2 w)).symm⟩
lemma b47 (n : ℕ) : Measurable (@f47 n) := by
  let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  apply measurable_to_countable'
  intro v
  have hm (m : Fin n) : Measurable (fun xy : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) =>
      Tuple.sort (xy.1 m)) := (e39 n).comp ((measurable_pi_apply m).comp measurable_fst)
  have hw (w : Fin n) : Measurable (fun xy : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) =>
      Tuple.sort (xy.2 w)) := (e39 n).comp ((measurable_pi_apply w).comp measurable_snd)
  have hs (σ : Equiv.Perm (Fin n)) : MeasurableSet ({σ} : Set (Equiv.Perm (Fin n))) := trivial
  change MeasurableSet (f47 ⁻¹' {v})
  have h : f47 ⁻¹' {v} =
      (⋂ i : Fin n, {xy | Tuple.sort (xy.1 i) = (v.manRank i).symm}) ∩
        ⋂ i : Fin n, {xy | Tuple.sort (xy.2 i) = (v.womanRank i).symm} := by
    ext xy
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    rcases xy with ⟨x, y⟩
    rcases v with ⟨a, b⟩
    simp only [f47, Profile.mk.injEq, funext_iff]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨fun i => by rw [← h i]; simp, fun i => by rw [← h' i]; simp⟩
    · rintro ⟨h, h'⟩
      exact ⟨fun i => by rw [h i]; simp, fun i => by rw [h' i]; simp⟩
  rw [h]
  exact (MeasurableSet.iInter fun i => hm i (hs _)).inter
    (MeasurableSet.iInter fun i => hw i (hs _))
lemma d78 (n : ℕ) :
    ((f93 n).prod (f93 n)).map f47 = (uniformProfile n).toMeasure := by
  classical
  let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩
  have := c33
  have : NullSingletonClass f89 := by unfold f89; infer_instance
  have : IsProbabilityMeasure (f93 n) := by unfold f93; infer_instance
  let P := Equiv.Perm (Fin n)
  have hsort (σ : P) : (Measure.pi (fun _ : Fin n => f89))
      (Tuple.sort ⁻¹' {σ}) = (Fintype.card P : ENNReal)⁻¹ := by
    rw [← Measure.map_apply (e39 n) (measurableSet_singleton _),
      f56, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      e3]
  have hrow (r : Fin n → P) : f93 n (Set.univ.pi fun i => Tuple.sort ⁻¹' {(r i).symm}) =
      ((Fintype.card P : ENNReal)⁻¹)^n := by
    rw [f93, Measure.pi_pi]
    simp only [hsort, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have e : Profile n ≃ (Fin n → P) × (Fin n → P) :=
    ⟨fun v => (v.manRank, v.womanRank), fun v => ⟨v.1, v.2⟩, by intro v; cases v; rfl,
      by intro v; cases v; rfl⟩
  have hcard : Fintype.card (Profile n) = (Fintype.card P)^n * (Fintype.card P)^n := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  apply Measure.ext_of_singleton
  intro v
  rw [Measure.map_apply (b47 n) (measurableSet_singleton _),
    uniformProfile, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, hcard]
  have h : f47 ⁻¹' {v} =
      (Set.univ.pi fun i => Tuple.sort ⁻¹' {(v.manRank i).symm}) ×ˢ
        (Set.univ.pi fun i => Tuple.sort ⁻¹' {(v.womanRank i).symm}) := by
    ext ⟨x, y⟩
    rcases v with ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_univ_pi,
      f47, Profile.mk.injEq, funext_iff]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨fun i => by rw [← h i]; simp, fun i => by rw [← h' i]; simp⟩
    · rintro ⟨h, h'⟩
      exact ⟨fun i => by rw [h i]; simp, fun i => by rw [h' i]; simp⟩
  rw [h, Measure.prod_prod, hrow, hrow, Nat.cast_mul, Nat.cast_pow]
  have hp : (Fintype.card P : ENNReal) ≠ 0 := by positivity
  have hp' : (Fintype.card P : ENNReal)^n ≠ 0 := pow_ne_zero _ hp
  rw [ENNReal.mul_inv (Or.inl hp') (Or.inr hp'), ENNReal.inv_pow]
lemma f42 (n : ℕ) (p : unitInterval) :
    (((f93 n).prod (f93 n)).prod (Admissibility.law n p)).map
      (fun z => (f47 z.1, z.2)) = marketLaw n p := by
  have := c33
  have hprob : IsProbabilityMeasure (f93 n) := by unfold f93; infer_instance
  change Measure.map (Prod.map f47 id)
    (((f93 n).prod (f93 n)).prod (Admissibility.law n p)) = _
  unfold marketLaw
  rw [← Measure.map_prod_map _ _ (b47 n) measurable_id,
    d78, Measure.map_id]
lemma d47 {p n m X Y W H h : ℝ}
    (hp : 0 < p) (hn : 0 < n) (_hm : 0 ≤ m) (hmn : m ≤ n)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hW : |W - p * m * X| ≤ h / 2 * (n * Real.sqrt (p * n)))
    (hH : |H - p * m * Y| ≤ h / 2 * (n * Real.sqrt (p * n)))
    (hend : max |W / (n * Real.sqrt (p * n)) - 3 / 2|
      |H / (n * Real.sqrt (p * n)) - (3 / 2 : ℝ)⁻¹| ≤ h / 2) :
    (3 / 2 - h) * n / Real.sqrt (p * n) ≤ X ∧
      ((3 / 2 : ℝ)⁻¹ - h) * n / Real.sqrt (p * n) ≤ Y := by
  have hs : 0 < Real.sqrt (p * n) := Real.sqrt_pos.mpr (mul_pos hp hn)
  have hs' := Real.sq_sqrt (mul_nonneg hp.le hn.le)
  have hscale : 0 < n * Real.sqrt (p * n) := mul_pos hn hs
  have lower (V Z t : ℝ) (hZ : 0 ≤ Z)
      (hV : |V - p * m * Z| ≤ h / 2 * (n * Real.sqrt (p * n)))
      (ht : |V / (n * Real.sqrt (p * n)) - t| ≤ h / 2) :
      (t - h) * n / Real.sqrt (p * n) ≤ Z := by
    have h₁ := (abs_le.mp ht).1
    have h₂ := (le_div_iff₀ hscale).mp (show t - h / 2 ≤ V / (n * Real.sqrt (p * n)) by linarith)
    have h₃ := (abs_le.mp hV).2
    have h₄ : p * m * Z ≤ p * n * Z := by gcongr
    have h₅ : (t - h) * (n * Real.sqrt (p * n)) ≤ p * n * Z := by linarith
    have h₆ : ((t - h) * n) * Real.sqrt (p * n) ≤
        (Z * Real.sqrt (p * n)) * Real.sqrt (p * n) := by
      rw [show (Z * Real.sqrt (p * n)) * Real.sqrt (p * n) = p * n * Z by
        rw [mul_assoc, ← pow_two, hs']; ring]
      simpa only [mul_assoc] using h₅
    exact (div_le_iff₀ hs).mpr (le_of_mul_le_mul_right h₆ hs)
  exact ⟨lower W X (3 / 2) hX hW ((le_max_left _ _).trans hend),
    lower H Y ((3 / 2 : ℝ)⁻¹) hY hH ((le_max_right _ _).trans hend)⟩
noncomputable def e37 (c b : ℝ) : ℝ :=
  ∫ x : ℝ in Set.Icc 0 1, Real.exp (-c * x * b)
lemma a67 (c : ℝ) : Continuous (e37 c) := by
  unfold e37
  refine continuous_parametric_integral_of_continuous ?_ isCompact_Icc
  fun_prop
lemma c82 (c b : ℝ) : 0 < e37 c b := by
  have hcont : Continuous (fun x : ℝ => Real.exp (-c*x*b)) := by fun_prop
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-c*x*b)) (Set.Icc 0 1) :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  apply lt_of_le_of_ne (integral_nonneg_of_ae (ae_of_all _ fun x => (Real.exp_pos _).le))
  intro hz
  have he := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos (-c*x*b)).le) hi).mp hz.symm
  have hall : ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1), False :=
    he.mono (fun x hx => (Real.exp_ne_zero _) hx)
  have hz' : (volume.restrict (Set.Icc (0 : ℝ) 1) : Measure ℝ) Set.univ = 0 := by
    exact (show {x : ℝ | ¬False} = Set.univ by simp) ▸ ae_iff.mp hall
  simp [Real.volume_Icc] at hz'
lemma c7 {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    e37 c b = (1 - Real.exp (-(c*b))) / (c*b) := by
  have hmul : -c*b ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc.ne') hb.ne'
  unfold e37
  rw [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simp_rw [show ∀ x : ℝ, -c*x*b = (-c*b)*x by intro x; ring]
  rw [intervalIntegral.integral_comp_mul_left Real.exp hmul, integral_exp]
  simp only [mul_one, mul_zero, Real.exp_zero, smul_eq_mul, neg_mul, inv_neg]
  ring
lemma b36 {c : ℝ} (hc : 0 < c) (L B : ℕ → ℝ)
    (hL : Monotone L) (hB : Antitone B)
    (hunit : ∀ k, 0 ≤ L k ∧ L k ≤ B k ∧ B k ≤ 1)
    (hstep : ∀ k, L (k+1) = e37 c (B k) ∧ B (k+1) = e37 c (L k)) :
    Tendsto (fun k => B k - L k) atTop (𝓝 0) := by
  have hbdL : BddAbove (Set.range L) := ⟨1, fun x ⟨k, hk⟩ => hk ▸ (hunit k).2.1.trans (hunit k).2.2⟩
  have hbdB : BddBelow (Set.range B) := ⟨0, fun x ⟨k, hk⟩ => hk ▸ (hunit k).1.trans (hunit k).2.1⟩
  let l := ⨆ k, L k
  let b := ⨅ k, B k
  have hl : Tendsto L atTop (𝓝 l) := tendsto_atTop_ciSup hL hbdL
  have hb : Tendsto B atTop (𝓝 b) := tendsto_atTop_ciInf hB hbdB
  have hcont := a67 c
  have hlimL : l = e37 c b := by
    apply tendsto_nhds_unique (hl.comp (tendsto_add_atTop_nat 1))
    exact (hcont.continuousAt.tendsto.comp hb).congr fun k => (hstep k).1.symm
  have hlimB : b = e37 c l := by
    apply tendsto_nhds_unique (hb.comp (tendsto_add_atTop_nat 1))
    exact (hcont.continuousAt.tendsto.comp hl).congr fun k => (hstep k).2.symm
  have hlpos : 0 < l := hlimL ▸ c82 _ _
  have hbpos : 0 < b := hlimB ▸ c82 _ _
  rw [c7 hc hbpos] at hlimL
  rw [c7 hc hlpos] at hlimB
  have he := (eq_div_iff (mul_ne_zero hc.ne' hbpos.ne')).mp hlimL
  have he' := (eq_div_iff (mul_ne_zero hc.ne' hlpos.ne')).mp hlimB
  have hEq : Real.exp (-(c*b)) = Real.exp (-(c*l)) := by linarith [he, he']
  have hEq' : b = l := by
    have h := Real.exp_injective hEq
    exact mul_left_cancel₀ hc.ne' (neg_injective h)
  simpa only [hEq', sub_self] using hb.sub hl
abbrev e95 (n m : ℕ) := {s : Finset (Fin n) // s.card = m}
lemma c89 (n m : ℕ) :
    Fintype.card (e95 n m) = n.choose m := by
  classical
  rw [Fintype.card_of_subtype ((Finset.univ : Finset (Fin n)).powersetCard m)]
  · simp [Finset.card_powersetCard]
  · simp
noncomputable def f12 {n : ℕ} (s t : Finset (Fin n)) (e : s ≃ t) :
    PartialMatching n := by
  classical
  let f : s ↪ Fin n × Fin n := ⟨fun i => (i.val, (e i).val),
    fun _ _ h => Subtype.ext (congrArg Prod.fst h)⟩
  refine ⟨Finset.univ.map f, ?_, ?_⟩
  · intro a ha b hb h
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hb
    exact congrArg f (Subtype.ext h)
  · intro a ha b hb h
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hb
    exact congrArg f (e.injective (Subtype.ext h))
lemma d81 {n : ℕ} {s t : Finset (Fin n)} (e : s ≃ t) (a b : Fin n) :
    (a, b) ∈ (f12 s t e).pairs ↔ ∃ i : s, i.val = a ∧ (e i).val = b := by
  classical
  unfold f12
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨i, congrArg Prod.fst hi, congrArg Prod.snd hi⟩
  · rintro ⟨i, ha, hb⟩
    exact ⟨i, Finset.mem_univ _, Prod.ext ha hb⟩
lemma d45 {n : ℕ} {s t : Finset (Fin n)} (e : s ≃ t) :
    (f12 s t e).pairs.card = s.card := by
  classical
  simp [f12]
lemma c57 {n : ℕ} {s t : Finset (Fin n)} (e : s ≃ t) :
    (f12 s t e).pairs.image Prod.fst = s ∧
      (f12 s t e).pairs.image Prod.snd = t := by
  classical
  constructor
  · ext a
    constructor
    · intro ha
      obtain ⟨⟨m, w⟩, he, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨i, rfl, _⟩ := (d81 e m w).mp he
      exact i.2
    · intro ha
      let i : s := ⟨a, ha⟩
      exact Finset.mem_image.mpr ⟨(a, (e i).val), (d81 e _ _).mpr ⟨i, rfl, rfl⟩, rfl⟩
  · ext b
    constructor
    · intro hb
      obtain ⟨⟨m, w⟩, he, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨i, _, rfl⟩ := (d81 e m w).mp he
      exact (e i).2
    · intro hb
      let i := e.symm ⟨b, hb⟩
      have hi : (e i).val = b := by simp [i]
      exact Finset.mem_image.mpr ⟨(i.val, b), (d81 e _ _).mpr ⟨i, rfl, hi⟩, rfl⟩
noncomputable def d40 {n : ℕ} (M : PartialMatching n)
    (f : Fin n × Fin n → Fin n) (hf : Set.InjOn f (M.pairs : Set (Fin n × Fin n))) :
    (M.pairs : Type) ≃ (M.pairs.image f : Finset (Fin n)) := by
  classical
  let g (i : M.pairs) : M.pairs.image f := ⟨f i.val, Finset.mem_image_of_mem _ i.2⟩
  apply Equiv.ofBijective g
  refine ⟨fun a b h => Subtype.ext (hf a.2 b.2 (congrArg Subtype.val h)), ?_⟩
  intro v
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp v.2
  exact ⟨⟨i, hi⟩, Subtype.ext he⟩
lemma e71 (n m : ℕ) [Fintype (PartialMatching n)]
    [DecidablePred (fun M : PartialMatching n => M.pairs.card = m)] :
    Fintype.card {M : PartialMatching n // M.pairs.card = m} =
      n.choose m * n.choose m * m.factorial := by
  classical
  let D := e95 n m
  let G := Σ st : D × D, (st.1.1 : Type) ≃ (st.2.1 : Type)
  let encode (g : G) : {M : PartialMatching n // M.pairs.card = m} :=
    ⟨f12 g.1.1.1 g.1.2.1 g.2, (d45 g.2).trans g.1.1.2⟩
  have hInj : Function.Injective encode := by
    rintro ⟨⟨⟨s, hs⟩, ⟨t, ht⟩⟩, e⟩ ⟨⟨⟨s', hs'⟩, ⟨t', ht'⟩⟩, e'⟩ he
    have heq : f12 s t e = f12 s' t' e' := congrArg Subtype.val he
    have hi := c57 e
    have hi' := c57 e'
    rw [heq] at hi
    have heS := hi.1.symm.trans hi'.1
    have heT := hi.2.symm.trans hi'.2
    change s = s' at heS
    change t = t' at heT
    subst s'
    subst t'
    have hE : e = e' := by
      apply Equiv.ext
      intro i
      apply Subtype.ext
      have h : (i.val, (e i).val) ∈ (f12 s t e).pairs :=
        (d81 e _ _).mpr ⟨i, rfl, rfl⟩
      rw [heq] at h
      obtain ⟨j, hij, hj⟩ := (d81 e' _ _).mp h
      have hji : j = i := Subtype.ext hij
      simpa only [hji] using hj.symm
    subst e'
    rfl
  have hSurj : Function.Surjective encode := by
    rintro ⟨M, hM⟩
    let left := d40 M Prod.fst M.left_inj
    let right := d40 M Prod.snd M.right_inj
    let e := left.symm.trans right
    let s : D := ⟨M.pairs.image Prod.fst, (Finset.card_image_of_injOn M.left_inj).trans hM⟩
    let t : D := ⟨M.pairs.image Prod.snd, (Finset.card_image_of_injOn M.right_inj).trans hM⟩
    refine ⟨⟨⟨s, t⟩, e⟩, Subtype.ext (PartialMatching.ext ?_)⟩
    ext ⟨a, b⟩
    rw [d81 e]
    constructor
    · rintro ⟨i, rfl, hb⟩
      have h₁ : (left.symm i).val.1 = i.val := congrArg Subtype.val (left.apply_symm_apply i)
      have h₂ : (left.symm i).val.2 = b := hb
      have hpair := (left.symm i).2
      rwa [show (left.symm i).val = (i.val, b) from Prod.ext h₁ h₂] at hpair
    · intro h
      let x : M.pairs := ⟨(a, b), h⟩
      refine ⟨left x, rfl, ?_⟩
      change (right (left.symm (left x))).val = b
      rw [left.symm_apply_apply]
      rfl
  have hc (st : D × D) : Fintype.card ((st.1.1 : Type) ≃ (st.2.1 : Type)) = m.factorial := by
    have h₁ : Fintype.card (st.1.1 : Type) = m := (Fintype.card_coe _).trans st.1.2
    have h₂ : Fintype.card (st.2.1 : Type) = m := (Fintype.card_coe _).trans st.2.2
    obtain ⟨e⟩ := Fintype.card_eq.mp (h₁.trans h₂.symm)
    rw [Fintype.card_equiv e, h₁]
  rw [← Fintype.card_congr (Equiv.ofBijective encode ⟨hInj, hSurj⟩), Fintype.card_sigma]
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
  change Fintype.card (e95 n m) * Fintype.card (e95 n m) * _ = _
  rw [c89]
lemma e4 {n : ℕ} (M : PartialMatching n) :
    ∃ (f g : Equiv.Perm (Fin n)) (i : Fin M.pairs.card ↪ Fin n),
      ∀ a b, (a, b) ∈ M.pairs ↔ ∃ j, f a = i j ∧ g b = i j := by
  classical
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe M.pairs)
  have hcard : M.pairs.card ≤ n := by
    have h := Finset.card_le_univ (M.pairs.image Prod.fst)
    simpa [Finset.card_image_of_injOn M.left_inj] using h
  let i : Fin M.pairs.card ↪ Fin n := Fin.castLEEmb hcard
  have hleft : Function.Injective (fun j : M.pairs => j.val.1) :=
    fun a b h => Subtype.ext (M.left_inj a.2 b.2 h)
  have hright : Function.Injective (fun j : M.pairs => j.val.2) :=
    fun a b h => Subtype.ext (M.right_inj a.2 b.2 h)
  obtain ⟨f, hf⟩ := Equiv.Perm.exists_extending_pair _ _ hleft (i.injective.comp e.injective)
  obtain ⟨g, hg⟩ := Equiv.Perm.exists_extending_pair _ _ hright (i.injective.comp e.injective)
  refine ⟨f, g, i, fun a b => ?_⟩
  constructor
  · intro h
    exact ⟨e ⟨(a, b), h⟩, hf ⟨(a, b), h⟩, hg ⟨(a, b), h⟩⟩
  · rintro ⟨j, ha, hb⟩
    have hf' := hf (e.symm j)
    have hg' := hg (e.symm j)
    change f _ = i (e (e.symm j)) at hf'
    change g _ = i (e (e.symm j)) at hg'
    rw [e.apply_symm_apply] at hf' hg'
    have hp : (e.symm j).val = (a, b) :=
      Prod.ext (f.injective (hf'.trans ha.symm)) (g.injective (hg'.trans hb.symm))
    exact hp ▸ (e.symm j).2
def e0 {n : ℕ} (A : Admissibility n) (m : Fin n) : ℕ :=
  (Finset.univ.filter fun w => A (m, w)).card
def f97 {n : ℕ} (A : Admissibility n) : ℕ :=
  ∑ m, e0 A m
lemma d21 {n : ℕ} (P : Profile n) (A : Admissibility n) {m w : Fin n}
    (h : A (m, w)) : wifeRank P A m w ≤ e0 A m := by
  classical
  unfold wifeRank e0
  have hs : (Finset.univ.filter fun v => A (m, v) ∧ P.manRank m v < P.manRank m w) ⊂
      (Finset.univ.filter fun v => A (m, v)) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩, ?_⟩
    intro he
    have hw : w ∈ Finset.univ.filter (fun z => A (m, z)) := Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩
    have hh := (Finset.mem_filter.mp (he.symm ▸ hw)).2.2
    exact (lt_irrefl _) hh
  have hh := Finset.card_lt_card hs
  omega
lemma c29 {n : ℕ} {P : Profile n} {A : Admissibility n} {M : PartialMatching n}
    (hM : IsPartialStable P A M) : totalWifeRank P A M ≤ f97 A := by
  classical
  unfold totalWifeRank f97
  calc
    _ ≤ ∑ e ∈ M.pairs, e0 A e.1 :=
      Finset.sum_le_sum fun e he => d21 P A (hM.1 e he)
    _ = ∑ m ∈ M.pairs.image Prod.fst, e0 A m := by
      rw [Finset.sum_image M.left_inj]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
lemma c84 (n : ℕ) (p : unitInterval) (m w : Fin n) :
    marketLaw n p {ω | ω.2 (m, w)} = ENNReal.ofReal (p : ℝ) := by
  have hE : {ω : Profile n × Admissibility n | ω.2 (m, w)} =
      Set.univ ×ˢ ((fun A : Admissibility n => A (m, w)) ⁻¹' {true}) := by ext ω; simp
  rw [hE, marketLaw, Measure.prod_prod, measure_univ, one_mul]
  have h₁ : (Admissibility.law n p).map (fun A : Admissibility n => A (m, w)) =
     ProbabilityTheory.bernoulliMeasure true false p :=
    (measurePreserving_eval (fun _ : Fin n × Fin n => ProbabilityTheory.bernoulliMeasure true false p)
      (m, w)).map_eq
  rw [← Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _), h₁]
  simp [unitInterval.toNNReal, ENNReal.ofReal, Real.toNNReal_of_nonneg p.2.1]; rfl
lemma d67 (n : ℕ) (p : unitInterval) :
    (∫⁻ ω : Profile n × Admissibility n, (f97 ω.2 : ENNReal) ∂marketLaw n p) =
      ENNReal.ofReal ((n : ℝ)^2 * (p : ℝ)) := by
  classical
  have hd (A : Admissibility n) (m : Fin n) : (e0 A m : ENNReal) =
      ∑ w : Fin n, if A (m, w) then 1 else 0 := by
    simp [e0]
  let E (e : Fin n × Fin n) := {ω : Profile n × Admissibility n | ω.2 e}
  have hm (ω : Profile n × Admissibility n) : (f97 ω.2 : ENNReal) =
      ∑ e : Fin n × Fin n, (E e).indicator (1 : (Profile n × Admissibility n) → ENNReal) ω := by
    simp only [f97, Nat.cast_sum, hd, Fintype.sum_prod_type, E, Set.indicator_apply,
      Set.mem_ofPred_eq, Pi.one_apply]
  simp_rw [hm]
  rw [(d37 (marketLaw n p) Finset.univ E (fun i _ => MeasurableSet.of_discrete)).1]
  simp only [E, c84, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  norm_cast
  ring
lemma e57 (n : ℕ) (p : unitInterval) (h : (p : ℝ) = 0) (a : ℝ) :
    hyperbolaEvent n p a = ∅ := by
  ext ω
  simp [hyperbolaEvent, h]
lemma d62 (n : ℕ) (p : unitInterval) {a : ℝ} (ha : a < 3 / 2) :
    marketLaw n p (hyperbolaEvent n p a) ≤
      ENNReal.ofReal (Real.sqrt ((p : ℝ) * n) / (3 / 2 - a)) := by
  by_cases hn : n = 0
  · subst n
    simp [hyperbolaEvent]
  by_cases hp : (p : ℝ) = 0
  · rw [e57 n p hp a, measure_empty]
    exact bot_le
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hp' : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (Ne.symm hp)
  have hs := Real.sqrt_pos.mpr (mul_pos hp' hn')
  have hnorm : Real.sqrt ((p : ℝ) * (n : ℝ)^3) = n * Real.sqrt ((p : ℝ) * n) := by
    rw [show (p : ℝ) * (n : ℝ)^3 = (n : ℝ)^2 * ((p : ℝ)*n) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn'.le]
  let v := (3 / 2 - a) * ((n : ℝ) * Real.sqrt ((p : ℝ)*n))
  have hv : 0 < v := mul_pos (sub_pos.mpr ha) (mul_pos hn' hs)
  have hin : hyperbolaEvent n p a ⊆ {ω | ENNReal.ofReal v ≤ (f97 ω.2 : ENNReal)} := by
    intro ω h
    obtain ⟨_, _, _, hx⟩ := h
    obtain ⟨M, hM, hm⟩ := hx (3 / 2) ⟨by norm_num, le_rfl⟩
    have hq := (abs_le.mp ((le_max_left _ _).trans hm)).1
    rw [hnorm] at hq
    have hw : v ≤ (totalWifeRank ω.1 ω.2 M : ℝ) := (le_div_iff₀ (mul_pos hn' hs)).mp (by
      change (3 / 2 - a : ℝ) ≤ _
      linarith)
    have he : (totalWifeRank ω.1 ω.2 M : ℝ) ≤ f97 ω.2 := by
      exact_mod_cast c29 hM
    change ENNReal.ofReal v ≤ _
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hw.trans he)
  refine (measure_mono hin).trans ((meas_ge_le_lintegral_div
    ((show Measurable (fun ω : Profile n × Admissibility n => (f97 ω.2 : ENNReal))
      from Measurable.of_discrete).aemeasurable)
      (ENNReal.ofReal_pos.mpr hv).ne' ENNReal.ofReal_ne_top).trans ?_)
  rw [d67, ← ENNReal.ofReal_div_of_pos hv]
  apply ENNReal.ofReal_le_ofReal
  have hs₂ := Real.sq_sqrt (mul_nonneg hp'.le hn'.le)
  dsimp [v]
  apply (div_le_iff₀ (mul_pos (sub_pos.mpr ha) (mul_pos hn' hs))).mpr
  have h : Real.sqrt ((p : ℝ) * n) / (3 / 2 - a) *
      ((3 / 2 - a) * ((n : ℝ) * Real.sqrt ((p : ℝ)*n))) =
      (n : ℝ) * Real.sqrt ((p : ℝ) * n)^2 := by
    rw [← mul_assoc, div_mul_cancel₀ _ (sub_pos.mpr ha).ne']
    ring
  rw [h, hs₂]
  exact le_of_eq (by ring)
noncomputable def g10 (p : unitInterval) : Measure (Bool × ℝ × ℝ) :=
  (ProbabilityTheory.bernoulliMeasure true false p).prod (f89.prod f89)
def e34 (x : Option unitInterval) : Set ℝ :=
  match x with
  | none => Set.univ
  | some a => Set.Iio (a : ℝ)
def e55 (x : Option unitInterval) : ℝ :=
  match x with
  | none => 1
  | some a => a
lemma c42 (x : ℝ) : f89 {x} = 0 := by
  unfold f89
  exact measure_singleton x
lemma c6 (x : Option unitInterval) :
    f89 (e34 x) = ENNReal.ofReal (e55 x) := by
  cases x with
  | none =>
    have := c33
    simp [e34, e55]
  | some a =>
    have h : Set.Iio (a : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 (a : ℝ) := by
      ext t
      constructor
      · rintro ⟨ht, h₁, _⟩
        exact ⟨h₁, ht⟩
      · intro ht
        exact ⟨ht.2, ht.1, ht.2.le.trans a.2.2⟩
    rw [e34, e55, f89,
      Measure.restrict_apply measurableSet_Iio, h, Real.volume_Ico, sub_zero]
lemma a69 (x : Option unitInterval) :
    MeasurableSet (e34 x) := by
  cases x
  · exact MeasurableSet.univ
  · exact measurableSet_Iio
def e49 (x y : Option unitInterval) : Set (Bool × ℝ × ℝ) :=
  ({true} ×ˢ (e34 x ×ˢ e34 y))ᶜ
lemma c78 (p : unitInterval) (x y : Option unitInterval) :
    g10 p (e49 x y) =
      ENNReal.ofReal (1 - (p : ℝ) * e55 x * e55 y) := by
  have := c33
  have : IsProbabilityMeasure (g10 p) := by unfold g10; infer_instance
  have hm : MeasurableSet ({true} ×ˢ (e34 x ×ˢ e34 y)) :=
    (measurableSet_singleton _).prod
      ((a69 x).prod (a69 y))
  rw [e49, measure_compl hm (measure_ne_top _ _), measure_univ]
  unfold g10
  rw [Measure.prod_prod, Measure.prod_prod, c6,
    c6]
  have hb : (ProbabilityTheory.bernoulliMeasure true false p) {true} = ENNReal.ofReal (p : ℝ) := by
    simp [unitInterval.toNNReal, ENNReal.ofReal, Real.toNNReal_of_nonneg p.2.1]; rfl
  have hx : 0 ≤ e55 x := by cases x with
    | none => simp [e55]
    | some a => exact a.2.1
  have hy : 0 ≤ e55 y := by cases y with
    | none => simp [e55]
    | some a => exact a.2.1
  rw [hb, ← mul_assoc, ← ENNReal.ofReal_mul p.2.1, ← ENNReal.ofReal_mul (mul_nonneg p.2.1 hx),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (mul_nonneg (mul_nonneg p.2.1 hx) hy)]
lemma e79 {m u : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) :
    let E : (Fin m ⊕ Fin u) × (Fin m ⊕ Fin u) → Set (Bool × ℝ × ℝ) := fun e =>
      match e with
      | (.inl i, .inl j) => if i = j then Set.univ else e49 (some (x i)) (some (y j))
      | (.inl i, .inr _) => e49 (some (x i)) none
      | (.inr _, .inl j) => e49 none (some (y j))
      | (.inr _, .inr _) => e49 none none
    (Measure.pi (fun _ => g10 p)) (Set.univ.pi E) =
      (∏ i : Fin m, ∏ j ∈ Finset.univ.erase i,
        ENNReal.ofReal (1 - (p : ℝ) * (x i : ℝ) * (y j : ℝ))) *
      (∏ i : Fin m, ENNReal.ofReal (1 - (p : ℝ) * (x i : ℝ))^u) *
      (∏ j : Fin m, ENNReal.ofReal (1 - (p : ℝ) * (y j : ℝ))^u) *
      ENNReal.ofReal (1 - (p : ℝ))^(u*u) := by
  classical
  have := c33
  have : IsProbabilityMeasure (g10 p) := by unfold g10; infer_instance
  dsimp only
  rw [Measure.pi_pi, Fintype.prod_prod_type, Fintype.prod_sum_type]
  simp only [Fintype.prod_sum_type, c78]
  have hMM (i : Fin m) :
      (∏ j : Fin m, g10 p
        (if i = j then Set.univ else e49 (some (x i)) (some (y j)))) =
        ∏ j ∈ Finset.univ.erase i, ENNReal.ofReal (1 - (p : ℝ) * (x i : ℝ) * (y j : ℝ)) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp only [if_pos, measure_univ, mul_one]
    exact Finset.prod_congr rfl fun j hj => by
      rw [if_neg (Finset.ne_of_mem_erase hj).symm, c78]
      rfl
  simp only [hMM, e55, mul_one, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← pow_mul]
  simp only [← Finset.prod_pow]
  ac_rfl
lemma b30 {ι : Type*} [Fintype ι] (p : unitInterval) :
    (Measure.pi (fun _ : ι => ProbabilityTheory.bernoulliMeasure true false p)).map
      (fun x : ι → Bool => ({i | x i = true} : Set ι).ncard) =
      ProbabilityTheory.binomial (Fintype.card ι) p := by
  classical
  let μ : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p
  let f := fun b : Bool => b = true
  have hf : Measurable f := Measurable.of_discrete
  have hμ : μ.map f = ProbabilityTheory.bernoulliMeasure True False p := by
    convert ProbabilityTheory.map_bernoulliMeasure' true false hf p using 1
    simp [f]
  have : ∀ _ : ι, IsProbabilityMeasure (μ.map f) := fun _ =>
    Measure.isProbabilityMeasure_map hf.aemeasurable
  have hpi := Measure.pi_map_pi (μ := fun _ : ι => μ) (f := fun _ => f)
    (fun _ => hf.aemeasurable)
  simp_rw [hμ] at hpi
  have hset (q : ι → Prop) : Measurable (fun q : ι → Prop => {i | q i}) :=
    MeasurableEquiv.setOfPred.measurable
  have hsetlaw :
      (Measure.pi (fun _ : ι => μ)).map (fun x : ι → Bool => {i | x i = true}) =
        ProbabilityTheory.setBernoulli Set.univ p := by
    rw [ProbabilityTheory.setBernoulli_eq_map, Measure.infinitePi_eq_pi]
    simp only [Set.mem_univ, ← ProbabilityTheory.bernoulliMeasure_def]
    rw [← hpi]
    exact (Measure.map_map (hset (fun _ => False)) (measurable_pi_iff.mpr fun i =>
      hf.comp (measurable_pi_apply i))).symm
  have hbool : Measurable (fun x : ι → Bool => {i | x i = true}) :=
    (hset (fun _ => False)).comp (measurable_pi_iff.mpr fun i => hf.comp (measurable_pi_apply i))
  change (Measure.pi (fun _ : ι => μ)).map (Set.ncard ∘ (fun x : ι → Bool => {i | x i = true})) = _
  rw [← Measure.map_map (by fun_prop : Measurable (Set.ncard : Set ι → ℕ)) hbool, hsetlaw]
  apply Measure.ext_of_measureReal_singleton
  intro k
  rw [ProbabilityTheory.map_ncard_setBernoulli_real_singleton (Set.toFinite _),
    ProbabilityTheory.binomial_real_singleton]
  simp
lemma d30 {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι]
    (p : unitInterval) (policy : List (ι × Bool) → Option ι) (hist : List (ι × Bool))
    (hpos : (Measure.pi (fun _ : ι => ProbabilityTheory.bernoulliMeasure true false p))
      (f11 policy hist) ≠ 0) (e : ι' ↪ {i // i ∉ hist.map Prod.fst}) :
    let μ : Measure (ι → Bool) := Measure.pi (fun _ => ProbabilityTheory.bernoulliMeasure true false p)
    (ProbabilityTheory.cond μ (f11 policy hist)).map
       (fun x : ι → Bool => ({i : ι' | x (e i).val = true} : Set ι').ncard) =
      ProbabilityTheory.binomial (Fintype.card ι') p := by
  classical
  let ν := ProbabilityTheory.bernoulliMeasure true false p
  let J := {i // i ∉ hist.map Prod.fst}
  let μ : Measure (ι → Bool) := Measure.pi (fun _ => ν)
  let g : (ι → Bool) → (J → Bool) := fun x i => x i.val
  let h : (J → Bool) → (ι' → Bool) := fun x i => x (e i)
  have hg : Measurable g := measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hh : Measurable h := measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hmap : (Measure.pi (fun _ : J => ν)).map h =
      Measure.pi (fun _ : ι' => ν) := by
    let U : Measure (J → Bool) := Measure.pi (fun _ : J => ν)
    have hind : ProbabilityTheory.iIndepFun (fun i (x : J → Bool) => x i) U :=
      ProbabilityTheory.iIndepFun_pi (fun _ => aemeasurable_id)
    have hi := ProbabilityTheory.iIndepFun.precomp e.injective hind
    symm
    apply Measure.pi_eq
    intro S hS
    rw [Measure.map_apply hh (MeasurableSet.univ_pi hS)]
    rw [show h ⁻¹' Set.univ.pi S = ⋂ i ∈ (Finset.univ : Finset ι'), (fun x => x (e i)) ⁻¹' S i by
      ext x; simp [h]]
    rw [hi.measure_inter_preimage_eq_mul _ (fun i _ => hS i)]
    exact Finset.prod_congr rfl fun i _ =>
      (measurePreserving_eval (fun _ : J => ν) (e i)).measure_preimage (hS i).nullMeasurableSet
  let count : (ι' → Bool) → ℕ := fun x => ({i : ι' | x i = true} : Set ι').ncard
  have hc : Measurable count := Measurable.of_discrete
  change (ProbabilityTheory.cond μ (f11 policy hist)).map ((count ∘ h) ∘ g) = _
  rw [← Measure.map_map (hc.comp hh) hg, e68 (fun _ => ν) policy hist hpos,
    ← Measure.map_map hc hh, hmap, b30]
lemma b29 (d : ℕ) {a : ℝ} (ha : 0 < a) :
    (volume : Measure (Fin d → ℝ)).map (fun x i => a * x i) =
      ENNReal.ofReal (a⁻¹ ^ d) • volume := by
  classical
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun _ => a)
  have hd : M.det = a^d := by simp [M, Matrix.det_diagonal]
  have hM : M.det ≠ 0 := by rw [hd]; exact pow_ne_zero d ha.ne'
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi hM
  rw [hd, ← inv_pow, abs_of_pos (pow_pos (inv_pos.mpr ha) _)] at h
  have hf : (fun x : Fin d → ℝ => fun i => a * x i) = (Matrix.toLin' M : (Fin d → ℝ) → _) := by
    funext x i
    simp [M, Matrix.diagonal_toLin', smul_eq_mul]
  rwa [hf]
lemma a79 (d : ℕ) {T S : ℝ} (hT : 0 < T) (hS : 0 < S)
    {B : Set (Fin d → ℝ)} (hB : MeasurableSet B) :
    (volume : Measure (Fin d → ℝ)) {x ∈ g8 d S |
      (fun i => (T / S) * x i) ∈ B} =
      ENNReal.ofReal ((S / T) ^ d) * volume (g8 d T ∩ B) := by
  let f (x : Fin d → ℝ) (i : Fin d) := T / S * x i
  have hscale := div_pos hT hS
  have hf : Measurable f := measurable_pi_iff.mpr fun i => measurable_const.mul (measurable_pi_apply i)
  have he : {x ∈ g8 d S | f x ∈ B} = f ⁻¹' (g8 d T ∩ B) := by
    ext x
    change ((∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ S) ∧ f x ∈ B ↔
      ((∀ i, 0 ≤ f x i) ∧ ∑ i, f x i ≤ T) ∧ f x ∈ B
    have hsum : (∑ i, f x i) = (T / S) * ∑ i, x i := (Finset.mul_sum _ _ _).symm
    have ht : (T / S) * S = T := div_mul_cancel₀ _ hS.ne'
    rw [hsum, show ((T / S) * ∑ i, x i ≤ T) ↔ (∑ i, x i) ≤ S by
      nth_rw 2 [← ht]
      exact mul_le_mul_iff_of_pos_left hscale]
    simp only [f, mul_nonneg_iff_of_pos_left hscale]
  rw [he, ← Measure.map_apply hf ((d39 _ _).inter hB),
    b29 d hscale, inv_div, Measure.smul_apply, smul_eq_mul]
lemma a46 (d : ℕ) (f : Fin d → ℝ → ENNReal)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin d → ℝ, ∏ i, f i (x i)) = ∏ i, ∫⁻ x, f i x := by
  induction d with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_one]
    rw [Measure.volume_pi_eq_dirac, measure_univ]
  | succ d ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (0 : Fin (d + 1))
    have he : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
    have hsplit := (he.symm e).lintegral_map_equiv (fun x : Fin (d + 1) → ℝ => ∏ i, f i (x i))
    rw [hsplit]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, e]
    simp_rw [Fin.prod_univ_succ, ← Fin.succAbove_zero, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove]
    change (∫⁻ y : ℝ × (Fin d → ℝ), f 0 y.1 * (∏ i : Fin d, f i.succ (y.2 i))
         ∂(Measure.prod volume volume)) = _
    have hm : Measurable (fun y : Fin d → ℝ => ∏ i, f i.succ (y i)) :=
      Finset.measurable_prod _ (fun i _ => (hf i.succ).comp (measurable_pi_apply i))
    rw [lintegral_prod_mul (hf 0).aemeasurable hm.aemeasurable,
      ih (fun i : Fin d => f i.succ) (fun i => hf i.succ), Fin.succAbove_zero]
lemma e29 (d : ℕ) :
    Measure.pi (fun _ : Fin d => ProbabilityTheory.expMeasure 1) =
      (volume : Measure (Fin d → ℝ)).withDensity
        (fun x => ∏ i, ProbabilityTheory.exponentialPDF 1 (x i)) := by
  have : ∀ _ : Fin d, IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    fun _ => ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  apply Measure.pi_eq
  intro S hS
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), ← lintegral_indicator (MeasurableSet.univ_pi hS)]
  have hp (x : Fin d → ℝ) : (Set.univ.pi S).indicator
      (fun x : Fin d → ℝ => ∏ i, ProbabilityTheory.exponentialPDF 1 (x i)) x =
        ∏ i, (S i).indicator (ProbabilityTheory.exponentialPDF 1) (x i) := by
    classical
    by_cases hx : x ∈ Set.univ.pi S
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i (Set.mem_univ _)) _).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ S i := by simpa [Set.mem_univ_pi, not_forall] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp_rw [hp]
  have hm (i : Fin d) : Measurable ((S i).indicator (ProbabilityTheory.exponentialPDF 1)) :=
    ((ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal).indicator (hS i)
  rw [a46 _ _ hm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hS i), ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
    withDensity_apply _ (hS i)]
  rfl
lemma d13 (d : ℕ) (x : Fin d → ℝ) :
    (∏ i, ProbabilityTheory.exponentialPDF 1 (x i)) =
      {y : Fin d → ℝ | ∀ i, 0 ≤ y i}.indicator
        (fun y => ENNReal.ofReal (Real.exp (-∑ i, y i))) x := by
  classical
  by_cases hx : ∀ i, 0 ≤ x i
  · rw [Set.indicator_of_mem (show x ∈ {y : Fin d → ℝ | ∀ i, 0 ≤ y i} from hx)]
    simp_rw [ProbabilityTheory.exponentialPDF_of_nonneg (hx _), one_mul,
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos (-x i)).le), ← Real.exp_sum,
      Finset.sum_neg_distrib]
  · rw [Set.indicator_of_notMem (show x ∉ {y : Fin d → ℝ | ∀ i, 0 ≤ y i} from hx)]
    obtain ⟨i, hi⟩ := not_forall.mp hx
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (ProbabilityTheory.exponentialPDF_of_neg (lt_of_not_ge hi))
noncomputable def b59 (d : ℕ) (T : ℝ) (x : Fin (d+1) → ℝ) :
    Fin d → ℝ := fun i => (T / ∑ j, x j) * x i.succ
lemma d60 (d : ℕ) {T : ℝ} (hT : 0 < T) :
    (Measure.pi (fun _ : Fin (d+1) => ProbabilityTheory.expMeasure 1)).map
      (b59 d T) =
      ProbabilityTheory.cond volume (g8 d T) := by
  classical
  have : ∀ _ : Fin (d+1), IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    fun _ => ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  let law := (Measure.pi (fun _ : Fin (d+1) => ProbabilityTheory.expMeasure 1)).map
    (b59 d T)
  have hsample : Measurable (b59 d T) := by
    unfold b59
    fun_prop
  have : IsProbabilityMeasure law := Measure.isProbabilityMeasure_map hsample.aemeasurable
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (0 : Fin (d + 1))
  let g := fun y : ℝ × (Fin d → ℝ) => (y.1 + ∑ i, y.2 i, y.2)
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
  have hg : MeasurePreserving g := c62 d
  have hcomp := hg.comp he
  have hsum (x : Fin (d+1) → ℝ) : (g (e x)).1 = ∑ i, x i := by
    simp [g, e, Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Fin.tail]
  have hcoords (x : Fin (d+1) → ℝ) (i : Fin d) : (g (e x)).2 i = x i.succ := by
    simp [g, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Fin.tail]
  have hnonneg (x : Fin (d+1) → ℝ) :
      (∀ i, 0 ≤ x i) ↔ (g (e x)).2 ∈ g8 d (g (e x)).1 := by
    simp only [g8, Set.mem_ofPred_eq, hsum, hcoords, Fin.sum_univ_succ, Fin.forall_fin_succ]
    constructor
    · intro h
      exact ⟨h.2, le_add_of_nonneg_left h.1⟩
    · intro h
      exact ⟨by linarith [h.2], h.1⟩
  have hz : ∀ᵐ x : Fin (d+1) → ℝ, (g (e x)).1 ≠ 0 := by
    refine ae_iff.mpr ?_
    rw [show {x : Fin (d+1) → ℝ | ¬ (g (e x)).1 ≠ 0} =
      (g ∘ e) ⁻¹' ({0} ×ˢ (Set.univ : Set (Fin d → ℝ))) by ext x; simp]
    rw [hcomp.measure_preimage ((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet]
    change ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) ({0} ×ˢ Set.univ) = 0
    rw [Measure.prod_prod, measure_singleton, zero_mul]
  let K := ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-z)) * ENNReal.ofReal ((z/T)^d)
  have hlaw (B : Set (Fin d → ℝ)) (hB : MeasurableSet B) :
      law B = K * volume (g8 d T ∩ B) := by
    let U : Set (ℝ × (Fin d → ℝ)) :=
      {y | 0 < y.1 ∧ y.2 ∈ g8 d y.1 ∧ (fun i => (T/y.1) * y.2 i) ∈ B}
    have hU : MeasurableSet U := by
      have hF : Measurable (fun y : ℝ × (Fin d → ℝ) => fun i : Fin d => (T/y.1) * y.2 i) :=
        measurable_pi_iff.mpr fun i => (measurable_const.div measurable_fst).mul
          ((measurable_pi_apply i).comp measurable_snd)
      have hs : Measurable (fun y : ℝ × (Fin d → ℝ) => ∑ i, y.2 i) := by fun_prop
      have ha : MeasurableSet {y : ℝ × (Fin d → ℝ) | ∀ i : Fin d, 0 ≤ y.2 i} := by
        rw [show {y : ℝ × (Fin d → ℝ) | ∀ i : Fin d, 0 ≤ y.2 i} =
          ⋂ i : Fin d, {y | 0 ≤ y.2 i} by ext; simp]
        exact MeasurableSet.iInter fun i =>
          measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd)
      exact (measurable_fst measurableSet_Ioi).inter
        ((ha.inter (measurableSet_le hs measurable_fst)).inter (hF hB))
    let F := U.indicator (fun y : ℝ × (Fin d → ℝ) => ENNReal.ofReal (Real.exp (-y.1)))
    have hF : Measurable F := by
      exact ((Real.measurable_exp.comp measurable_fst.neg).ennreal_ofReal).indicator hU
    change (Measure.pi (fun _ : Fin (d+1) => ProbabilityTheory.expMeasure 1)).map
      (b59 d T) B = _
    rw [Measure.map_apply hsample hB, e29, withDensity_apply _ (hsample hB),
      ← lintegral_indicator (hsample hB)]
    calc
      _ = ∫⁻ x : Fin (d+1) → ℝ, F ((g ∘ e) x) := by
        apply lintegral_congr_ae
        filter_upwards [hz] with x hx
        simp_rw [d13]
        by_cases hpos : 0 < (g (e x)).1
        · by_cases h : (∀ i, 0 ≤ x i) ∧ b59 d T x ∈ B
          · dsimp only [F, Function.comp_apply]
            have hy : (g (e x)) ∈ U := ⟨hpos, (hnonneg x).mp h.1, by
              rw [hsum]
              simp_rw [hcoords]
              exact h.2⟩
            rw [Set.indicator_of_mem (show x ∈ b59 d T ⁻¹' B from h.2),
              Set.indicator_of_mem (show x ∈ {y : Fin (d+1) → ℝ | ∀ i, 0 ≤ y i} from h.1),
              Set.indicator_of_mem hy, hsum]
          · have hy : (g (e x)) ∉ U := fun hh => h ⟨(hnonneg x).mpr hh.2.1, by
              have hh' := hh.2.2
              simp only [hsum, hcoords] at hh'
              exact hh' ⟩
            simp only [Function.comp_apply, F, Set.indicator_of_notMem hy]
            by_cases hb : b59 d T x ∈ B
            · rw [Set.indicator_of_mem (show x ∈ b59 d T ⁻¹' B from hb),
                Set.indicator_of_notMem (show x ∉ {y : Fin (d+1) → ℝ | ∀ i, 0 ≤ y i}
                  from fun h' => h ⟨h', hb⟩)]
            · exact Set.indicator_of_notMem (show x ∉ b59 d T ⁻¹' B from hb) _
        · have hy : (g (e x)) ∉ U := fun h => hpos h.1
          have hbad : ¬ ∀ i, 0 ≤ x i := fun h => hpos (lt_of_le_of_ne
            (by rw [hsum]; exact Finset.sum_nonneg fun i _ => h i) hx.symm)
          have hn : x ∉ {y : Fin (d+1) → ℝ | ∀ i, 0 ≤ y i} := hbad
          simp only [Function.comp_apply, F, Set.indicator_of_notMem hy]
          apply Set.indicator_apply_eq_zero.mpr
          intro _
          exact Set.indicator_of_notMem hn _
      _ = ∫⁻ y : ℝ × (Fin d → ℝ), F y := hcomp.lintegral_comp hF
      _ = _ := by
        change (∫⁻ y : ℝ × (Fin d → ℝ), F y ∂Measure.prod volume volume) = _
        rw [lintegral_prod _ hF.aemeasurable]
        have hinner (z : ℝ) :
            (∫⁻ x : Fin d → ℝ, F (z,x)) =
              (Set.Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal (Real.exp (-t)) *
                ENNReal.ofReal ((t/T)^d) * volume (g8 d T ∩ B)) z := by
          by_cases hpos : 0 < z
          · let V := {x ∈ g8 d z | (fun i => (T/z)*x i) ∈ B}
            have hV : MeasurableSet V := by
              have hm : Measurable (fun x : Fin d → ℝ => fun i => (T/z) * x i) :=
                measurable_pi_iff.mpr fun i => measurable_const.mul (measurable_pi_apply i)
              exact (d39 _ _).inter (hm hB)
            have heq (x : Fin d → ℝ) :
                F (z,x) = V.indicator (fun _ => ENNReal.ofReal (Real.exp (-z))) x := by
              simp [F, U, V, Set.indicator_apply, hpos]
            simp_rw [heq]
            rw [lintegral_indicator_const hV, Set.indicator_of_mem (show z ∈ Set.Ioi 0 from hpos),
              a79 d hT hpos hB, mul_assoc]
          · have heq (x : Fin d → ℝ) : F (z,x) = 0 := Set.indicator_of_notMem (show (z,x) ∉ U from fun h => hpos h.1) _
            simp_rw [heq, lintegral_zero]
            rw [Set.indicator_of_notMem (show z ∉ Set.Ioi 0 from hpos)]
        simp_rw [hinner]
        rw [lintegral_indicator measurableSet_Ioi, lintegral_mul_const _ (by fun_prop)]
  have hVpos : volume (g8 d T) ≠ 0 := by
    rw [e85 d T hT.le]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hVfin : volume (g8 d T) ≠ ⊤ := by
    rw [e85 d T hT.le]
    exact ENNReal.ofReal_ne_top
  have hK := hlaw Set.univ MeasurableSet.univ
  rw [measure_univ, Set.inter_univ] at hK
  have hK' := congrArg (· * (volume (g8 d T))⁻¹) hK
  simp only [one_mul, mul_assoc, ENNReal.mul_inv_cancel hVpos hVfin, mul_one] at hK'
  ext B hB
  change law B = _
  rw [hlaw B hB, ← hK', ProbabilityTheory.cond_apply (d39 d T)]
lemma c99 {a n : ℝ} (ha : 0 < a) (f : ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ x in Set.Ioc 0 n, f (a*x)) =
      ENNReal.ofReal a⁻¹ * (∫⁻ z in Set.Ioc 0 (a*n), f z) := by
  have hm : Measurable (fun x : ℝ => a*x) := measurable_const.mul measurable_id
  have he : (fun x : ℝ => a*x) ⁻¹' Set.Ioc 0 (a*n) = Set.Ioc 0 n := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc, mul_pos_iff_of_pos_left ha,
      mul_le_mul_iff_of_pos_left ha]
  rw [← he, ← lintegral_map hf hm, ← Measure.restrict_map hm measurableSet_Ioc, Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha),
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
lemma b84 (d : ℕ) {p A n : ℝ} (hp : 0 < p) (hA : 0 < A)
    (f : ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ B in Set.Ioc 0 n, ENNReal.ofReal ((A*B)^d) * f (p*A*B)) =
      ∫⁻ z in Set.Ioc 0 (p*A*n), ENNReal.ofReal (p⁻¹^(d+1) * z^d / A) * f z := by
  let g (z : ℝ) := ENNReal.ofReal ((z/p)^d) * f z
  have hg : Measurable g := by
    unfold g
    exact (((measurable_id.div_const p).pow_const d).ennreal_ofReal).mul hf
  have he (B : ℝ) : (p * A * B) / p = A * B := by field_simp
  have hM : ∀ B : ℝ, ENNReal.ofReal ((A*B)^d) * f (p*A*B) = g ((p*A)*B) := by
    intro B
    change _ = ENNReal.ofReal (((p*A*B)/p)^d) * f (p*A*B)
    rw [he]
  simp_rw [hM]
  rw [c99 (mul_pos hp hA) g hg, ← lintegral_const_mul _ hg]
  refine setLIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
  dsimp [g]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_nonneg hp.le hA.le))]
  congr 2
  simp only [div_eq_mul_inv, mul_pow, pow_succ, mul_inv]
  ring
lemma c68 {p n z : ℝ} (hp : 0 < p) (hn : 0 < n)
    (hz : z ∈ Set.Ioc (0 : ℝ) (p * n^2)) :
    (∫⁻ a in Set.Icc (z / (p*n)) n, ENNReal.ofReal a⁻¹) =
      ENNReal.ofReal (Real.log (p*n^2/z)) := by
  have hl : 0 < z / (p*n) := div_pos hz.1 (mul_pos hp hn)
  have hle : z / (p*n) ≤ n := (div_le_iff₀ (mul_pos hp hn)).mpr (by
    nlinarith [hz.2])
  have hi : IntervalIntegrable (fun a : ℝ => a⁻¹) volume (z / (p*n)) n := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_id.inv₀
    intro x hx
    exact (hl.trans_le ((Set.uIcc_of_le hle ▸ hx).1)).ne'
  have hint : IntegrableOn (fun a : ℝ => a⁻¹) (Set.Icc (z / (p*n)) n) := by
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp hi
  have hae : 0 ≤ᵐ[volume.restrict (Set.Icc (z / (p*n)) n)] (fun a : ℝ => a⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact inv_nonneg.mpr (hl.le.trans hx.1)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hae, ← restrict_Ioc_eq_restrict_Icc,
    ← intervalIntegral.integral_of_le hle, integral_inv_of_pos hl hn]
  congr 2
  field_simp
lemma d90 (d : ℕ) {p n : ℝ} (hp : 0 < p) (hn : 0 < n)
    (f : ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ A in Set.Ioc 0 n, ∫⁻ B in Set.Ioc 0 n, ENNReal.ofReal ((A*B)^d) * f (p*A*B)) =
      ∫⁻ z in Set.Ioc 0 (p*n^2),
        ENNReal.ofReal (p⁻¹^(d+1) * z^d) * f z * ENNReal.ofReal (Real.log (p*n^2/z)) := by
  let g (z : ℝ) := ENNReal.ofReal (p⁻¹^(d+1) * z^d) * f z
  have hg : Measurable g := (by fun_prop : Measurable (fun z : ℝ =>
    ENNReal.ofReal (p⁻¹^(d+1) * z^d))).mul hf
  let E : Set (ℝ × ℝ) := {az | az.1 ∈ Set.Ioc 0 n ∧ az.2 ∈ Set.Ioc 0 (p*az.1*n)}
  have hE : MeasurableSet E := by
    have hi : MeasurableSet {az : ℝ × ℝ | az.2 ≤ p*az.1*n} :=
      measurableSet_le measurable_snd (by fun_prop)
    exact (measurable_fst measurableSet_Ioc).inter ((measurable_snd measurableSet_Ioi).inter hi)
  let F := E.indicator (fun az => ENNReal.ofReal az.1⁻¹ * g az.2)
  have hF : Measurable F :=
    (measurable_fst.inv.ennreal_ofReal.mul (hg.comp measurable_snd)).indicator hE
  have hfirst (A : ℝ) : (∫⁻ z : ℝ, F (A,z)) =
      (Set.Ioc (0 : ℝ) n).indicator
        (fun a => ∫⁻ z in Set.Ioc 0 (p*a*n),
          ENNReal.ofReal (p⁻¹^(d+1) * z^d / a) * f z) A := by
    by_cases hA : A ∈ Set.Ioc 0 n
    · rw [Set.indicator_of_mem hA, ← lintegral_indicator measurableSet_Ioc]
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ Set.Ioc 0 (p*A*n)
      · simp only [F, Set.indicator_of_mem (show (A,z) ∈ E from ⟨hA, hz⟩), Set.indicator_of_mem hz]
        change ENNReal.ofReal A⁻¹ * (ENNReal.ofReal (p⁻¹^(d+1) * z^d) * f z) = _
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hA.1.le)]
        congr 2
        ring
      · simp only [F, Set.indicator_of_notMem (show (A,z) ∉ E from fun h => hz h.2),
          Set.indicator_of_notMem hz]
    · have hi (z : ℝ) : F (A,z) = 0 := Set.indicator_of_notMem (show (A,z) ∉ E from fun h => hA h.1) _
      simp_rw [hi, lintegral_zero, Set.indicator_of_notMem hA]
  have hsecond (z : ℝ) : (∫⁻ A : ℝ, F (A,z)) =
      (Set.Ioc (0 : ℝ) (p*n^2)).indicator (fun z =>
        g z * ENNReal.ofReal (Real.log (p*n^2/z))) z := by
    by_cases hz : z ∈ Set.Ioc (0 : ℝ) (p*n^2)
    · have hl : 0 < z/(p*n) := div_pos hz.1 (mul_pos hp hn)
      have he (A : ℝ) : (A,z) ∈ E ↔ A ∈ Set.Icc (z/(p*n)) n := by
        constructor
        · intro h
          refine ⟨(div_le_iff₀ (mul_pos hp hn)).mpr ?_, h.1.2⟩
          linarith only [h.2.2]
        · intro h
          refine ⟨⟨hl.trans_le h.1, h.2⟩, hz.1, ?_⟩
          linarith only [(div_le_iff₀ (mul_pos hp hn)).mp h.1]
      have heq (A : ℝ) : F (A,z) =
          (Set.Icc (z/(p*n)) n).indicator (fun A => ENNReal.ofReal A⁻¹ * g z) A := by
        simp [F, Set.indicator_apply, he]
      simp_rw [heq]
      rw [Set.indicator_of_mem hz, lintegral_indicator measurableSet_Icc,
        lintegral_mul_const _ (show Measurable (fun a : ℝ => ENNReal.ofReal a⁻¹) from measurable_id.inv.ennreal_ofReal),
        c68 hp hn hz, mul_comm]
    · have h (A : ℝ) : (A,z) ∉ E := by
        intro hA
        apply hz
        refine ⟨hA.2.1, hA.2.2.trans ?_⟩
        calc
          p*A*n ≤ p*n*n := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA.1.2 hp.le) hn.le
          _ = _ := by ring
      simp_rw [F, Set.indicator_of_notMem (h _), lintegral_zero, Set.indicator_of_notMem hz]
  calc
    _ = ∫⁻ A in Set.Ioc 0 n, ∫⁻ z in Set.Ioc 0 (p*A*n),
          ENNReal.ofReal (p⁻¹^(d+1) * z^d / A) * f z := by
        exact setLIntegral_congr_fun measurableSet_Ioc fun A hA =>
          b84 d hp hA.1 f hf
    _ = ∫⁻ A : ℝ, ∫⁻ z : ℝ, F (A,z) := by
      simp_rw [hfirst]
      rw [lintegral_indicator measurableSet_Ioc]
    _ = ∫⁻ z : ℝ, ∫⁻ A : ℝ, F (A,z) :=
      lintegral_lintegral_swap (by exact hF.aemeasurable)
    _ = _ := by
      simp_rw [hsecond]
      rw [lintegral_indicator measurableSet_Ioc]
lemma b49 {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (hv : ∀ i ∈ s, v i ≤ 1) :
    (∏ i ∈ s, (1 - v i)) ≤ Real.exp (-∑ i ∈ s, v i) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod (fun i hi => sub_nonneg.mpr (hv i hi))
    (fun i _ => by linarith [Real.add_one_le_exp (-v i)])
lemma e43 {m u : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) :
    let X : ℝ := ∑ i, (x i : ℝ)
    let Y : ℝ := ∑ j, (y j : ℝ)
    (∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, (1 - (p : ℝ) * (x i : ℝ) * (y j : ℝ))) *
      (∏ i : Fin m, (1 - (p : ℝ) * (x i : ℝ))^u) *
      (∏ j : Fin m, (1 - (p : ℝ) * (y j : ℝ))^u) *
      (1 - (p : ℝ))^(u*u) ≤
      Real.exp (-(p : ℝ)*(X+u)*(Y+u)+(p : ℝ)*(∑ i, (x i : ℝ)*(y i : ℝ))) := by
  classical
  dsimp only
  have hmul (a b : unitInterval) : (p : ℝ) * (a : ℝ) * (b : ℝ) ≤ 1 := calc
    _ ≤ (p : ℝ) * 1 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left a.2.2 p.2.1) b.2.2 b.2.1 (mul_nonneg p.2.1 zero_le_one)
    _ ≤ _ := by simpa using p.2.2
  have h₁ : (∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, (1 - (p : ℝ) * (x i : ℝ) * (y j : ℝ))) ≤
      Real.exp (-∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (p : ℝ) * (x i : ℝ) * (y j : ℝ)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro i _
      exact Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hmul (x i) (y j))
    · intro i _
      exact b49 _ _ (fun j _ => hmul (x i) (y j))
  have happ (z : Fin m → unitInterval) :
      (∏ i : Fin m, (1 - (p : ℝ) * (z i : ℝ))^u) ≤
        Real.exp (-(u : ℝ) * ((p : ℝ) * ∑ i, (z i : ℝ))) := by
    rw [Finset.prod_pow]
    have h₀ (i : Fin m) : (p : ℝ) * (z i : ℝ) ≤ 1 := by
      exact (mul_le_of_le_one_right p.2.1 (z i).2.2).trans p.2.2
    refine (pow_le_pow_left₀
      (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (h₀ i))
      (b49 _ _ (fun i _ => h₀ i)) _).trans_eq ?_
    rw [← Real.exp_nat_mul, ← Finset.mul_sum]
    congr 1
    ring
  have hup : (1 - (p : ℝ)) ^ (u*u) ≤ Real.exp (-(u : ℝ) * u * p) := by
    refine (pow_le_pow_left₀ (sub_nonneg.mpr p.2.2)
      (show 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) by linarith [Real.add_one_le_exp (-(p : ℝ))]) _).trans_eq ?_
    rw [← Real.exp_nat_mul, Nat.cast_mul]
    congr 1
    ring
  have hsum (i : Fin m) :
      ∑ j ∈ Finset.univ.erase i, (p : ℝ) * (x i : ℝ) * (y j : ℝ) =
      (p : ℝ) * (x i : ℝ) * (∑ j, (y j : ℝ)) - (p : ℝ) * (x i : ℝ) * (y i : ℝ) := by
    rw [Finset.mul_sum]
    apply eq_sub_of_add_eq
    exact Finset.sum_erase_add _ _ (Finset.mem_univ _)
  calc
    _ ≤ Real.exp (-∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (p : ℝ) * (x i : ℝ) * (y j : ℝ)) *
          Real.exp (-(u : ℝ) * ((p : ℝ) * ∑ i : Fin m, (x i : ℝ))) *
          Real.exp (-(u : ℝ) * ((p : ℝ) * ∑ j : Fin m, (y j : ℝ))) *
          Real.exp (-(u : ℝ) * u * p) := by
      have hx₀ : 0 ≤ ∏ i : Fin m, (1 - (p : ℝ) * (x i : ℝ))^u :=
        Finset.prod_nonneg fun i _ => pow_nonneg
          (sub_nonneg.mpr ((mul_le_of_le_one_right p.2.1 (x i).2.2).trans p.2.2)) _
      have hy₀ : 0 ≤ ∏ i : Fin m, (1 - (p : ℝ) * (y i : ℝ))^u :=
        Finset.prod_nonneg fun i _ => pow_nonneg
          (sub_nonneg.mpr ((mul_le_of_le_one_right p.2.1 (y i).2.2).trans p.2.2)) _
      exact mul_le_mul
        (mul_le_mul (mul_le_mul h₁ (happ x) hx₀ (Real.exp_nonneg _))
          (happ y) hy₀ (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
        hup (pow_nonneg (sub_nonneg.mpr p.2.2) _)
        (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _))
    _ = _ := by
      have hsumTotal :
          (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (p : ℝ)*(x i : ℝ)*(y j : ℝ)) =
          (p : ℝ)*(∑ i, (x i : ℝ))*(∑ j, (y j : ℝ)) -
            (p : ℝ)*(∑ i, (x i : ℝ)*(y i : ℝ)) := by
        simp_rw [hsum]
        rw [Finset.sum_sub_distrib]
        congr 1
        · rw [← Finset.sum_mul, ← Finset.mul_sum]
        · simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hsumTotal]
      congr 1
      ring
lemma b1 {n : ℕ} {p : unitInterval} {a : ℝ}
    {ω : Profile n × Admissibility n} (h : ω ∈ hyperbolaEvent n p a) :
    ∃ M N : PartialMatching n, IsPartialStable ω.1 ω.2 M ∧ IsPartialStable ω.1 ω.2 N ∧
      5 / 6 - 2 * a ≤
        |(totalWifeRank ω.1 ω.2 M : ℝ) - totalWifeRank ω.1 ω.2 N| /
          Real.sqrt ((p : ℝ) * (n : ℝ)^3) := by
  obtain ⟨_, _, _, he⟩ := h
  obtain ⟨M, hM, hm⟩ := he (3 / 2) ⟨by norm_num, le_rfl⟩
  obtain ⟨N, hN, hn⟩ := he (2 / 3) ⟨le_rfl, by norm_num⟩
  let s := Real.sqrt ((p : ℝ) * (n : ℝ)^3)
  have hl := (abs_le.mp ((le_max_left _ _).trans hm)).1
  have hu := (abs_le.mp ((le_max_left _ _).trans hn)).2
  change -a ≤ (totalWifeRank ω.1 ω.2 M : ℝ) / s - 3/2 at hl
  change (totalWifeRank ω.1 ω.2 N : ℝ) / s - 2/3 ≤ a at hu
  refine ⟨M, N, hM, hN, ?_⟩
  change _ ≤ |(totalWifeRank ω.1 ω.2 M : ℝ) - totalWifeRank ω.1 ω.2 N| / s
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  rw [← show |s| = s from abs_of_nonneg hs, ← abs_div, sub_div]
  exact (show 5 / 6 - 2 * a ≤ (totalWifeRank ω.1 ω.2 M : ℝ) / s -
    (totalWifeRank ω.1 ω.2 N : ℝ) / s by linarith).trans (le_abs_self _)
lemma e76 {c : ℕ → ℝ} {prob : ℕ → ENNReal} (C : ℝ)
    (hc : ∀ n, c n ∈ Set.Icc 0 C)
    (hzero : ∀ (s : ℕ → ℕ), StrictMono s → Tendsto (c ∘ s) atTop (𝓝 0) →
      Tendsto (prob ∘ s) atTop (𝓝 0))
    (hpos : ∀ (s : ℕ → ℕ), StrictMono s → ∀ d > 0, Tendsto (c ∘ s) atTop (𝓝 d) →
      Tendsto (prob ∘ s) atTop (𝓝 0)) :
    Tendsto prob atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => (not_lt_bot ha).elim, ?_⟩
  intro τ hτ
  by_contra h
  have hf : ∃ᶠ n in atTop, τ ≤ prob n := by simpa only [Filter.Frequently, not_le] using h
  choose u hu huτ using frequently_atTop.mp hf
  obtain ⟨r, hr, hur⟩ := strictMono_subseq_of_id_le hu
  let s := u ∘ r
  have hs : StrictMono s := hur
  obtain ⟨d, hd, a, ha, halim⟩ := tendsto_subseq_of_bounded
    (isCompact_Icc (a := (0 : ℝ)) (b := C)).isBounded (fun n => hc (s n))
  rw [isClosed_Icc.closure_eq] at hd
  have hlim : Tendsto (prob ∘ (s ∘ a)) atTop (𝓝 0) := by
    rcases hd.1.eq_or_lt with h₀ | hplus
    · exact hzero (s ∘ a) (hs.comp ha) (h₀.symm ▸ halim)
    · exact hpos (s ∘ a) (hs.comp ha) d hplus halim
  obtain ⟨i, hi⟩ := ((tendsto_order.mp hlim).2 τ hτ).exists
  exact (not_lt_of_ge (huτ (r (a i)))) hi
lemma f83 (m : ℕ) (hm : 1 ≤ m) {l : ℝ} (hl : l < 1) :
    (∫⁻ z : ℝ in Set.Ioi 0, ENNReal.ofReal (Real.exp (l*z) * f23 m z)) =
      ENNReal.ofReal ((1-l)⁻¹^m) := by
  have hi : IntegrableOn (fun z => Real.exp (l*z) * f23 m z) (Set.Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [f92 m hm hl]
    exact pow_ne_zero _ (inv_ne_zero (sub_pos.mpr hl).ne')
  have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 0)]
      (fun z => Real.exp (l*z) * f23 m z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz' : 0 ≤ z := hz.le
    unfold f23
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, f92 m hm hl]
lemma d73 (m : ℕ) (hm : 1 ≤ m) (l t a : ℝ) (hl : l + t < 1) :
    (∫⁻ z : ℝ in Set.Ioi 0 ∩ {z | a ≤ t*z},
      ENNReal.ofReal (Real.exp (l*z) * f23 m z)) ≤
      ENNReal.ofReal (Real.exp (-a) * (1-l-t)⁻¹^m) := by
  let F (z : ℝ) := ENNReal.ofReal (Real.exp ((l+t)*z) * f23 m z)
  have hF : Measurable F := by unfold F f23; fun_prop
  have hs : MeasurableSet (Set.Ioi 0 ∩ {z : ℝ | a ≤ t*z}) :=
    measurableSet_Ioi.inter (measurableSet_le measurable_const (measurable_const.mul measurable_id))
  calc
    _ ≤ ∫⁻ z : ℝ in Set.Ioi 0 ∩ {z | a ≤ t*z}, ENNReal.ofReal (Real.exp (-a)) * F z := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hs] with z hz
      have hz' : 0 ≤ z := hz.1.le
      have hd : 0 ≤ f23 m z := by unfold f23; positivity
      have ha' : a ≤ t*z := hz.2
      have ha : l*z ≤ -a + (l+t)*z := by linarith only [ha']
      dsimp [F]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_assoc, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) hd)
    _ ≤ ∫⁻ z : ℝ in Set.Ioi 0, ENNReal.ofReal (Real.exp (-a)) * F z :=
      lintegral_mono_set Set.inter_subset_left
    _ = _ := by
      rw [lintegral_const_mul _ hF, show (∫⁻ z : ℝ in Set.Ioi 0, F z) =
        ENNReal.ofReal ((1-(l+t))⁻¹^m) from f83 m hm hl,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 4
      ring
lemma a90 {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ t₁ t₂ κ : ℝ, 0 < t₁ ∧ t₂ < 0 ∧ 0 < κ ∧
      ∀ᶠ l : ℝ in 𝓝 0,
        l+t₁ < 1 ∧ l+t₂ < 1 ∧
        -t₁*(1+θ) - Real.log (1-l-t₁) < -κ ∧
        -t₂*(1-θ) - Real.log (1-l-t₂) < -κ := by
  let t := θ/4
  have ht : 0 < t := by dsimp [t]; linarith
  have ht' : t < 1 / 4 := by dsimp [t]; linarith
  have h₁ : -t*(1+θ) - Real.log (1-t) < 0 := by
    have hpos : 0 < 1-t := by linarith
    have hl := Real.one_sub_inv_le_log_of_pos hpos
    have h : (1-t)⁻¹ < 1 + t*(1+θ) := by
      rw [← one_div]
      apply (div_lt_iff₀ hpos).mpr
      have ha : 0 < θ - t*(1+θ) := by
        have := mul_pos ht (by linarith : 0 < 3-θ)
        dsimp [t] at this ⊢
        nlinarith
      nlinarith [mul_pos ht ha]
    linarith
  have h₂ : -(-t)*(1-θ) - Real.log (1-(-t)) < 0 := by
    have hpos : 0 < 1+t := by linarith
    have hl := Real.one_sub_inv_le_log_of_pos hpos
    have h : (1+t)⁻¹ < 1 - t*(1-θ) := by
      rw [← one_div]
      apply (div_lt_iff₀ hpos).mpr
      have ha : 0 < θ - t*(1-θ) := by
        have := mul_pos ht (by linarith : 0 < 3+θ)
        dsimp [t] at this ⊢
        nlinarith
      nlinarith [mul_pos ht ha]
    rw [sub_neg_eq_add]
    linarith
  let κ := min (-(-t*(1+θ) - Real.log (1-t))/2) (-(-(-t)*(1-θ) - Real.log (1-(-t)))/2)
  have hκ : 0 < κ := lt_min (by linarith) (by linarith)
  have ha : -t*(1+θ) - Real.log (1-t) < -κ := by
    have := min_le_left (-(-t*(1+θ) - Real.log (1-t))/2)
      (-(-(-t)*(1-θ) - Real.log (1-(-t)))/2)
    change κ ≤ _ at this
    linarith
  have hb : -(-t)*(1-θ) - Real.log (1-(-t)) < -κ := by
    have := min_le_right (-(-t*(1+θ) - Real.log (1-t))/2)
      (-(-(-t)*(1-θ) - Real.log (1-(-t)))/2)
    change κ ≤ _ at this
    linarith
  refine ⟨t, -t, κ, ht, neg_neg_of_pos ht, hκ, ?_⟩
  have hc (a b : ℝ) (hb : b < 1) : ContinuousAt (fun l : ℝ =>
      a - Real.log (1-l-b)) 0 := by
    exact continuousAt_const.sub ((Real.continuousAt_log (by dsimp; linarith)).comp (by fun_prop))
  filter_upwards [(continuousAt_id.add (continuousAt_const (y := t))).tendsto.eventually_lt_const
      (by linarith : (0 : ℝ)+t < 1),
    (continuousAt_id.add (continuousAt_const (y := -t))).tendsto.eventually_lt_const
      (by linarith : (0 : ℝ)+(-t) < 1),
    (hc (-t*(1+θ)) t (by linarith)).tendsto.eventually_lt_const (by simpa using ha),
    (hc (-(-t)*(1-θ)) (-t) (by linarith)).tendsto.eventually_lt_const (by simpa using hb)]
    with l h₁' h₂' h₃ h₄
  exact ⟨h₁', h₂', h₃, h₄⟩
lemma f86 (b θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ κ > 0, ∀ᶠ m : ℕ in atTop,
      (∫⁻ z : ℝ in Set.Ioi 0 ∩ {z | (1+θ)*(m : ℝ) < z},
          ENNReal.ofReal (Real.exp (b/m*z) * f23 m z)) ≤
        ENNReal.ofReal (Real.exp (-κ*m)) ∧
      (∫⁻ z : ℝ in Set.Ioi 0 ∩ {z | z < (1-θ)*(m : ℝ)},
          ENNReal.ofReal (Real.exp (b/m*z) * f23 m z)) ≤
        ENNReal.ofReal (Real.exp (-κ*m)) := by
  obtain ⟨t₁, t₂, κ, ht₁, ht₂, hκ, ht⟩ := a90 hθ hθ'
  have hb : Tendsto (fun m : ℕ => b / (m : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul b)
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hb.eventually ht] with m hm h
  have bound (t T : ℝ) (hl : b/m+t < 1)
      (ht : -t*T - Real.log (1-b/m-t) < -κ) :
      (∫⁻ z : ℝ in Set.Ioi 0 ∩ {z | (t*T)*(m : ℝ) ≤ t*z},
          ENNReal.ofReal (Real.exp (b/m*z) * f23 m z)) ≤
        ENNReal.ofReal (Real.exp (-κ*m)) := by
    have hr : 0 < (1-b/(m : ℝ)-t) := by linarith
    refine (d73 m hm _ _ _ hl).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [show (1-b/(m : ℝ)-t)⁻¹^m =
      Real.exp ((m : ℝ)*(-Real.log (1-b/(m : ℝ)-t))) by
        rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log hr], ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right ht.le (show 0 ≤ (m : ℝ) by positivity)
    linarith
  refine ⟨(lintegral_mono_set ?_).trans (bound t₁ (1+θ) h.1 h.2.2.1),
    (lintegral_mono_set ?_).trans (bound t₂ (1-θ) h.2.1 h.2.2.2)⟩
  · rintro z ⟨hz, hz'⟩
    exact ⟨hz, by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hz'.le ht₁.le⟩
  · rintro z ⟨hz, hz'⟩
    exact ⟨hz, by rw [mul_assoc]; exact mul_le_mul_of_nonpos_left hz'.le ht₂.le⟩
lemma e27 :
    ∀ᵐ x : ℝ ∂ProbabilityTheory.expMeasure 1, 0 < x := by
  apply ae_iff.mpr
  rw [show {x : ℝ | ¬ 0 < x} = Set.Iic 0 by ext; simp,
    ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure, withDensity_apply _ measurableSet_Iic]
  rw [← restrict_Iio_eq_restrict_Iic]
  exact ProbabilityTheory.lintegral_gammaPDF_of_nonpos le_rfl
lemma g9 {t : ℝ} (ht : t < 1) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (t*x)) ∂ProbabilityTheory.expMeasure 1) =
      ENNReal.ofReal (1-t)⁻¹ := by
  have hpdf : (volume : Measure ℝ).withDensity (ProbabilityTheory.exponentialPDF 1) =
      ProbabilityTheory.expMeasure 1 := rfl
  have hmf : Measurable (ProbabilityTheory.exponentialPDF 1) :=
    (ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal
  have hmg : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (t*x))) := by fun_prop
  rw [← hpdf, lintegral_withDensity_eq_lintegral_mul _ hmf hmg]
  simp only [Pi.mul_apply]
  have he (x : ℝ) :
      ProbabilityTheory.exponentialPDF 1 x * ENNReal.ofReal (Real.exp (t*x)) =
        (Set.Ioi (0 : ℝ)).indicator
          (fun u => ENNReal.ofReal (Real.exp (t*u) * f23 1 u)) x ∨ x = 0 := by
    by_cases hx₀ : x = 0
    · exact Or.inr hx₀
    left
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ioi 0 from hx),
        ProbabilityTheory.exponentialPDF_of_nonneg hx.le, one_mul,
        ← ENNReal.ofReal_mul (by positivity)]
      simp [f23, mul_comm]
    · have hn : x < 0 := lt_of_le_of_ne (le_of_not_gt hx) hx₀
      rw [ProbabilityTheory.exponentialPDF_of_neg hn, zero_mul,
        Set.indicator_of_notMem (show x ∉ Set.Ioi 0 from hx)]
  have hs : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    apply ae_iff.mpr
    simp
  rw [lintegral_congr_ae (f := fun x => ProbabilityTheory.exponentialPDF 1 x *
      ENNReal.ofReal (Real.exp (t*x))) (g := (Set.Ioi (0 : ℝ)).indicator
        (fun u => ENNReal.ofReal (Real.exp (t*u) * f23 1 u))) (by
    filter_upwards [hs] with x hx
    exact (he x).resolve_right hx), lintegral_indicator measurableSet_Ioi]
  simpa using f83 1 (by norm_num) ht
lemma f63 (m : ℕ) {t : ℝ} (ht : t < 1) :
    (∫⁻ x : Fin m → ℝ, ENNReal.ofReal (Real.exp (t*∑ i, x i))
      ∂(Measure.pi fun _ => ProbabilityTheory.expMeasure 1)) =
      ENNReal.ofReal ((1-t)⁻¹^m) := by
  have hh (x : Fin m → ℝ) : ENNReal.ofReal (Real.exp (t*∑ i, x i)) =
      ∏ i, ENNReal.ofReal (Real.exp (t*x i)) := by
    rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
  rw [e29, lintegral_withDensity_eq_lintegral_mul]
  · simp only [Pi.mul_apply, hh, ← Finset.prod_mul_distrib]
    have hm (i : Fin m) : Measurable (fun x : ℝ => ProbabilityTheory.exponentialPDF 1 x *
        ENNReal.ofReal (Real.exp (t*x))) :=
      (ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal.mul (by fun_prop)
    rw [a46 _ _ hm]
    have he : (∫⁻ x, ProbabilityTheory.exponentialPDF 1 x * ENNReal.ofReal (Real.exp (t*x))) =
        ENNReal.ofReal (1-t)⁻¹ := by
      have hmf : Measurable (ProbabilityTheory.exponentialPDF 1) :=
        (ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal
      have hmg : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (t*x))) := by fun_prop
      exact (lintegral_withDensity_eq_lintegral_mul _ hmf hmg).symm.trans (g9 ht)
    simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (inv_nonneg.mpr (sub_nonneg.mpr ht.le))]
  · exact Finset.measurable_prod _ fun i _ =>
      (ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal.comp (measurable_pi_apply i)
  · fun_prop
lemma f7 {h : ℝ} (hh : 0 < h) :
    ∃ γ > 0, ∀ m : ℕ, (Measure.pi (fun _ : Fin m => ProbabilityTheory.expMeasure 1))
      {x | (1+h)*(m : ℝ) < ∑ i, x i} ≤ ENNReal.ofReal (Real.exp (-γ*m)) := by
  let t := min (1/4 : ℝ) (h/(2*(1+h)))
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht' : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let γ := t*(1+h) + Real.log (1-t)
  have hg : 0 < γ := by
    have ht1 := sub_pos.mpr ht'
    have hlog := Real.one_sub_inv_le_log_of_pos ht1
    have h₀ : t*(1+h) ≤ h/2 := by
      have hb := (le_div_iff₀ (by positivity : 0 < 2*(1+h))).mp (min_le_right (1/4 : ℝ)
        (h/(2*(1+h))))
      change t*(2*(1+h)) ≤ h at hb
      linarith
    have h₁ : (1-t)⁻¹ < 1 + t*(1+h) := by
      rw [← one_div]
      apply (div_lt_iff₀ ht1).mpr
      nlinarith [mul_pos ht (show 0 < h - t*(1+h) by linarith)]
    dsimp [γ]
    linarith
  refine ⟨γ, hg, fun m => ?_⟩
  let ν : Measure (Fin m → ℝ) := Measure.pi fun _ => ProbabilityTheory.expMeasure 1
  let S : Set (Fin m → ℝ) := {x | (1+h)*(m : ℝ) < ∑ i, x i}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  have hF : Measurable (fun x : Fin m → ℝ => ENNReal.ofReal (Real.exp (t*∑ i, x i))) := by fun_prop
  calc
    ν S = ∫⁻ x, S.indicator (1 : (Fin m → ℝ) → ENNReal) x ∂ν :=
      (lintegral_indicator_one hS).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-t*((1+h)*m))) *
        ENNReal.ofReal (Real.exp (t*∑ i, x i)) ∂ν := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ S
      · simp only [Set.indicator_of_mem hx, Pi.one_apply]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
          ← Real.exp_add, ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        apply Real.one_le_exp
        have hh := mul_le_mul_of_nonneg_left (show (1+h)*(m : ℝ) ≤ ∑ i, x i from (show
          (1+h)*(m : ℝ) < ∑ i, x i from hx).le) ht.le
        linarith
      · rw [Set.indicator_of_notMem hx]
        exact bot_le
    _ = _ := by
      rw [lintegral_const_mul _ hF, f63 m ht',
        show (1-t)⁻¹ ^ m = Real.exp ((m : ℝ)*(-Real.log (1-t))) by
          rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (sub_pos.mpr ht')],
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      dsimp [γ]
      ring
lemma f59 {h : ℝ} (hh : 0 < h) :
    ∃ γ > 0, ∀ (d : ℕ) (T : ℝ), 0 < T →
      f65 d T ≤ ENNReal.ofReal
        (Real.exp (-γ*(d+1 : ℕ)) +
          Real.exp (-((d+1 : ℕ) : ℝ) * Real.exp (-((1+h)*(d+1 : ℕ)/T)))) := by
  obtain ⟨γ, hγ, htail⟩ := f7 hh
  refine ⟨γ, hγ, fun d T hT => ?_⟩
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  let ν : Measure (Fin (d+1) → ℝ) := Measure.pi fun _ => ProbabilityTheory.expMeasure 1
  let S (x : Fin (d+1) → ℝ) := ∑ i, x i
  let T₀ : ℝ := (1+h)*(d+1 : ℕ)
  let H : Set (Fin (d+1) → ℝ) := {x | T₀ < S x}
  let C : Set (Fin (d+1) → ℝ) := Set.univ.pi fun _ => Set.Iic (T₀/T)
  let F := b59 d T
  have hF : Measurable F := by unfold F b59; fun_prop
  have hcap : f65 d T = ν (F ⁻¹' f35 d T) := by
    rw [← Measure.map_apply hF (b31 _ _)]
    change _ = ((Measure.pi fun _ : Fin (d+1) => ProbabilityTheory.expMeasure 1).map
      (b59 d T)) (f35 d T)
    rw [d60 d hT, ProbabilityTheory.cond_apply (d39 _ _),
      Set.inter_eq_right.mpr (c74 d T), f65, if_neg hT.ne',
      div_eq_mul_inv, mul_comm]
  have hpos : ∀ᵐ x ∂ν, ∀ i, 0 < x i := by
    apply ae_all_iff.mpr
    intro i
    let e := fun x : Fin (d+1) → ℝ => x i
    have hm : MeasurePreserving e ν (ProbabilityTheory.expMeasure 1) :=
      measurePreserving_eval _ i
    have haux : ∀ᵐ y : ℝ ∂ν.map e, 0 < y := hm.map_eq.symm ▸ e27
    exact (ae_map_iff hm.aemeasurable measurableSet_Ioi).mp haux
  have hmon : ν (F ⁻¹' f35 d T) ≤ ν (H ∪ C) := by
    apply measure_mono_ae
    filter_upwards [hpos] with x hx hxB
    by_cases hs : T₀ < S x
    · exact Or.inl hs
    right
    have hsum : 0 < S x := by
      exact (hx 0).trans_le (Finset.single_le_sum (fun i _ => (hx i).le) (Finset.mem_univ 0))
    have hcoef : 0 < T / S x := div_pos hT hsum
    have hscale (i : Fin (d+1)) (hi : (T / S x) * x i ≤ 1) : x i ≤ T₀/T := by
      have hi' := mul_le_mul_of_nonneg_right hi hsum.le
      rw [one_mul, show (T / S x) * x i * S x = x i * T by field_simp] at hi'
      exact (le_div_iff₀ hT).mpr (hi'.trans (le_of_not_gt hs))
    have hzero : (T / S x) * x 0 ≤ 1 := by
      have hrest : T - (∑ i : Fin d, F x i) = (T / S x) * x 0 := by
        change T - (∑ i : Fin d, (T/S x)*x i.succ) = _
        rw [← Finset.mul_sum]
        have he : S x = x 0 + ∑ i : Fin d, x i.succ := Fin.sum_univ_succ _
        calc
          _ = (T/S x) * S x - (T/S x) * ∑ i : Fin d, x i.succ := by rw [div_mul_cancel₀ _ hsum.ne']
          _ = _ := by rw [← mul_sub, he, add_sub_cancel_right]
      have hB : F x ∈ f35 d T := hxB
      rw [← hrest]
      exact hB.2.2
    refine fun i _ => ?_
    refine Fin.cases (hscale 0 hzero) (fun j => hscale j.succ ?_) i
    have hB : F x ∈ f35 d T := hxB
    exact (hB.1 j (Set.mem_univ _)).2
  have hC : ν C = ENNReal.ofReal (1 - Real.exp (-(T₀/T)))^(d+1) := by
    have hT₀ : 0 ≤ T₀/T := by dsimp [T₀]; positivity
    change (Measure.pi (fun _ : Fin (d+1) => ProbabilityTheory.expMeasure 1))
      (Set.univ.pi fun _ => Set.Iic (T₀/T)) = _
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ProbabilityTheory.ofReal_cdf _, ProbabilityTheory.cdf_expMeasure_eq one_pos,
      if_pos hT₀, one_mul]
  have hbound : ν C ≤ ENNReal.ofReal (Real.exp (-((d+1 : ℕ) : ℝ)*Real.exp (-(T₀/T)))) := by
    have hz : 0 ≤ T₀/T := by dsimp [T₀]; positivity
    have h₀ := sub_nonneg.mpr ((Real.exp_le_one_iff).mpr (neg_nonpos.mpr hz))
    have hpos := Real.exp_nonneg (-Real.exp (-(T₀/T)))
    rw [hC, ← ENNReal.ofReal_pow h₀,
      show -((d+1 : ℕ) : ℝ)*Real.exp (-(T₀/T)) =
        ((d+1 : ℕ) : ℝ)*(-Real.exp (-(T₀/T))) by ring, Real.exp_nat_mul]
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ h₀
    linarith [Real.add_one_le_exp (-Real.exp (-(T₀/T)))]
  rw [hcap, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact hmon.trans ((measure_union_le _ _).trans (add_le_add (htail (d+1)) hbound))
def f43 (x y : unitInterval) : Set (Bool × ℝ × ℝ) :=
  {true} ×ˢ (Set.Iio (x : ℝ) ×ˢ Set.Ici (y : ℝ))
lemma c65 (p x y : unitInterval)
    (h : 0 < 1 - (p : ℝ) * (x : ℝ) * (y : ℝ)) :
    ProbabilityTheory.cond (g10 p) (e49 (some x) (some y))
      (f43 x y) =
      ENNReal.ofReal ((p : ℝ) * x * (1-y) / (1-(p : ℝ)*x*y)) := by
  have := c33
  have : IsProbabilityMeasure (g10 p) := by unfold g10; infer_instance
  let E := e49 (some x) (some y)
  let R := f43 x y
  have hE : MeasurableSet E := ((measurableSet_singleton _).prod
    (measurableSet_Iio.prod measurableSet_Iio)).compl
  have hsub : R ⊆ E := by
    intro z hz hbad
    exact (not_lt_of_ge (show (y : ℝ) ≤ z.2.2 from hz.2.2)) (show z.2.2 < (y : ℝ) from hbad.2.2)
  have hmass := c78 p (some x) (some y)
  change ProbabilityTheory.cond (g10 p) E R = _
  rw [ProbabilityTheory.cond_apply hE, Set.inter_eq_right.mpr hsub, hmass]
  have hx : f89 (Set.Iio (x : ℝ)) = ENNReal.ofReal (x : ℝ) :=
    c6 (some x)
  have hy : f89 (Set.Ici (y : ℝ)) = ENNReal.ofReal (1-(y : ℝ)) := by
    rw [f89, Measure.restrict_apply measurableSet_Ici,
      show Set.Ici (y : ℝ) ∩ Set.Icc 0 1 = Set.Icc (y : ℝ) 1 by
        ext x
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, y.2.1.trans h.1, h.2⟩⟩,
      Real.volume_Icc]
  have hp : (ProbabilityTheory.bernoulliMeasure true false p) {true} = ENNReal.ofReal (p : ℝ) := by
    simp [unitInterval.toNNReal, ENNReal.ofReal, Real.toNNReal_of_nonneg p.2.1]; rfl
  change _ * g10 p (f43 x y) = _
  rw [f43, g10, Measure.prod_prod, Measure.prod_prod, hx, hy, hp]
  change (ENNReal.ofReal (1-(p : ℝ)*x*y))⁻¹ *
    (ENNReal.ofReal (p : ℝ) * (ENNReal.ofReal (x : ℝ) * ENNReal.ofReal (1-(y : ℝ)))) = _
  rw [← mul_assoc (ENNReal.ofReal (p : ℝ)), ← ENNReal.ofReal_mul p.2.1,
    ← ENNReal.ofReal_mul (mul_nonneg p.2.1 x.2.1), mul_comm, ← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos h]
lemma c61 (p x y : unitInterval)
    (h : 0 < 1 - (p : ℝ) * (x : ℝ) * (y : ℝ)) :
    (p : ℝ)*x*(1-y) ≤ (p : ℝ)*x*(1-y)/(1-(p : ℝ)*x*y) ∧
     (p : ℝ)*x*(1-y)/(1-(p : ℝ)*x*y) ≤ (p : ℝ)*x := by
  have ha : 0 ≤ (p : ℝ)*x := mul_nonneg p.2.1 x.2.1
  have ha₁ : (p : ℝ)*x ≤ 1 := (mul_le_of_le_one_right p.2.1 x.2.2).trans p.2.2
  have hb : 0 ≤ (1-(y : ℝ)) := sub_nonneg.mpr y.2.2
  refine ⟨(le_div_iff₀ h).mpr ?_, (div_le_iff₀ h).mpr ?_⟩
  · have hr : 1-(p : ℝ)*x*y ≤ 1 := by nlinarith [mul_nonneg ha y.2.1]
    exact mul_le_of_le_one_right (mul_nonneg ha hb) hr
  · have hr : 1-(y : ℝ) ≤ 1-(p : ℝ)*x*y := by nlinarith [mul_le_mul_of_nonneg_right ha₁ y.2.1]
    exact mul_le_mul_of_nonneg_left hr ha
noncomputable def g12 {ι : Type*} [Fintype ι] (p : unitInterval) :
    Measure (ι → Bool) :=
  Measure.pi fun _ => ProbabilityTheory.bernoulliMeasure true false p
def e26 {ι : Type*} (s : Finset ι) : Set (ι → Bool) :=
  {x | ∀ e ∈ s, x e = true}
lemma a44 {ι : Type*} (s : Finset ι) :
    MeasurableSet (e26 s) := by
  rw [show e26 s = ⋂ e ∈ s, (fun x : ι → Bool => x e) ⁻¹' {true} by
    ext x; simp [e26]]
  exact MeasurableSet.biInter s.finite_toSet.countable fun e _ =>
    measurable_pi_apply e (measurableSet_singleton _)
lemma b98 {ι : Type*} [Fintype ι] (p : unitInterval) (s : Finset ι) :
    g12 p (e26 s) = ENNReal.ofReal (p : ℝ) ^ s.card := by
  classical
  rw [show e26 s = Set.univ.pi (fun e => if e ∈ s then {true} else Set.univ) by
    ext x; simp only [e26, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
      forall_const]; constructor
    · intro hx e
      by_cases he : e ∈ s <;> simp [he, hx]
    · intro hx e he
      simpa [he] using hx e]
  unfold g12
  rw [Measure.pi_pi]
  calc
    _ = ∏ e, if e ∈ s then ENNReal.ofReal (p : ℝ) else 1 := by
      apply Finset.prod_congr rfl
      intro e _
      by_cases he : e ∈ s
      · simp [he, ENNReal.ofReal,
          unitInterval.toNNReal, Real.toNNReal_of_nonneg p.2.1]; rfl
      · simp [he]
    _ = _ := by rw [Finset.prod_ite_mem_eq]; simp
noncomputable def f72 {ι : Type*} [Fintype ι] (p : unitInterval) (root : ι) :
    Measure (ι → Bool) :=
  ProbabilityTheory.cond (g12 p) (e26 {root})
lemma c86 {ι : Type*} [Fintype ι] (p : unitInterval)
    (hp : 0 < (p : ℝ)) (root : ι) : IsProbabilityMeasure (f72 p root) := by
  have : IsProbabilityMeasure (g12 p : Measure (ι → Bool)) := by
    unfold g12; infer_instance
  apply ProbabilityTheory.cond_isProbabilityMeasure
  rw [b98, Finset.card_singleton, pow_one]
  exact (ENNReal.ofReal_pos.mpr hp).ne'
lemma c3 {ι : Type*} (policy : List (ι × Bool) → Option ι)
    (h : List (ι × Bool)) : MeasurableSet (f11 policy h) := by
  classical
  by_cases hlegal : ∀ k (hk : k < h.length), policy (h.take k) = some (h[k].1)
  · rw [show f11 policy h = ⋂ e ∈ h.toFinset, (fun x : ι → Bool => x e.1) ⁻¹' {e.2} by
      ext x
      simp [f11]
      exact fun _ => hlegal]
    exact MeasurableSet.biInter h.toFinset.finite_toSet.countable fun e _ =>
      measurable_pi_apply e.1 (measurableSet_singleton _)
  · simp [f11, hlegal]
lemma d92 {ι : Type*} [Fintype ι] (p : unitInterval) (root : ι)
    (policy : List (ι × Bool) → Option ι) (h : List (ι × Bool)) (hroot : (root, true) ∈ h) :
    ProbabilityTheory.cond (f72 p root) (f11 policy h) =
      ProbabilityTheory.cond (g12 p) (f11 policy h) := by
  have hsub : f11 policy h ⊆ e26 {root} := by
    intro x hx
    simpa [e26] using hx.2 _ hroot
  have : IsProbabilityMeasure (g12 p : Measure (ι → Bool)) := by
    unfold g12; infer_instance
  rw [f72, ProbabilityTheory.cond_cond_eq_cond_inter
    (a44 _) (c3 _ _) _,
    Set.inter_eq_right.mpr hsub]
lemma d64 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : unitInterval) (hp : 0 < (p : ℝ)) (root e : ι) (policy : List (ι × Bool) → Option ι)
    (h : List (ι × Bool)) (hroot : (root, true) ∈ h) (he : e ∉ h.map Prod.fst) :
    f72 p root (f11 policy h ∩ e26 {e}) =
      f72 p root (f11 policy h) * ENNReal.ofReal (p : ℝ) := by
  classical
  let H := f11 policy h
  let μ := f72 p root
  by_cases h0 : μ H = 0
  · change μ (H ∩ _) = μ H * _
    rw [h0, zero_mul]
    exact measure_mono_null Set.inter_subset_left h0
  · have hu : g12 p H ≠ 0 := by
      intro hz
      apply h0
      unfold μ f72
      rw [ ProbabilityTheory.cond_apply (a44 _)]
      rw [measure_mono_null Set.inter_subset_right hz, mul_zero]
    have hμ : IsProbabilityMeasure (g12 p : Measure (ι → Bool)) := by
      unfold g12; infer_instance
    have : IsProbabilityMeasure μ := c86 p hp root
    have hfin : μ H ≠ ⊤ := measure_ne_top _ _
    have hmap := e68 (fun _ : ι => ProbabilityTheory.bernoulliMeasure true false p)
      policy h hu
    let E : Set ({i // i ∉ h.map Prod.fst} → Bool) := e26 {⟨e, he⟩}
    have hE : MeasurableSet E := a44 _
    have hg : Measurable (fun x : ι → Bool => fun i : {i // i ∉ h.map Prod.fst} => x i.val) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply _
    have hprob := congrArg (fun ν : Measure ({i // i ∉ h.map Prod.fst} → Bool) => ν E) hmap
    rw [Measure.map_apply hg hE] at hprob
    rw [show (fun (x : ι → Bool) (i : {i // i ∉ h.map Prod.fst}) => x i.val) ⁻¹' E =
        e26 {e} by ext x; simp [E, e26]] at hprob
    change ProbabilityTheory.cond (g12 p) H (e26 {e}) =
      g12 p E at hprob
    rw [b98, Finset.card_singleton, pow_one, ← d92 p root policy h hroot] at hprob
    rw [← ProbabilityTheory.cond_mul_eq_inter' (c3 policy h) hfin,
      hprob, mul_comm]
def f74 (side : Bool) (k : ℕ) : Bool :=
  if k % 2 = 0 then side else !side
def d75 {n : ℕ} (men women : Finset (Fin n))
    (h : List ((Fin n × Fin n) × Bool)) : Finset (Fin n × Fin n) :=
  (men ×ˢ women).filter fun e => e ∉ h.map Prod.fst
lemma b27 {n K : ℕ} {men women : Finset (Fin n)}
    (hm : men.card ≤ K) (hw : women.card ≤ K) (h : List ((Fin n × Fin n) × Bool)) :
    (d75 men women h).card ≤ K ^ 2 := by
  have hcard := Finset.card_filter_le (men ×ˢ women) (fun e => e ∉ h.map Prod.fst)
  rw [Finset.card_product] at hcard
  exact hcard.trans (by simpa [pow_two] using Nat.mul_le_mul hm hw)
def d58 (N : List ℕ → ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | j + 1 => (Finset.range (N [])).biUnion fun i =>
      (d58 (fun s => N (i :: s)) j).map ⟨List.cons i, by simp [Function.Injective]⟩
lemma b99 {N : List ℕ → ℕ} {i j : ℕ} {s : List ℕ} :
    i :: s ∈ d58 N (j+1) ↔
      i < N [] ∧ s ∈ d58 (fun t => N (i :: t)) j := by
  simp only [d58, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a, ha, s', hs', h⟩; cases h; exact ⟨ha, hs'⟩
  · rintro ⟨hi, hs⟩; exact ⟨i, hi, s, hs, rfl⟩
lemma a98 {N : List ℕ → ℕ} {j : ℕ} {s : List ℕ}
    (hs : s ∈ d58 N j) : s.length = j := by
  induction j generalizing N s with
  | zero => simpa [d58] using hs
  | succ j ih =>
    cases s with
    | nil => simp [d58, Finset.mem_biUnion] at hs
    | cons i s => simpa using ih (b99.mp hs).2
lemma e48 {ι κ A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] :
    MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ => A))
      (Measure.infinitePi fun _ : ι ⊕ κ => μ)
      ((Measure.infinitePi fun _ : ι => μ).prod (Measure.infinitePi fun _ : κ => μ)) := by
  classical
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ => A)
  refine ⟨e.measurable, ?_⟩
  apply (MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq e).2
  symm
  apply Measure.eq_infinitePi
  intro s t ht
  have hpre : e.symm ⁻¹' Set.pi (↑s) t =
      Set.pi (↑s.toLeft) (fun i => t (.inl i)) ×ˢ Set.pi (↑s.toRight) (fun i => t (.inr i)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe,
      Finset.mem_toLeft, Finset.mem_toRight]
    constructor
    · intro h
      exact ⟨fun i hi => h _ hi, fun i hi => h _ hi⟩
    · rintro ⟨h, g⟩ (i | i) hi
      · exact h i hi
      · exact g i hi
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.pi s.finite_toSet.countable (fun i _ => ht i)), hpre,
    Measure.prod_prod, Measure.infinitePi_pi _ (fun _ _ => ht _),
    Measure.infinitePi_pi _ (fun _ _ => ht _)]
  conv_rhs => rw [← s.toLeft_disjSum_toRight, Finset.prod_disjSum]
def f60 (N : List ℕ → ℕ) (k : ℕ) : Finset (List ℕ) :=
  (Finset.range (k+1)).biUnion (d58 N)
lemma d96 {N : List ℕ → ℕ} {k : ℕ} {s : List ℕ} :
    s ∈ f60 N k ↔ s.length ≤ k ∧ s ∈ d58 N s.length := by
  constructor
  · intro hs
    obtain ⟨j, hj, hs⟩ := Finset.mem_biUnion.mp hs
    have he := a98 hs
    exact ⟨he ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), he ▸ hs⟩
  · rintro ⟨hs, hm⟩
    exact Finset.mem_biUnion.mpr ⟨s.length, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hs), hm⟩
lemma c98 {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι]
    (p : unitInterval) (hp : 0 < (p : ℝ)) (root : ι)
    (policy : List (ι × Bool) → Option ι) (h : List (ι × Bool)) (hroot : (root, true) ∈ h)
    (e : J ↪ {v // v ∉ h.map Prod.fst}) (j : ℕ) :
    f72 p root (f11 policy h ∩
        {x | ({i : J | x (e i).val = true} : Set J).ncard = j}) =
      f72 p root (f11 policy h) *
        ProbabilityTheory.binomial (Fintype.card J) p {j} := by
  classical
  let μ := f72 p root
  let A := f11 policy h
  let X (x : ι → Bool) := ({i : J | x (e i).val = true} : Set J).ncard
  let E : Set (ι → Bool) := X ⁻¹' {j}
  have hX : Measurable X := Measurable.of_discrete
  change μ (A ∩ E) = μ A * _
  by_cases hz : μ A = 0
  · rw [hz, zero_mul]
    exact measure_mono_null Set.inter_subset_left hz
  · have hpos : g12 p A ≠ 0 := by
      intro hzero
      apply hz
      unfold μ f72
      rw [ProbabilityTheory.cond_apply (a44 _),
        measure_mono_null Set.inter_subset_right hzero, mul_zero]
    have : IsProbabilityMeasure μ := c86 p hp root
    have hmap := d30 p policy h hpos e
    change (ProbabilityTheory.cond (g12 p) A).map X = _ at hmap
    have hE := congrArg (fun ν : Measure ℕ => ν {j}) hmap
    rw [Measure.map_apply hX (measurableSet_singleton _),
      ← d92 p root policy h hroot] at hE
    rw [← ProbabilityTheory.cond_mul_eq_inter' (c3 policy h)
      (measure_ne_top μ A), hE, mul_comm]
structure f96 (n : ℕ) where
  side : Bool
  label : Fin n
  depth : ℕ
structure f51 (n : ℕ) where
  queue : List (f96 n)
  seen : Bool → Finset (Fin n)
  done : Bool → Finset (Fin n)
  count : List ℕ
  history : List ((Fin n × Fin n) × Bool)
def f71 {n : ℕ} (root : Fin n × Fin n) : f51 n where
  queue := [⟨true, root.1, 0⟩, ⟨false, root.2, 0⟩]
  seen b := if b then {root.1} else {root.2}
  done _ := ∅
  count := []
  history := [(root, true)]
def g6 {n : ℕ} (v : f96 n) (name : Fin n) : Fin n × Fin n :=
  if v.side then (v.label, name) else (name, v.label)
def f31 {n : ℕ} (s : f51 n) (v : f96 n) : Finset (Fin n) :=
  Finset.univ \ s.seen (!v.side)
def f55 {n : ℕ} (s : f51 n) (v : f96 n)
    (x : (Fin n × Fin n) → Bool) : Finset (Fin n) :=
  (f31 s v).filter fun name => x (g6 v name) = true
def f66 {n : ℕ} (s : f51 n) (v : f96 n)
    (children : Finset (Fin n)) : List ((Fin n × Fin n) × Bool) :=
  ((f31 s v).sort (· ≤ ·)).map fun i => (g6 v i, decide (i ∈ children))
def f75 {n : ℕ} (s : f51 n) (v : f96 n)
    (tail : List (f96 n)) (children : Finset (Fin n)) : f51 n where
  queue := tail ++ (children.sort (· ≤ ·)).map (fun i => ⟨!v.side, i, v.depth+1⟩)
  seen b := if b = v.side then s.seen b else s.seen b ∪ children
  done b := if b = v.side then insert v.label (s.done b) else s.done b
  count := s.count ++ [children.card]
  history := s.history ++ f66 s v children
def f78 {n : ℕ} (k K : ℕ) (x : (Fin n × Fin n) → Bool) :
    ℕ → f51 n → Option (f51 n)
  | 0, s => if (s.seen true).card + (s.seen false).card ≤ K then some s else none
  | j+1, s =>
    if (s.seen true).card + (s.seen false).card ≤ K then
      match s.queue with
      | [] => some s
      | v :: tail =>
        if v.depth < k then
          f78 k K x j (f75 s v tail (f55 s v x))
        else some s
    else none
lemma d43 {n : ℕ} (v : f96 n) :
    Function.Injective (g6 v) := by
  intro a b h
  unfold g6 at h
  split at h
  · exact (Prod.mk.inj h).2
  · exact (Prod.mk.inj h).1
lemma c46 {n : ℕ} {s : f51 n} {v : f96 n}
    {history : List ((Fin n × Fin n) × Bool)} {root : Fin n × Fin n}
    (hroot : root.1 ∈ s.seen true ∧ root.2 ∈ s.seen false)
    (hdone : ∀ b, s.done b ⊆ s.seen b)
    (hv : v.label ∉ s.done v.side)
    (hseen : ∀ e ∈ history.map Prod.fst,
      e = root ∨ e.1 ∈ s.done true ∨ e.2 ∈ s.done false)
    (i : f31 s v) :
    g6 v i.val ∉ history.map Prod.fst := by
  intro he
  have hnew := (Finset.mem_sdiff.mp i.property).2
  rcases v with ⟨side, label, depth⟩
  cases side <;> simp only [g6, Bool.false_eq_true, ↓reduceIte] at he
  · have h := hseen _ he
    simp only at hv hnew
    rcases h with h | h | h
    · have hi : i.val = root.1 := congrArg Prod.fst h
      exact hnew (hi.symm ▸ hroot.1)
    · exact hnew (hdone _ h)
    · exact hv h
  · have h := hseen _ he
    simp only at hv hnew
    rcases h with h | h | h
    · have hi : i.val = root.2 := congrArg Prod.snd h
      exact hnew (hi.symm ▸ hroot.2)
    · exact hv h
    · exact hnew (hdone _ h)
lemma d24 {n : ℕ} (p : unitInterval) (hp : 0 < (p : ℝ))
    (root : Fin n × Fin n) (policy : List ((Fin n × Fin n) × Bool) → Option (Fin n × Fin n))
    (s : f51 n) (v : f96 n) (history : List ((Fin n × Fin n) × Bool))
    (hroot : root.1 ∈ s.seen true ∧ root.2 ∈ s.seen false)
    (hroot' : (root, true) ∈ history)
    (hdone : ∀ b, s.done b ⊆ s.seen b)
    (hv : v.label ∉ s.done v.side)
    (hseen : ∀ e ∈ history.map Prod.fst, e = root ∨ e.1 ∈ s.done true ∨ e.2 ∈ s.done false)
    (j : ℕ) :
    f72 p root (f11 policy history ∩ {x | (f55 s v x).card = j}) =
      f72 p root (f11 policy history) *
        ProbabilityTheory.binomial (f31 s v).card p {j} := by
  classical
  let J := ↥(f31 s v)
  let e : J ↪ {e // e ∉ history.map Prod.fst} :=
    ⟨fun i => ⟨g6 v i.val, c46 hroot hdone hv hseen i⟩,
      fun i k h => Subtype.ext (d43 v (congrArg Subtype.val h))⟩
  have hm := c98 p hp root policy history hroot' e j
  rw [Fintype.card_coe] at hm
  have he : {x | (f55 s v x).card = j} =
      {x | ({i : J | x (e i).val = true} : Set J).ncard = j} := by
    ext x
    change (f55 s v x).card = j ↔ ({i : J | x (e i).val = true} : Set J).ncard = j
    have hset : (f55 s v x) =
        ((Finset.univ : Finset J).filter fun i => x (e i).val = true).map
          ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext i
      simp only [f55, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hi, hx⟩
        exact ⟨⟨i, hi⟩, hx, rfl⟩
      · rintro ⟨⟨i', hi⟩, hx, rfl⟩
        exact ⟨hi, hx⟩
    have hs : (↑((Finset.univ : Finset J).filter fun i => x (e i).val = true) : Set J) =
        {i : J | x (e i).val = true} := by ext i; simp
    rw [hset, Finset.card_map, ← hs, Set.ncard_coe_finset]
  rw [he]
  exact hm
lemma d9 {Ω τ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Finset τ) (H E : τ → Set Ω) (a : ENNReal)
    (hH : ∀ t ∈ T, MeasurableSet (H t)) (hE : ∀ t ∈ T, MeasurableSet (E t))
    (hdis : (↑T : Set τ).PairwiseDisjoint H)
    (hmass : ∀ t ∈ T, μ (H t ∩ E t) = μ (H t) * a) :
    μ (⋃ t ∈ T, H t ∩ E t) = μ (⋃ t ∈ T, H t) * a := by
  have hd' : (↑T : Set τ).PairwiseDisjoint (fun t => H t ∩ E t) := by
    intro x hx y hy hxy
    exact (hdis hx hy hxy).mono Set.inter_subset_left Set.inter_subset_left
  rw [measure_biUnion_finset hd' (fun t ht => (hH t ht).inter (hE t ht)),
    measure_biUnion_finset hdis hH, Finset.sum_mul]
  exact Finset.sum_congr rfl hmass
lemma e53 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : ℕ → Set Ω) (w : ℕ → ENNReal) {l : ℕ}
    (h₀ : μ (E 0) = 1) (hstep : ∀ i < l, μ (E (i+1)) = μ (E i) * w i) :
    μ (E l) = ∏ i ∈ Finset.range l, w i := by
  induction l with
  | zero => simpa using h₀
  | succ l ih =>
    rw [hstep l (Nat.lt_succ_self l), Finset.prod_range_succ,
      ih (fun i hi => hstep i (hi.trans (Nat.lt_succ_self l)))]
lemma c26 {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (S C : ∀ n, Set (Ω n)) (e : ℕ → ENNReal)
    (q : ENNReal) (hC : ∀ n, MeasurableSet (C n)) (hε : ∀ᶠ n in atTop, μ n (C n) ≤ e n)
    (he : Tendsto e atTop (𝓝 0)) (hS : Tendsto (fun n => μ n (S n)) atTop (𝓝 q)) :
    Tendsto (fun n => μ n (S n \ C n)) atTop (𝓝 q) := by
  have hbot : Tendsto (fun n => μ n (S n) - e n) atTop (𝓝 q) := by
    simpa using ENNReal.Tendsto.sub hS he (Or.inr ENNReal.zero_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbot hS ?_ ?_
  · filter_upwards [hε] with n hn
    apply tsub_le_iff_right.mpr
    calc
      _ = μ n (S n \ C n) + μ n (S n ∩ C n) := (measure_sdiff_add_inter (S n) (hC n)).symm
      _ ≤ μ n (S n \ C n) + e n := add_le_add_right ((measure_mono Set.inter_subset_right).trans hn) _
  · exact .of_forall fun n => measure_mono Set.sdiff_subset
def f53 {ι : Type*} (h : List (ι × Bool)) : Set (ι → Bool) :=
  {x | ∀ e ∈ h, x e.1 = e.2}
lemma d3 {ι : Type*} (h : List (ι × Bool)) :
    f53 h =
      f11 (fun g => (h[g.length]?).map Prod.fst) h := by
  ext x
  have hlegal (k : ℕ) (hk : k < h.length) :
      (h[(h.take k).length]?).map Prod.fst = some (h[k].1) := by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk), List.getElem?_eq_getElem hk]
    rfl
  exact ⟨fun hx => ⟨hlegal, hx⟩, fun hx => hx.2⟩
lemma e67 {n : ℕ} (s : f51 n) (v : f96 n)
    (x : (Fin n × Fin n) → Bool) :
    f66 s v (f55 s v x) =
      ((f31 s v).sort (· ≤ ·)).map fun i => (g6 v i, x (g6 v i)) := by
  apply List.map_congr_left
  intro i hi
  have hm : i ∈ f31 s v := by simpa using hi
  simp [f55, hm]
lemma e50 {n : ℕ} (s : f51 n) (v : f96 n)
    (x : (Fin n × Fin n) → Bool) :
    x ∈ f53 (f66 s v (f55 s v x)) := by
  rw [e67]
  intro e he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  rfl
lemma d65 {n : ℕ} (s : f51 n) (v : f96 n)
    (x y : (Fin n × Fin n) → Bool)
    (h : y ∈ f53 (f66 s v (f55 s v x))) :
    f55 s v y = f55 s v x := by
  rw [e67] at h
  ext i
  by_cases hi : i ∈ f31 s v
  · have he := h (g6 v i, x (g6 v i))
      (List.mem_map.mpr ⟨i, by simpa using hi, rfl⟩)
    simp [f55, he]
  · simp [f55, hi]
lemma c91 {n k K fuel : ℕ} {s t : f51 n} {x : (Fin n × Fin n) → Bool}
    (h : f78 k K x fuel s = some t) : s.history <+: t.history := by
  induction fuel generalizing s with
  | zero =>
    simp only [f78] at h
    split at h
    · cases h
      exact List.prefix_refl _
    · contradiction
  | succ fuel ih =>
    simp only [f78] at h
    split at h
    · split at h
      · cases h
        exact List.prefix_refl _
      · split at h
        · exact (List.prefix_append _ _).trans (ih h)
        · cases h
          exact List.prefix_refl _
    · contradiction
lemma c53 {n k K fuel : ℕ} {s t : f51 n}
    {x y : (Fin n × Fin n) → Bool} (h : f78 k K x fuel s = some t)
    (hy : y ∈ f53 t.history) : f78 k K y fuel s = some t := by
  induction fuel generalizing s with
  | zero => simpa only [f78] using h
  | succ fuel ih =>
    simp only [f78] at h ⊢
    split at h
    next hc =>
      simp only [hc, ↓reduceIte]
      split at h
      next hq => simpa only [hq] using h
      next v tail _hq =>
        split at h
        next hd =>
          have hs := (c91 h).subset
          have hrecord : y ∈ f53 (f66 s v (f55 s v x)) :=
            fun e he => hy e (hs (List.mem_append_right _ he))
          rw [if_pos hd, d65 s v x y hrecord]
          exact ih h
        next hd => simpa only [hd, ↓reduceIte] using h
    next hc => contradiction
lemma b13 {n k K fuel : ℕ} {s t : f51 n}
    {x : (Fin n × Fin n) → Bool} (h : f78 k K x fuel s = some t)
    (hx : x ∈ f53 s.history) : x ∈ f53 t.history := by
  induction fuel generalizing s with
  | zero =>
    simp only [f78] at h
    split at h
    · cases h
      exact hx
    · contradiction
  | succ fuel ih =>
    simp only [f78] at h
    split at h
    · split at h
      · cases h
        exact hx
      · split at h
        · apply ih h
          intro e he
          exact (List.mem_append.mp he).elim (hx e) (e50 _ _ _ e)
        · cases h
          exact hx
    · contradiction
lemma b5 {n : ℕ} (r : Fin n × Fin n)
    (x : (Fin n × Fin n) → Bool) :
    x ∈ f53 (f71 r).history ↔ x r = true := by
  simp [f71, f53]
lemma d77 {n k K fuel : ℕ} (r : Fin n × Fin n) {t : f51 n}
    {x : (Fin n × Fin n) → Bool}
    (h : f78 k K x fuel (f71 r) = some t) :
    {y | y r = true ∧ f78 k K y fuel (f71 r) = some t} =
      f53 t.history := by
  ext y
  constructor
  · rintro ⟨hy, hys⟩
    exact b13 hys ((b5 r y).mpr hy)
  · intro hy
    have hr : (r, true) ∈ t.history := (c91 h).subset (by simp [f71])
    exact ⟨hy _ hr, c53 h hy⟩
def f27 {n : ℕ} (q : List (f96 n)) : List (Bool × ℕ) :=
  q.map fun v => (v.side, v.depth)
lemma b78 {n : ℕ} (s : f51 n) (v : f96 n)
    (tail : List (f96 n)) (children : Finset (Fin n)) :
    f27 (f75 s v tail children).queue =
      f27 tail ++ List.replicate children.card (!v.side, v.depth+1) := by
  simp [f27, f75, Function.comp_def]
lemma d99 {n : ℕ} (s : f51 n) (v : f96 n)
    (tail : List (f96 n)) (children : Finset (Fin n)) (b : Bool) :
    s.seen b ⊆ (f75 s v tail children).seen b := by
  by_cases h : b = v.side
  · simp [f75, h]
  · exact fun _ hm => by simp [f75, h, hm]
lemma c13 {n : ℕ} (s : f51 n) (v : f96 n)
    (tail : List (f96 n)) (children : Finset (Fin n))
    (hchildren : children ⊆ f31 s v) (b : Bool) :
    ((f75 s v tail children).seen b).card =
      (s.seen b).card + if b = v.side then 0 else children.card := by
  by_cases h : b = v.side
  · simp [f75, h]
  · have hb : b = !v.side := by cases hv : v.side <;> cases b <;> simp_all
    have hd : Disjoint (s.seen b) children := by
      apply Finset.disjoint_left.mpr
      intro i hi hc
      exact (Finset.mem_sdiff.mp (hchildren hc)).2 (hb ▸ hi)
    simpa [f75, h] using Finset.card_union_of_disjoint hd
def f9 {n : ℕ} (r : Fin n × Fin n) (s : f51 n) : Prop :=
  r.1 ∈ s.seen true ∧ r.2 ∈ s.seen false ∧
    (∀ b, s.done b ⊆ s.seen b) ∧
    (∀ e ∈ s.history.map Prod.fst, e = r ∨ e.1 ∈ s.done true ∨ e.2 ∈ s.done false) ∧
    (s.queue.map fun v => (v.side, v.label)).Nodup ∧
    ∀ v ∈ s.queue, v.label ∈ s.seen v.side ∧ v.label ∉ s.done v.side
lemma e62 {n : ℕ} (r : Fin n × Fin n) :
    f9 r (f71 r) := by
  simp [f9, f71]
lemma e87 {n : ℕ} (r : Fin n × Fin n) {s : f51 n}
    {v : f96 n} {tail : List (f96 n)} {children : Finset (Fin n)}
    (hs : f9 r s) (hq : s.queue = v :: tail)
    (hchildren : children ⊆ f31 s v) :
    f9 r (f75 s v tail children) := by
  classical
  obtain ⟨hrm, hrw, hd, he, hnodup, hv⟩ := hs
  rw [hq, List.map_cons, List.nodup_cons] at hnodup
  have hv₀ := hv v (hq ▸ List.mem_cons_self)
  let t := f75 s v tail children
  have hdone (b : Bool) : s.done b ⊆ t.done b := by
    intro i hi
    by_cases hb : b = v.side
    · subst b
      change i ∈ (if v.side = v.side then insert v.label (s.done v.side) else s.done v.side)
      exact if_pos rfl ▸ Finset.mem_insert_of_mem hi
    · change i ∈ (if b = v.side then insert v.label (s.done b) else s.done b)
      rw [if_neg hb]
      exact hi
  have hnew (i : Fin n) (hi : i ∈ children) : i ∉ s.seen (!v.side) :=
    (Finset.mem_sdiff.mp (hchildren hi)).2
  refine ⟨d99 _ _ _ _ _ hrm, d99 _ _ _ _ _ hrw, ?_, ?_, ?_, ?_⟩
  · intro b i hi
    by_cases hb : b = v.side
    · subst b
      simp only [f75, ↓reduceIte, Finset.mem_insert] at hi
      exact d99 _ _ _ _ _ (hi.elim (· ▸ hv₀.1) (fun h => hd _ h))
    · simp only [f75, hb, ↓reduceIte] at hi
      exact d99 _ _ _ _ _ (hd _ hi)
  · intro e hm
    simp only [f75, List.map_append, List.mem_append] at hm
    rcases hm with hm | hm
    · rcases he e hm with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (hdone _ h))
      · exact Or.inr (Or.inr (hdone _ h))
    · obtain ⟨⟨e', b'⟩, hobs, rfl⟩ := List.mem_map.mp hm
      unfold f66 at hobs
      obtain ⟨i, _, hr⟩ := List.mem_map.mp hobs
      have h' : g6 v i = e' := congrArg Prod.fst hr
      subst e'
      cases hb : v.side
      · exact Or.inr (Or.inr (by simp [f75, g6, hb]))
      · exact Or.inr (Or.inl (by simp [f75, g6, hb]))
  · simp only [f75, List.map_append, List.map_map, Function.comp_def]
    apply hnodup.2.append
    · exact (Finset.sort_nodup _ _).map (fun _ _ h => (Prod.mk.inj h).2)
    · intro z hzt hzc
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hzt
      obtain ⟨i, hi, hwi⟩ := List.mem_map.mp hzc
      have hm := hv w (hq ▸ List.mem_cons_of_mem _ hw)
      have hp := Prod.mk.inj hwi
      exact hnew i (by simpa using hi) (hp.2 ▸ hp.1 ▸ hm.1)
  · intro w hw
    simp only [f75, List.mem_append, List.mem_map] at hw
    rcases hw with hw | ⟨i, hi, rfl⟩
    · have hp := hv w (hq ▸ List.mem_cons_of_mem _ hw)
      refine ⟨d99 _ _ _ _ _ hp.1, ?_⟩
      change w.label ∉ t.done w.side
      by_cases hb : w.side = v.side
      · simp only [t, f75, hb, ↓reduceIte, Finset.mem_insert, not_or]
        refine ⟨fun hlabel => hnodup.1 (List.mem_map.mpr ⟨w, hw, ?_⟩), hb ▸ hp.2⟩
        exact Prod.ext hb hlabel
      · simp [t, f75, hb, hp.2]
    · have hi' : i ∈ children := by simpa using hi
      have hb : (!v.side) ≠ v.side := by cases v.side <;> decide
      refine ⟨by simp [f75, hi'], ?_⟩
      change i ∉ (if (!v.side) = v.side then insert v.label (s.done (!v.side)) else s.done (!v.side))
      rw [if_neg hb]
      exact fun h => hnew i hi' (hd _ h)
lemma e66 {n k K fuel : ℕ} {s t : f51 n}
    {r : Fin n × Fin n} {x : (Fin n × Fin n) → Bool}
    (h : f78 k K x fuel s = some t) (hs : f9 r s) :
    f9 r t := by
  induction fuel generalizing s with
  | zero =>
    simp only [f78] at h
    split at h
    · cases h
      exact hs
    · contradiction
  | succ fuel ih =>
    simp only [f78] at h
    split at h
    · split at h
      · cases h
        exact hs
      · next v tail hq =>
        split at h
        · exact ih h (e87 r hs hq (Finset.filter_subset _ _))
        · cases h
          exact hs
    · contradiction
lemma b17 {n : ℕ} (s : f51 n)
    {e : Fin n × Fin n} (he : e ∈ d75 (s.seen true) (s.seen false) s.history) :
    e ∉ s.history.map Prod.fst :=
  (Finset.mem_filter.mp he).2
lemma e45 {n k K fuel : ℕ} {s t : f51 n}
    {x : (Fin n × Fin n) → Bool}
    (h : f78 k K x fuel s = some t) :
    (t.seen true).card + (t.seen false).card ≤ K := by
  induction fuel generalizing s with
  | zero =>
    simp only [f78] at h
    split at h
    · next hc => cases h; exact hc
    · contradiction
  | succ fuel ih =>
    simp only [f78] at h
    split at h
    · next hc =>
      split at h
      · cases h
        exact hc
      · split at h
        · exact ih h
        · cases h
          exact hc
    · contradiction
lemma b92 {n : ℕ} (k K fuel : ℕ) (x : (Fin n × Fin n) → Bool)
    (s : f51 n) :
    f78 k K x (fuel+1) s =
      (f78 k K x fuel s).bind (f78 k K x 1) := by
  induction fuel generalizing s with
  | zero =>
    by_cases hK : (s.seen true).card + (s.seen false).card ≤ K
    · simp [f78, hK]
    · simp [f78, hK]
  | succ fuel ih =>
    by_cases hK : (s.seen true).card + (s.seen false).card ≤ K
    · cases hq : s.queue with
      | nil => simp [f78, hK, hq]
      | cons v tail =>
        by_cases hk : v.depth < k
        · simpa only [f78, hK, ↓reduceIte, hq, hk] using
            ih (f75 s v tail (f55 s v x))
        · simp [f78, hK, hq, hk]
    · simp [f78, hK]
lemma d22 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : unitInterval) (hp : 0 < (p : ℝ)) (r e : ι) (h : List (ι × Bool))
    (hr : (r, true) ∈ h) (he : e ∉ h.map Prod.fst) :
    f72 p r (f53 h ∩ e26 {e}) =
      f72 p r (f53 h) * ENNReal.ofReal (p : ℝ) := by
  rw [d3]
  exact d64 p hp r e _ h hr he
def f34 {n : ℕ} (r : Fin n × Fin n) (k K fuel : ℕ) :
    Set ((Fin n × Fin n) → Bool) :=
  {x | x r = true ∧ ∃ t, f78 k K x fuel (f71 r) = some t ∧
    ∃ e ∈ d75 (t.seen true) (t.seen false) t.history, x e = true}
lemma b67 {n : ℕ} (p : unitInterval) (hp : 0 < (p : ℝ))
    (r : Fin n × Fin n) (k K fuel : ℕ) {t : f51 n}
    {x : (Fin n × Fin n) → Bool} (h : f78 k K x fuel (f71 r) = some t) :
    f72 p r ({y | y r = true ∧ f78 k K y fuel (f71 r) = some t} ∩
       (⋃ e ∈ d75 (t.seen true) (t.seen false) t.history, e26 {e})) ≤
      (K : ENNReal)^2 * ENNReal.ofReal (p : ℝ) * f72 p r (f53 t.history) := by
  classical
  rw [d77 r h]
  let μ := f72 p r
  let H := f53 t.history
  let T := d75 (t.seen true) (t.seen false) t.history
  have hr : (r, true) ∈ t.history := (c91 h).subset (by simp [f71])
  have hs : H ∩ (⋃ e ∈ T, e26 {e}) = ⋃ e ∈ T, H ∩ e26 {e} := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    exact ⟨fun ⟨hy, e, he, hx⟩ => ⟨e, he, hy, hx⟩, fun ⟨e, he, hy, hx⟩ => ⟨hy, e, he, hx⟩⟩
  have hcard := e45 h
  have hK : T.card ≤ K ^ 2 := b27 (by omega) (by omega) t.history
  change μ (H ∩ (⋃ e ∈ T, e26 {e})) ≤ _
  rw [hs]
  calc
    _ ≤ ∑ e ∈ T, μ (H ∩ e26 {e}) := measure_biUnion_finset_le _ _
    _ = ∑ _e ∈ T, μ H * ENNReal.ofReal (p : ℝ) := by
      exact Finset.sum_congr rfl fun e he =>
        d22 p hp r e t.history hr (b17 t he)
    _ = (T.card : ENNReal) * ENNReal.ofReal (p : ℝ) * μ H := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ac_rfl
    _ ≤ _ := by gcongr; exact_mod_cast hK
def f3 {n : ℕ} (r : Fin n × Fin n) (k K l : ℕ) (s : f51 n) :
    Set ((Fin n × Fin n) → Bool) :=
  {x | x r = true ∧ f78 k K x l (f71 r) = some s}
lemma c67 {n : ℕ} (r : Fin n × Fin n) (k K l : ℕ) :
    {s | (f3 r k K l s).Nonempty}.Finite := by
  have hr := Set.finite_range (fun x : (Fin n × Fin n) → Bool =>
    f78 k K x l (f71 r))
  have hs : Function.Injective (some : f51 n → _) := fun _ _ h => Option.some.inj h
  exact (hr.preimage hs.injOn).subset (by rintro s ⟨x, hr, hx⟩; exact ⟨x, hx⟩)
noncomputable def g0 {n : ℕ} (r : Fin n × Fin n) (k K l : ℕ) : Finset (f51 n) :=
  (c67 r k K l).toFinset
lemma e63 {n : ℕ} {r : Fin n × Fin n} {k K l : ℕ} {s : f51 n} :
    s ∈ g0 r k K l ↔ (f3 r k K l s).Nonempty := by
  simp [g0]
lemma d12 {n : ℕ} (r : Fin n × Fin n) (k K l : ℕ)
    (T : Finset (f51 n)) :
    (↑T : Set (f51 n)).PairwiseDisjoint (f3 r k K l) := by
  intro a _ b _ hab
  change Disjoint (f3 r k K l a) (f3 r k K l b)
  rw [Set.disjoint_left]
  intro x hx hy
  exact hab (Option.some.inj (hx.2.symm.trans hy.2))
lemma c50 {n : ℕ} (r : Fin n × Fin n) (k K l : ℕ)
    (s : f51 n) : MeasurableSet (f3 r k K l s) :=
  MeasurableSet.of_discrete
lemma b3 {n : ℕ} (p : unitInterval) (hp : 0 < (p : ℝ))
    (r : Fin n × Fin n) (k K l : ℕ) :
    f72 p r (f34 r k K l) ≤ (K : ENNReal)^2 * ENNReal.ofReal (p : ℝ) := by
  classical
  let μ := f72 p r
  let T := g0 r k K l
  let F := f3 r k K l
  let C (s : f51 n) := ⋃ e ∈ d75 (s.seen true) (s.seen false) s.history,
    e26 {e}
  have hC : f34 r k K l = ⋃ s ∈ T, F s ∩ C s := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, C]
    constructor
    · rintro ⟨hr, s, hs, e, he, hxe⟩
      exact ⟨s, e63.mpr ⟨x, hr, hs⟩, ⟨hr, hs⟩, e, he, by simpa [e26]⟩
    · rintro ⟨s, _, hs, e, he, hxe⟩
      exact ⟨hs.1, s, hs.2, e, he, by simpa [e26] using hxe⟩
  have : IsProbabilityMeasure μ := c86 p hp r
  calc
    μ _ ≤ ∑ s ∈ T, μ (F s ∩ C s) := hC ▸ measure_biUnion_finset_le _ _
    _ ≤ ∑ s ∈ T, ((K : ENNReal)^2 * ENNReal.ofReal (p : ℝ)) * μ (F s) := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨x, hx⟩ := e63.mp hs
      have h := b67 p hp r k K l hx.2
      rw [← d77 r hx.2] at h
      exact h
    _ = ((K : ENNReal)^2 * ENNReal.ofReal (p : ℝ)) * μ (⋃ s ∈ T, F s) := by
      rw [measure_biUnion_finset (d12 r k K l T)
        (fun s _ => c50 r k K l s), Finset.mul_sum]
    _ ≤ _ := mul_le_of_le_one_right' prob_le_one
lemma c76 {n k K l : ℕ} {s t : f51 n}
    {x : (Fin n × Fin n) → Bool}
    (h : f78 k K x l s = some t) :
    t.count.length ≤ s.count.length + l := by
  induction l generalizing s with
  | zero =>
    simp only [f78] at h
    split at h
    · cases h
      simp
    · contradiction
  | succ l ih =>
    simp only [f78] at h
    split at h
    · split at h
      · cases h
        omega
      · split at h
        · have hl := ih h
          simp [f75] at hl
          omega
        · cases h
          omega
    · contradiction
lemma b80 {n : ℕ} (s : f51 n) (v : f96 n)
    (tail : List (f96 n)) (children : Finset (Fin n))
    (hchildren : children ⊆ f31 s v) :
    ((f75 s v tail children).seen true).card +
        ((f75 s v tail children).seen false).card =
      (s.seen true).card + (s.seen false).card + children.card := by
  rw [c13 _ _ _ _ hchildren, c13 _ _ _ _ hchildren]
  cases h : v.side <;> simp <;> omega
lemma f19 {n k K : ℕ} {s t : f51 n}
    {x : (Fin n × Fin n) → Bool} (h : f78 k K x 1 s = some t) :
    t.count = s.count ∨
      ∃ v tail, s.queue = v :: tail ∧ v.depth < k ∧ t = f75 s v tail (f55 s v x) := by
  simp only [f78] at h
  split at h
  · split at h
    · exact Or.inl (by cases h; rfl)
    · next v tail hq =>
      split at h
      · next hv =>
        split at h
        · cases h
          exact Or.inr ⟨v, tail, hq, hv, rfl⟩
        · contradiction
      · exact Or.inl (by cases h; rfl)
  · contradiction
lemma e77 {n k K : ℕ} (s : f51 n) (v : f96 n)
    (tail : List (f96 n)) (x : (Fin n × Fin n) → Bool)
    (hq : s.queue = v :: tail) (hk : v.depth < k)
    (hK : (s.seen true).card + (s.seen false).card + (f55 s v x).card ≤ K) :
    f78 k K x 1 s = some (f75 s v tail (f55 s v x)) := by
  have hbefore : (s.seen true).card + (s.seen false).card ≤ K := by omega
  simp only [f78, hbefore, ↓reduceIte, hq, hk]
  rw [b80 s v tail (f55 s v x) (Finset.filter_subset _ _)]
  exact if_pos hK
def f10 {n : ℕ} (r : Fin n × Fin n) (k K : ℕ) (g : List ℕ) :
    Set ((Fin n × Fin n) → Bool) :=
  {x | ∃ s, x ∈ f3 r k K g.length s ∧ s.count = g}
lemma e54 {n : ℕ} (p : unitInterval) (hp : 0 < (p : ℝ))
    (r : Fin n × Fin n) (k K : ℕ) (g : List ℕ) (j N : ℕ)
    (hshape : ∀ s, (f3 r k K g.length s).Nonempty → s.count = g →
      ∃ v tail, s.queue = v :: tail ∧ v.depth < k ∧
        (s.seen true).card + (s.seen false).card + j ≤ K ∧ (f31 s v).card = N) :
    f72 p r (f10 r k K (g ++ [j])) =
      f72 p r (f10 r k K g) * ProbabilityTheory.binomial N p {j} := by
  classical
  let F := f3 r k K g.length
  let T := (g0 r k K g.length).filter fun s => s.count = g
  let E (s : f51 n) : Set ((Fin n × Fin n) → Bool) :=
    {x | ∃ v tail, s.queue = v :: tail ∧ (f55 s v x).card = j}
  have hT (s : f51 n) : s ∈ T ↔ (F s).Nonempty ∧ s.count = g := by
    simp [T, F, e63]
  have hbase : f10 r k K g = ⋃ s ∈ T, F s := by
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨s, hx, hs⟩ => ⟨s, (hT s).mpr ⟨⟨x, hx⟩, hs⟩, hx⟩,
      fun ⟨s, hs, hx⟩ => ⟨s, hx, ((hT s).mp hs).2⟩⟩
  have hnext : f10 r k K (g ++ [j]) = ⋃ s ∈ T, F s ∩ E s := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨t, ⟨hx, ht⟩, hcount⟩
      simp only [List.length_append, List.length_singleton] at ht
      rw [b92] at ht
      cases hs : f78 k K x g.length (f71 r) with
      | none => simp [hs] at ht
      | some s =>
        have hstep : f78 k K x 1 s = some t := by simpa [hs] using ht
        rcases f19 hstep with h | ⟨v, tail, hq, _, rfl⟩
        · have hlen := c76 hs
          have he := congrArg List.length (hcount.symm.trans h)
          simp [f71] at hlen
          simp at he
          omega
        · have hpair := List.append_inj' hcount (by simp : [(f55 s v x).card].length = [j].length)
          exact ⟨s, (hT s).mpr ⟨⟨x, hx, hs⟩, hpair.1⟩, ⟨hx, hs⟩,
            v, tail, hq, List.singleton_inj.mp hpair.2⟩
    · rintro ⟨s, ht, hx, v, tail, hq, hj⟩
      obtain ⟨_, _, hq', hk, hK, _⟩ := hshape s ((hT s).mp ht).1 ((hT s).mp ht).2
      rw [hq] at hq'
      obtain ⟨rfl, rfl⟩ := List.cons.inj hq'
      have ho := e77 s v tail x hq hk (hj.symm ▸ hK)
      refine ⟨f75 s v tail (f55 s v x), ⟨hx.1, ?_⟩, ?_⟩
      · simp only [List.length_append, List.length_singleton]
        rw [b92, hx.2]
        exact ho
      · simp [f75, ((hT s).mp ht).2, hj]
  rw [hbase, hnext]
  apply d9 _ T F E _
    (fun s _ => c50 r k K g.length s) (fun _ _ => MeasurableSet.of_discrete)
    (d12 r k K g.length T)
  intro s hs
  obtain ⟨⟨x, hx⟩, hg⟩ := (hT s).mp hs
  obtain ⟨v, tail, hq, _, _, hN⟩ := hshape s ⟨x, hx⟩ hg
  have hset : E s = {x | (f55 s v x).card = j} := by
    ext y
    simp [E, hq]
  have hroot : (r, true) ∈ s.history := (c91 hx.2).subset (by simp [f71])
  obtain ⟨hm, hw, hd, he, _, hv⟩ := e66 hx.2 (e62 r)
  have hf : v.label ∉ s.done v.side := (hv v (hq ▸ List.mem_cons_self)).2
  change f72 p r (f3 r k K g.length s ∩ E s) =
    f72 p r (f3 r k K g.length s) * _
  rw [hset, show f3 r k K g.length s = f53 s.history from
    d77 r hx.2, d3, ← hN]
  exact d24 p hp r _ s v s.history ⟨hm, hw⟩ hroot hd hf he j
structure f24 where
  queue : List (Bool × ℕ)
  seen : Bool → ℕ
def e94 {n : ℕ} (s : f51 n) : f24 :=
  ⟨f27 s.queue, fun b => (s.seen b).card⟩
def e46 : f24 :=
  ⟨[(true, 0), (false, 0)], fun _ => 1⟩
def e52 (s : f24) (v : Bool × ℕ)
    (tail : List (Bool × ℕ)) (j : ℕ) : f24 :=
  ⟨tail ++ List.replicate j (!v.1, v.2+1), fun b => s.seen b + if b = v.1 then 0 else j⟩
def f88 (k K : ℕ) : List ℕ → f24 → Option f24
  | [], s => if s.seen true + s.seen false ≤ K then some s else none
  | a :: g, s =>
    if s.seen true + s.seen false ≤ K then
      match s.queue with
      | [] => none
      | v :: tail =>
        if v.2 < k then f88 k K g (e52 s v tail a) else none
    else none
lemma b20 {n : ℕ} (r : Fin n × Fin n) :
    e94 (f71 r) = e46 := by
  unfold e94 e46
  congr
  funext b
  cases b <;> simp [f71]
lemma b38 {n : ℕ} (s : f51 n) (v : f96 n)
    (tail : List (f96 n)) (children : Finset (Fin n))
    (hc : children ⊆ f31 s v) :
    e94 (f75 s v tail children) =
      e52 (e94 s) (v.side, v.depth) (f27 tail) children.card := by
  unfold e94 e52
  congr
  · exact b78 _ _ _ _
  · funext b
    exact c13 _ _ _ _ hc b
lemma b35 {n k K l : ℕ} {s t : f51 n}
    {x : (Fin n × Fin n) → Bool} (h : f78 k K x l s = some t) :
    s.count <+: t.count := by
  induction l generalizing s with
  | zero =>
    simp only [f78] at h
    split at h
    · cases h
      exact List.prefix_refl _
    · contradiction
  | succ l ih =>
    simp only [f78] at h
    split at h
    · split at h
      · cases h
        exact List.prefix_refl _
      · split at h
        · exact (List.prefix_append _ _).trans (ih h)
        · cases h
          exact List.prefix_refl _
    · contradiction
lemma d27 {n k K : ℕ} (g : List ℕ) {s t : f51 n}
    {x : (Fin n × Fin n) → Bool} (h : f78 k K x g.length s = some t)
    (hg : t.count = s.count ++ g) :
    f88 k K g (e94 s) = some (e94 t) := by
  induction g generalizing s with
  | nil =>
    simp only [List.length_nil, f78] at h
    split at h
    · next hK =>
      cases h
      simp [f88, e94, hK]
    · contradiction
  | cons a g ih =>
    simp only [List.length_cons, f78] at h
    unfold f88
    change (if (s.seen true).card + (s.seen false).card ≤ K then
      (match f27 s.queue with
        | [] => none
        | v :: tail => if v.2 < k then f88 k K g
          (e52 (e94 s) v tail a) else none) else none) = _
    split at h
    next hK =>
      rw [if_pos hK]
      split at h
      · cases h
        have he := congrArg List.length hg
        simp at he
      · next v tail hq =>
        have hqs : f27 s.queue = (v.side, v.depth) :: f27 tail := by
          rw [hq]; rfl
        rw [hqs]
        split at h
        · next hk =>
          have ht := b35 h
          change s.count ++ [(f55 s v x).card] <+: t.count at ht
          rw [hg, List.prefix_append_right_inj, List.singleton_prefix_cons_iff] at ht
          simp only [hk, ↓reduceIte]
          rw [← ht, ← b38 s v tail (f55 s v x) (Finset.filter_subset _ _)]
          apply ih h
          simp [f75, hg, List.append_assoc, ht]
        · cases h
          have he := congrArg List.length hg
          simp at he
    next hK => contradiction
lemma d56 (k K : ℕ) (g h : List ℕ) (s : f24) :
    f88 k K (g ++ h) s =
      (f88 k K g s).bind (f88 k K h) := by
  induction g generalizing s with
  | nil =>
    by_cases hK : s.seen true + s.seen false ≤ K
    · simp [f88, hK]
    · cases h <;> simp [f88, hK]
  | cons a g ih =>
    by_cases hK : s.seen true + s.seen false ≤ K
    · cases hq : s.queue with
      | nil => simp [f88, hK, hq]
      | cons v tail =>
        by_cases hk : v.2 < k
        · simpa only [List.cons_append, f88, hK, ↓reduceIte, hq, hk] using
            ih (e52 s v tail a)
        · simp [f88, hK, hq, hk]
    · simp [f88, hK]
lemma e70 {k K j : ℕ} {s t : f24}
    (h : f88 k K [j] s = some t) :
    ∃ v tail, s.queue = v :: tail ∧ v.2 < k ∧ s.seen true + s.seen false + j ≤ K := by
  simp only [f88] at h
  split at h
  · split at h
    · contradiction
    · next v tail hq =>
      split at h
      · next hk =>
        split at h
        · next hK =>
          refine ⟨v, tail, hq, hk, ?_⟩
          simp only [e52] at hK
          cases hb : v.1 <;> simp [hb] at hK <;> omega
        · contradiction
      · contradiction
  · contradiction
lemma d85 {n : ℕ} (p : unitInterval) (hp : 0 < (p : ℝ))
    (r : Fin n × Fin n) (k K : ℕ) (g : List ℕ) (j : ℕ) {s t : f24}
    (h₁ : f88 k K g e46 = some s)
    (h₂ : f88 k K [j] s = some t)
    {v : Bool × ℕ} {tail : List (Bool × ℕ)} (hq : s.queue = v :: tail) :
    f72 p r (f10 r k K (g ++ [j])) =
      f72 p r (f10 r k K g) *
        ProbabilityTheory.binomial (n - s.seen (!v.1)) p {j} := by
  obtain ⟨u, rest, hu, hk, hK⟩ := e70 h₂
  rw [hq] at hu
  obtain ⟨rfl, rfl⟩ := List.cons.inj hu
  apply e54 p hp r k K g j _
  rintro f ⟨x, hx⟩ hg
  have hf := d27 g hx.2 (by simpa [f71] using hg)
  rw [b20, h₁] at hf
  have he : s = e94 f := Option.some.inj hf
  have hqueue : f27 f.queue = v :: tail := by
    change (e94 f).queue = _
    rw [← he, hq]
  cases hqf : f.queue with
  | nil => simp [f27, hqf] at hqueue
  | cons w ws =>
    have hv : (w.side, w.depth) = v := (List.cons.inj (by simpa [f27, hqf] using hqueue)).1
    have hdepth : w.depth = v.2 := congrArg Prod.snd hv
    refine ⟨w, ws, rfl, hdepth.symm ▸ hk, ?_, ?_⟩
    · simpa [he, e94] using hK
    · simp [f31, Finset.card_sdiff_of_subset (Finset.subset_univ _), he, e94, ← hv]
lemma c56 {n : ℕ} (p : unitInterval) (hp : 0 < (p : ℝ))
    (r : Fin n × Fin n) (k K : ℕ) (hK : 2 ≤ K) :
    f72 p r (f10 r k K []) = 1 := by
  have hs : f10 r k K [] = e26 {r} := by
    ext x
    constructor
    · rintro ⟨s, hx, _⟩
      simpa [e26] using hx.1
    · intro hx
      refine ⟨f71 r, ⟨by simpa [e26] using hx, ?_⟩, rfl⟩
      simpa [f78, f71, f3] using (show 1 < K from hK)
  rw [hs, f72, ProbabilityTheory.cond_apply (a44 _),
    Set.inter_self, b98, Finset.card_singleton, pow_one,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]
def e88 (k K : ℕ) (g : List ℕ) (i n : ℕ) : ℕ :=
  let s := (f88 k K (g.take i) e46).getD e46
  n - s.seen (!(s.queue.headD (false, 0)).1)
lemma d70 {k K : ℕ} {g : List ℕ} {s t : f24}
    (h : f88 k K g s = some t) (i : ℕ) :
    ∃ u, f88 k K (g.take i) s = some u := by
  have h' := h
  rw [← List.take_append_drop i g, d56] at h'
  cases hi : f88 k K (g.take i) s with
  | none => rw [hi] at h'; contradiction
  | some u => exact ⟨u, rfl⟩
lemma c41 {k K : ℕ} {g : List ℕ} {t : f24}
    (h : f88 k K g e46 = some t) {i : ℕ} (hi : i < g.length) :
    ∃ s t v tail, f88 k K (g.take i) e46 = some s ∧
      f88 k K [g[i]] s = some t ∧ s.queue = v :: tail := by
  obtain ⟨s, hs⟩ := d70 h i
  obtain ⟨t, ht⟩ := d70 h (i+1)
  rw [List.take_succ_eq_append_getElem hi, d56, hs] at ht
  obtain ⟨v, tail, hq, _, _⟩ := e70 ht
  exact ⟨s, t, v, tail, hs, ht, hq⟩
lemma b53 {k K : ℕ} {g : List ℕ} {t : f24}
    (h : f88 k K g e46 = some t) {i : ℕ} (hi : i < g.length) (n : ℕ) :
    n - K ≤ e88 k K g i n ∧ e88 k K g i n ≤ n := by
  obtain ⟨s, t, v, tail, hs, ht, hq⟩ := c41 h hi
  obtain ⟨w, ws, hw, _, hsize⟩ := e70 ht
  rw [hq] at hw
  rcases List.cons.inj hw with ⟨rfl, rfl⟩
  have hcap : s.seen (!v.1) ≤ K := by
    cases hb : v.1 <;> simp <;> omega
  simp only [e88, hs, Option.getD_some, hq, List.headD_cons]
  omega
lemma d71 {n : ℕ} (p : unitInterval) (hp : 0 < (p : ℝ))
    (r : Fin n × Fin n) (k K : ℕ) (g : List ℕ) {t : f24}
    (h : f88 k K g e46 = some t) (hK : 2 ≤ K) :
    f72 p r (f10 r k K g) =
      ∏ i ∈ Finset.range g.length,
        ProbabilityTheory.binomial (e88 k K g i n) p {g[i]?.getD 0} := by
  let E (i : ℕ) := f10 r k K (g.take i)
  let w (i : ℕ) := ProbabilityTheory.binomial (e88 k K g i n) p {g[i]?.getD 0}
  have h₀ : f72 p r (E 0) = 1 := c56 p hp r k K hK
  have hstep (i : ℕ) (hi : i < g.length) :
      f72 p r (E (i+1)) = f72 p r (E i) * w i := by
    obtain ⟨s, t, v, tail, hs, ht, hq⟩ := c41 h hi
    simp only [E, w, List.take_succ_eq_append_getElem hi, e88, hs,
      Option.getD_some, hq, List.headD_cons, List.getElem?_eq_getElem hi]
    exact d85 p hp r k K (g.take i) g[i] hs ht hq
  simpa [E] using e53 (f72 p r) E w h₀ hstep
def e84 (k K : ℕ) (g : List ℕ) (i : ℕ) : Bool :=
  let s := (f88 k K (g.take i) e46).getD e46
  let v := s.queue.headD (false, 0)
  f74 v.1 v.2
def d32 (k K : ℕ) (g : List ℕ) (i : ℕ) : Bool × ℕ :=
  let b := e84 k K g i
  (b, ((Finset.range i).filter fun j => e84 k K g j = b).card)
lemma a33 (k K : ℕ) (g : List ℕ) :
    Function.Injective (d32 k K g) := by
  intro i j he
  have hs : e84 k K g i = e84 k K g j := congrArg Prod.fst he
  have ht : ∀ {a b}, a < b → e84 k K g a = e84 k K g b →
      (d32 k K g a).2 < (d32 k K g b).2 := by
    intro a b hab hb
    change ((Finset.range a).filter fun j => e84 k K g j = _).card <
      ((Finset.range b).filter fun j => e84 k K g j = _).card
    rw [← hb]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, by simp [hab], by simp⟩
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
      exact ⟨hx.1.trans hab, hx.2⟩
  rcases lt_trichotomy i j with h | rfl | h
  · exact (ne_of_lt (ht h hs) (congrArg Prod.snd he)).elim
  · rfl
  · exact (ne_of_lt (ht h hs.symm) (congrArg Prod.snd he.symm)).elim
noncomputable def f30 (c : NNReal) : Measure (Bool × ℕ → ℕ) :=
  Measure.infinitePi fun _ => ProbabilityTheory.poissonMeasure c
def e40 (k K : ℕ) (g : List ℕ) : Set (Bool × ℕ → ℕ) :=
  {N | ∀ i : Fin g.length, N (d32 k K g i) = g[i]}
lemma b88 (c : NNReal) (k K : ℕ) (g : List ℕ) :
    f30 c (e40 k K g) =
      ∏ i ∈ Finset.range g.length, ProbabilityTheory.poissonMeasure c {g[i]?.getD 0} := by
  let f (i : Fin g.length) := d32 k K g i
  let S : Set (Fin g.length → ℕ) := Set.univ.pi fun i => {g[i]}
  have hf : Function.Injective f := (a33 k K g).comp Fin.val_injective
  have hm : Measurable (fun (N : Bool × ℕ → ℕ) i => N (f i)) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hmap := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Bool × ℕ => ProbabilityTheory.poissonMeasure c) hf
  rw [Measure.infinitePi_eq_pi (ι := Fin g.length)] at hmap
  have hpre : e40 k K g = (fun (N : Bool × ℕ → ℕ) i => N (f i)) ⁻¹' S := by
    ext N
    simp [e40, S, f]
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_singleton _
  rw [hpre, ← Measure.map_apply hm hS, f30, hmap, show S = _ from rfl, Measure.pi_pi]
  rw [← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ => by simp
lemma b91 (side : Bool) (j : ℕ) :
    f74 (!side) (j+1) = f74 side j := by
  have h : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases h with h | h
  · have hj : (j+1) % 2 ≠ 0 := by omega
    simp [f74, h, hj]
  · have hj : (j+1) % 2 = 0 := by omega
    simp [f74, h, hj]
lemma d17 {I J : Type*} (e : J ↪ I) :
    MeasurePreserving (fun (x : I → ℝ) j => x (e j))
      (Measure.infinitePi fun _ : I => f89)
      (Measure.infinitePi fun _ : J => f89) := by
  have := c33
  exact ⟨measurable_pi_iff.mpr fun j => measurable_pi_apply (e j),
    Measure.map_infinitePi_infinitePi_of_inj e.injective⟩
lemma e11 {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) (v w : Fin n) :
    (Tuple.sort x).symm v < (Tuple.sort x).symm w ↔ x v < x w := by
  have hmono : StrictMono (x ∘ Tuple.sort x) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    (hmono.lt_iff_lt (a := (Tuple.sort x).symm v) (b := (Tuple.sort x).symm w)).symm
def b75 {n : ℕ} (x y : Fin n → Fin n → ℝ) (A : Admissibility n) :
    ((Fin n × Fin n) ⊕ (Fin n × Fin n)) → ((Fin n × Fin n) ⊕ (Fin n × Fin n)) → Prop
  | .inl (m, w), .inr (m', v) => m = m' ∧ A (m, v) ∧ x m v < x m w
  | .inr (m, w), .inl (u, w') => w = w' ∧ A (u, w) ∧ y w u < y w m
  | _, _ => False
lemma a85 {n : ℕ} (x y : Fin n → Fin n → ℝ) (A : Admissibility n)
    (hx : ∀ m, Function.Injective (x m)) (hy : ∀ w, Function.Injective (y w)) :
    c31 (f47 (x,y)) A = b75 x y A := by
  funext e f
  apply propext
  cases e <;> cases f <;> simp [c31, b75, f47,
    e11, hx, hy]
lemma b85 (n : ℕ) :
    ∀ᵐ x ∂f93 n, ∀ m, Function.Injective (x m) := by
  have := c33
  have : NullSingletonClass f89 := ⟨c42⟩
  refine ae_all_iff.mpr fun m => ?_
  exact (measurePreserving_eval (fun _ : Fin n => Measure.pi fun _ : Fin n => f89) m).quasiMeasurePreserving.ae (e64 f89)
lemma a42 (n : ℕ) (A : Admissibility n) :
    ∀ᵐ xy ∂(f93 n).prod (f93 n),
      c31 (f47 xy) A = b75 xy.1 xy.2 A := by
  have := c33
  have : IsProbabilityMeasure (f93 n) := by unfold f93; infer_instance
  filter_upwards [(measurePreserving_fst (μ := f93 n) (ν := f93 n)).quasiMeasurePreserving.ae (b85 n),
    (measurePreserving_snd (μ := f93 n) (ν := f93 n)).quasiMeasurePreserving.ae (b85 n)] with xy hx hy
  exact a85 xy.1 xy.2 A hx hy
noncomputable def e61 {E : Type*} (B : E → E → Prop) (k : ℕ)
    (r : Bool → E) : Bool → Bool × Bool :=
  fun b => by
    classical
    exact (decide ((f17 B k).1 (r b)), decide ((f17 B k).2 (r b)))
def d98 {n : ℕ} (x : (Bool × (Fin n × Fin n)) → ℝ) :
    (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) :=
  (fun m w => x (true, (m,w)), fun w m => x (false, (m,w)))
lemma b63 (n : ℕ) :
    MeasurePreserving (@d98 n)
      (Measure.infinitePi fun _ : Bool × (Fin n × Fin n) => f89)
      ((f93 n).prod (f93 n)) := by
  have := c33
  let μ := Measure.infinitePi fun _ : Fin n × Fin n => f89
  let e := MeasurableEquiv.curry Bool (Fin n × Fin n) ℝ
  let f := MeasurableEquiv.curry (Fin n) (Fin n) ℝ
  have he : MeasurePreserving e
      (Measure.infinitePi fun _ : Bool × (Fin n × Fin n) => f89)
      (Measure.infinitePi fun _ : Bool => μ) :=
    ⟨e.measurable, Measure.infinitePi_map_curry (fun (_ : Bool) (_ : Fin n × Fin n) => f89)⟩
  have hpair : MeasurePreserving (fun x : Bool → (Fin n × Fin n) → ℝ => (x true, x false))
      (Measure.infinitePi fun _ : Bool => μ) (μ.prod μ) :=
    ⟨(measurable_pi_apply true).prodMk (measurable_pi_apply false),
      Measure.infinitePi_map_eval_prod (by decide)⟩
  have hf : MeasurePreserving f μ (f93 n) := by
    have hm := Measure.infinitePi_map_curry (fun (_ _ : Fin n) => f89)
    rw [Measure.infinitePi_eq_pi (ι := Fin n)] at hm
    simp_rw [Measure.infinitePi_eq_pi (ι := Fin n)] at hm
    exact ⟨f.measurable, hm⟩
  have hswap : MeasurePreserving (fun (x : (Fin n × Fin n) → ℝ) i => x i.swap) μ μ :=
    ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _,
      Measure.map_infinitePi_infinitePi_of_inj Prod.swap_injective⟩
  exact (hf.prod (hf.comp hswap)).comp (hpair.comp he)
set_option maxHeartbeats 800000 in
lemma c34 (n : ℕ) (p : unitInterval) :
    MeasurePreserving
      (fun z : ((Bool × (Fin n × Fin n) → ℝ) × Admissibility n) =>
        (f47 (d98 z.1), z.2))
      ((Measure.infinitePi fun _ : Bool × (Fin n × Fin n) => f89).prod
        (Admissibility.law n p)) (marketLaw n p) := by
  have := c33
  let I := (Bool × (Fin n × Fin n) → ℝ) × Admissibility n
  let J := ((Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) × Admissibility n
  let φ : I → J := Prod.map d98 id
  let ψ : J → Profile n × Admissibility n := fun z => (f47 z.1, z.2)
  have hφ : MeasurePreserving φ
      ((Measure.infinitePi fun _ : Bool × (Fin n × Fin n) => f89).prod (Admissibility.law n p))
      (((f93 n).prod (f93 n)).prod (Admissibility.law n p)) :=
    (b63 n).prod (MeasurePreserving.id (Admissibility.law n p))
  have hψ : MeasurePreserving ψ
      (((f93 n).prod (f93 n)).prod (Admissibility.law n p)) (marketLaw n p) :=
    ⟨((b47 n).comp measurable_fst).prodMk measurable_snd, f42 n p⟩
  have he : (fun z : I => (f47 (d98 z.1), z.2)) = ψ ∘ φ := rfl
  rw [he]
  exact hψ.comp hφ
lemma c21 {G I J Z : Type*}
    [MeasurableSpace G] [MeasurableSpace Z] (ν : Measure G) [IsProbabilityMeasure ν]
    (C : Set G) (hC : MeasurableSet C) (A : Set Z) (hA : MeasurableSet A)
    (e : G → J ↪ I) (Y : (I → ℝ) × G → Z) (f : (J → ℝ) → Z)
    (hY : Measurable Y) (hf : Measurable f)
    (hlocal : ∀ g ∈ C, ∀ᵐ x ∂Measure.infinitePi (fun _ : I => f89),
      Y (x, g) = f (fun j => x (e g j))) :
    ((Measure.infinitePi fun _ : I => f89).prod ν) {z | z.2 ∈ C ∧ Y z ∈ A} =
      ν C * (Measure.infinitePi fun _ : J => f89) (f ⁻¹' A) := by
  classical
  have := c33
  let μ := Measure.infinitePi fun _ : I => f89
  let μ' := Measure.infinitePi fun _ : J => f89
  let E : Set ((I → ℝ) × G) := {z | z.2 ∈ C ∧ Y z ∈ A}
  have hE : MeasurableSet E := (measurable_snd hC).inter (hY hA)
  have hm (g : G) : μ ((fun x => (x,g)) ⁻¹' E) =
      C.indicator (fun _ => μ' (f ⁻¹' A)) g := by
    by_cases hg : g ∈ C
    · rw [Set.indicator_of_mem hg]
      have heq : ((fun x => (x, g)) ⁻¹' E) =ᵐ[μ]
          (fun (x : I → ℝ) j => x (e g j)) ⁻¹' (f ⁻¹' A) := by
        filter_upwards [hlocal g hg] with x hx
        apply propext
        change (g ∈ C ∧ Y (x,g) ∈ A) ↔ (f (fun j => x (e g j)) ∈ A)
        simp [hg, hx]
      rw [measure_congr heq,
        ← Measure.map_apply (d17 (e g)).measurable (hf hA),
        (d17 (e g)).map_eq]
    · rw [Set.indicator_of_notMem hg]
      have heq : (fun x => (x,g)) ⁻¹' E = ∅ := by ext x; simp [E, hg]
      rw [heq, measure_empty]
  change (μ.prod ν) E = _
  rw [Measure.prod_apply_symm hE]
  simp_rw [hm]
  rw [lintegral_indicator hC, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, mul_comm]
lemma f54 (c : NNReal) {q : ℝ} (hq : 0 ≤ q) :
    (∫⁻ n : ℕ, ENNReal.ofReal q ^ n ∂ProbabilityTheory.poissonMeasure c) =
      ENNReal.ofReal (Real.exp ((c : ℝ) * (q - 1))) := by
  have hsum : HasSum (fun n : ℕ => q^n * (Real.exp (-(c : ℝ)) * (c : ℝ)^n / n.factorial))
      (Real.exp ((c : ℝ) * (q - 1))) := by
    have hs := (NormedSpace.expSeries_div_hasSum_exp ((c : ℝ) * q)).mul_left (Real.exp (-(c : ℝ)))
    rw [← Real.exp_eq_exp_ℝ] at hs
    have hval : Real.exp ((c : ℝ) * (q - 1)) = Real.exp (-(c : ℝ)) * Real.exp ((c : ℝ) * q) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have he :
        (fun n : ℕ => q^n * (Real.exp (-(c : ℝ)) * (c : ℝ)^n / n.factorial)) =
        (fun n : ℕ => Real.exp (-(c : ℝ)) * (((c : ℝ) * q)^n / n.factorial)) := by
      funext n
      rw [mul_pow]
      ring
    rw [he, hval]
    exact hs
  have hnonneg (n : ℕ) : 0 ≤ q^n * (Real.exp (-(c : ℝ)) * (c : ℝ)^n / n.factorial) := by positivity
  rw [lintegral_countable', ← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnonneg hsum.summable]
  congr with n : 1
  rw [ProbabilityTheory.poissonMeasure_singleton, ← ENNReal.ofReal_pow hq, ENNReal.ofReal_mul (pow_nonneg hq _)]
noncomputable def e44 (b : unitInterval) : Measure (ℝ × Bool) :=
  f89.prod (ProbabilityTheory.bernoulliMeasure true false b)
def d23 (x : ℝ) : Set (ℝ × Bool) :=
  Set.Iio x ×ˢ {true}
lemma b24 (b x : unitInterval) :
    e44 b (d23 x) = ENNReal.ofReal ((x : ℝ) * (b : ℝ)) := by
  have hs : f89 (Set.Iio (x : ℝ)) = ENNReal.ofReal (x : ℝ) := by
    simpa [e34, e55] using c6 (some x)
  rw [e44, d23, Measure.prod_prod, hs, ENNReal.ofReal_mul x.2.1]
  congr
  simp [unitInterval.toNNReal, ENNReal.ofReal, Real.toNNReal_of_nonneg b.2.1]
  rfl
lemma c2 (b x : unitInterval) :
    e44 b (d23 x)ᶜ =
      ENNReal.ofReal (1 - (x : ℝ) * (b : ℝ)) := by
  have := c33
  have : IsProbabilityMeasure (e44 b) := by unfold e44; infer_instance
  have hm : MeasurableSet (d23 x) := measurableSet_Iio.prod (measurableSet_singleton _)
  rw [prob_compl_eq_one_sub hm, b24, ENNReal.ofReal_sub 1 (mul_nonneg x.2.1 b.2.1), ENNReal.ofReal_one]
def e96 (m : ℕ) (x : ℝ) : Set (ℕ → ℝ × Bool) :=
  {z | ∀ i < m, z i ∉ d23 x}
lemma a49 (m : ℕ) (x : ℝ) :
    MeasurableSet (e96 m x) := by
  have he : e96 m x = (↑(Finset.range m) : Set ℕ).pi
      (fun _ => (d23 x)ᶜ) := by
    ext z
    simp [e96]
  rw [he]
  exact MeasurableSet.pi (Finset.range m).finite_toSet.countable
    (fun _ _ => (measurableSet_Iio.prod (measurableSet_singleton _)).compl)
lemma c11 (b x : unitInterval) (m : ℕ) :
    (Measure.infinitePi fun _ : ℕ => e44 b) (e96 m x) =
      ENNReal.ofReal (1 - (x : ℝ) * (b : ℝ)) ^ m := by
  have := c33
  have : IsProbabilityMeasure (e44 b) := by unfold e44; infer_instance
  have he : e96 m x = (↑(Finset.range m) : Set ℕ).pi
      (fun _ => (d23 x)ᶜ) := by
    ext z
    simp [e96]
  have hm : MeasurableSet (d23 x) := measurableSet_Iio.prod (measurableSet_singleton _)
  rw [he, Measure.infinitePi_pi _ (fun _ _ => hm.compl)]
  simp [c2]
def c85 (x : ℝ) : Set (ℕ × (ℕ → ℝ × Bool)) :=
  {z | z.2 ∈ e96 z.1 x}
lemma a10 (x : ℝ) :
    MeasurableSet (c85 x) := by
  rw [show c85 x =
      ⋃ m : ℕ, ({m} : Set ℕ) ×ˢ e96 m x by ext ⟨m,z⟩; simp [c85]]
  exact MeasurableSet.iUnion fun m => (measurableSet_singleton m).prod (a49 m x)
lemma a60 (c : NNReal) (b x : unitInterval) :
    ((ProbabilityTheory.poissonMeasure c).prod (Measure.infinitePi fun _ : ℕ => e44 b))
      (c85 x) = ENNReal.ofReal (Real.exp (-(c : ℝ) * (x : ℝ) * (b : ℝ))) := by
  have := c33
  have : IsProbabilityMeasure (e44 b) := by unfold e44; infer_instance
  rw [Measure.prod_apply (a10 (x : ℝ))]
  simp_rw [show ∀ m : ℕ, Prod.mk m ⁻¹' c85 (x : ℝ) = e96 m x from
      fun _ => rfl, c11]
  have hx : 0 ≤ 1 - (x : ℝ) * (b : ℝ) := sub_nonneg.mpr (mul_le_one₀ x.2.2 b.2.1 b.2.2)
  rw [f54 c hx]
  congr 2
  ring
def d59 : Set (ℝ × ℕ × (ℕ → ℝ × Bool)) :=
  {z | z.2 ∈ c85 z.1}
lemma a28 : MeasurableSet d59 := by
  have he : d59 = ⋂ i : ℕ,
      ({z : ℝ × ℕ × (ℕ → ℝ × Bool) | i < z.2.1} ∩
        {z | (z.2.2 i).1 < z.1 ∧ (z.2.2 i).2 = true})ᶜ := by
    ext z
    simp [d59, c85, e96, d23,
      not_and]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.compl
  have hn : Measurable (fun z : ℝ × ℕ × (ℕ → ℝ × Bool) => z.2.1) := measurable_fst.comp measurable_snd
  have hc : Measurable (fun z : ℝ × ℕ × (ℕ → ℝ × Bool) => z.2.2 i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  exact (hn measurableSet_Ioi).inter
    ((measurableSet_lt (measurable_fst.comp hc) measurable_fst).inter
      ((measurable_snd.comp hc) (measurableSet_singleton _)))
lemma b19 (c : NNReal) (b : unitInterval) :
    (f89.prod
      ((ProbabilityTheory.poissonMeasure c).prod (Measure.infinitePi fun _ : ℕ => e44 b)))
        d59 =
      ENNReal.ofReal (e37 (c : ℝ) (b : ℝ)) := by
  have := c33
  have : IsProbabilityMeasure (e44 b) := by unfold e44; infer_instance
  rw [Measure.prod_apply a28]
  simp_rw [show ∀ x : ℝ, Prod.mk x ⁻¹' d59 = c85 x from fun _ => rfl]
  have hea : ∀ᵐ x ∂f89, x ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  rw [lintegral_congr_ae (g := fun x => ENNReal.ofReal (Real.exp (-(c : ℝ) * x * (b : ℝ))))
    (hea.mono (fun x hx => a60 c b ⟨x,hx⟩))]
  have hcont : Continuous (fun x : ℝ => Real.exp (-(c : ℝ) * x * (b : ℝ))) := by fun_prop
  exact (ofReal_integral_eq_lintegral_ofReal (hcont.continuousOn.integrableOn_compact isCompact_Icc)
    (ae_of_all _ fun x => (Real.exp_pos _).le)).symm
noncomputable def e83 (c : NNReal) : Measure (ℝ × ℝ × ℕ) :=
  f89.prod (f89.prod (ProbabilityTheory.poissonMeasure c))
noncomputable def d72 (c : NNReal) : Measure (List ℕ → ℝ × ℝ × ℕ) :=
  Measure.infinitePi fun _ => e83 c
noncomputable def d49 (X : List ℕ → ℝ × ℝ × ℕ) : ℕ → Bool → Bool
  | 0, b => b
  | k+1, b => by
    classical
    exact decide (∀ i < (X []).2.2,
      ¬ ((X [i]).1 < (X []).2.1 ∧ d49 (fun s => X (i :: s)) k (!b) = true))
lemma a26 (k : ℕ) (b : Bool) :
    Measurable (fun X => d49 X k b) := by
  classical
  induction k generalizing b with
  | zero => simpa only [d49] using
      (measurable_const : Measurable (fun _ : List ℕ → ℝ × ℝ × ℕ => b))
  | succ k ih =>
    let P (X : List ℕ → ℝ × ℝ × ℕ) := ∀ i < (X []).2.2,
      ¬ ((X [i]).1 < (X []).2.1 ∧ d49 (fun s => X (i :: s)) k (!b) = true)
    have hP : MeasurableSet {X | P X} := by
      rw [show {X | P X} = ⋂ i : ℕ,
        ({X : List ℕ → ℝ × ℝ × ℕ | i < (X []).2.2} ∩
          ({X : List ℕ → ℝ × ℝ × ℕ | (X [i]).1 < (X []).2.1} ∩
            {X | d49 (fun s => X (i :: s)) k (!b) = true}))ᶜ by
        ext X
        simp [P, not_and]]
      refine MeasurableSet.iInter fun i => ((?_ : MeasurableSet {X : List ℕ → ℝ × ℝ × ℕ | i < (X []).2.2}).inter
        ((measurableSet_lt (measurable_fst.comp (measurable_pi_apply [i]))
          (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply [])))).inter ?_)).compl
      · exact measurableSet_lt measurable_const
          (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply [])))
      · exact ((ih (!b)).comp (measurable_pi_iff.mpr fun s => measurable_pi_apply (i :: s)))
          (measurableSet_singleton _)
    apply measurable_to_countable'
    intro z
    change MeasurableSet ((fun X => decide (P X)) ⁻¹' {z})
    cases z
    · rw [show (fun X => decide (P X)) ⁻¹' {false} = {X | P X}ᶜ by ext X; simp]
      exact hP.compl
    · rw [show (fun X => decide (P X)) ⁻¹' {true} = {X | P X} by ext X; simp]
      exact hP
lemma d25 {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (X : List ℕ → A) => (X [], fun (i : ℕ) (s : List ℕ) => X (i :: s)))
      (Measure.infinitePi fun _ : List ℕ => μ)
      (μ.prod (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : List ℕ => μ)) := by
  let f : Unit ⊕ (ℕ × List ℕ) → List ℕ := Sum.elim (fun _ => []) (fun p => p.1 :: p.2)
  have hf : Function.Injective f := by
    rintro (_ | ⟨i,s⟩) (_ | ⟨j,t⟩) h <;> simp_all [f]
  have hpre : MeasurePreserving (fun (X : List ℕ → A) j => X (f j))
      (Measure.infinitePi fun _ : List ℕ => μ)
      (Measure.infinitePi fun _ : Unit ⊕ (ℕ × List ℕ) => μ) :=
    ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _, Measure.map_infinitePi_infinitePi_of_inj hf⟩
  have hs := e48 (ι := Unit) (κ := ℕ × List ℕ) μ
  have hunit := measurePreserving_eval_infinitePi (fun _ : Unit => μ) ()
  let e := MeasurableEquiv.curry ℕ (List ℕ) A
  have hc : MeasurePreserving e (Measure.infinitePi fun _ : ℕ × List ℕ => μ)
      (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : List ℕ => μ) :=
    ⟨e.measurable, Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : List ℕ) => μ)⟩
  exact (hunit.prod hc).comp (hs.comp hpre)
noncomputable def g2 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → Bool) : unitInterval :=
  ⟨(μ (f ⁻¹' {true})).toReal, ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using (prob_le_one : μ (f ⁻¹' {true}) ≤ 1))⟩
lemma g3 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → Bool} (hf : Measurable f) :
    μ.map f = ProbabilityTheory.bernoulliMeasure true false (g2 μ f) := by
  have : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  have htrue : μ.map f {true} = ProbabilityTheory.bernoulliMeasure true false (g2 μ f) {true} := by
    rw [Measure.map_apply hf (measurableSet_singleton _)]
    simp [g2, unitInterval.toNNReal]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.coe_ne_top).mp rfl
  apply Measure.ext_of_measureReal_singleton
  intro b
  cases b
  · have hfalse : ({false} : Set Bool) = {true}ᶜ := by ext z; cases z <;> simp
    simp only [measureReal_def, hfalse, prob_compl_eq_one_sub (measurableSet_singleton true), htrue]
  · exact congrArg ENNReal.toReal htrue
noncomputable def d19 (c : NNReal) (k : ℕ) (b : Bool) : unitInterval := by
  have := c33
  have : IsProbabilityMeasure (e83 c) := by unfold e83; infer_instance
  have : IsProbabilityMeasure (d72 c) := by unfold d72; infer_instance
  exact g2 (d72 c) (fun X => d49 X k b)
def e24 (y : ℝ × ℕ) (Z : ℕ → List ℕ → ℝ × ℝ × ℕ) :
    List ℕ → ℝ × ℝ × ℕ
  | [] => (0,y)
  | i :: s => Z i s
lemma a94 (c : NNReal) (k : ℕ) (b : Bool) :
    MeasurePreserving (fun X => ((X []).1, d49 X k b))
      (d72 c) (e44 (d19 c k b)) := by
  have := c33
  have : IsProbabilityMeasure (e83 c) := by unfold e83; infer_instance
  have : IsProbabilityMeasure (d72 c) := by unfold d72; infer_instance
  let T := Measure.infinitePi fun _ : ℕ => d72 c
  let N := f89.prod (ProbabilityTheory.poissonMeasure c)
  let W := d72 c
  let e (X : List ℕ → ℝ × ℝ × ℕ) : ℝ × ((ℝ × ℕ) × (ℕ → List ℕ → ℝ × ℝ × ℕ)) :=
    ((X []).1, ((X []).2, fun i s => X (i :: s)))
  let g (y : (ℝ × ℕ) × (ℕ → List ℕ → ℝ × ℝ × ℕ)) : Bool :=
    d49 (e24 y.1 y.2) k b
  have he : MeasurePreserving e W (f89.prod (N.prod T)) :=
    (measurePreserving_prodAssoc f89 N T).comp (d25 (e83 c))
  have hg : Measurable g := by
    apply (a26 k b).comp
    apply measurable_pi_iff.mpr
    intro path
    cases path with
    | nil => exact measurable_const.prodMk measurable_fst
    | cons i s => exact (measurable_pi_apply s).comp ((measurable_pi_apply i).comp measurable_snd)
  let f (X : List ℕ → ℝ × ℝ × ℕ) := ((X []).1, d49 X k b)
  have hf : Measurable f :=
    (measurable_fst.comp (measurable_pi_apply [])).prodMk (a26 k b)
  have hcomp : Prod.map id g ∘ e = f := by
    funext X
    cases k <;> rfl
  have hmap : W.map f = f89.prod ((N.prod T).map g) := by
    rw [← hcomp, ← Measure.map_map (measurable_id.prodMap hg) he.measurable, he.map_eq,
      ← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id]
  have hflag : W.map (fun X => d49 X k b) = (N.prod T).map g := calc
    _ = (W.map f).map Prod.snd := (Measure.map_map measurable_snd hf).symm
    _ = _ := by rw [hmap, (measurePreserving_snd (μ := f89) (ν := (N.prod T).map g)).map_eq]
  refine ⟨hf, hmap.trans ?_⟩
  rw [← hflag, g3 W (a26 k b)]
  rfl
lemma b94 (c : NNReal) (k : ℕ) (b : Bool) :
    MeasurePreserving
      (fun X : List ℕ → ℝ × ℝ × ℕ => ((X []).2.1, (X []).2.2,
        fun i => ((X [i]).1, d49 (fun s => X (i :: s)) k b)))
      (d72 c)
      (f89.prod ((ProbabilityTheory.poissonMeasure c).prod
        (Measure.infinitePi fun _ : ℕ => e44 (d19 c k b)))) := by
  have := c33
  have : IsProbabilityMeasure (e83 c) := by unfold e83; infer_instance
  have : IsProbabilityMeasure (d72 c) := by unfold d72; infer_instance
  have : IsProbabilityMeasure (e44 (d19 c k b)) := by
    unfold e44; infer_instance
  let f (X : List ℕ → ℝ × ℝ × ℕ) := ((X []).1, d49 X k b)
  let T := Measure.infinitePi fun _ : ℕ => d72 c
  let V := Measure.infinitePi fun _ : ℕ => e44 (d19 c k b)
  have hf : MeasurePreserving f (d72 c)
      (e44 (d19 c k b)) := a94 c k b
  have hc : MeasurePreserving (fun (Z : ℕ → List ℕ → ℝ × ℝ × ℕ) i => f (Z i)) T V := by
    refine ⟨measurable_pi_iff.mpr fun i => hf.measurable.comp (measurable_pi_apply i), ?_⟩
    unfold T V
    rw [Measure.infinitePi_map_pi _ (fun _ => hf.measurable)]
    simp_rw [hf.map_eq]
  have hroot : MeasurePreserving Prod.snd (e83 c)
      (f89.prod (ProbabilityTheory.poissonMeasure c)) :=
    measurePreserving_snd
  exact (measurePreserving_prodAssoc f89 (ProbabilityTheory.poissonMeasure c) V).comp
    ((hroot.prod hc).comp (d25 (e83 c)))
lemma b95 (c : NNReal) (k : ℕ) (b : Bool) :
    (d19 c (k+1) b : ℝ) =
      e37 (c : ℝ) (d19 c k (!b) : ℝ) := by
  have := c33
  have : IsProbabilityMeasure (e83 c) := by unfold e83; infer_instance
  have : IsProbabilityMeasure (d72 c) := by unfold d72; infer_instance
  have : IsProbabilityMeasure (e44 (d19 c k (!b))) := by
    unfold e44; infer_instance
  let W := d72 c
  let f (X : List ℕ → ℝ × ℝ × ℕ) := ((X []).2.1, (X []).2.2,
    fun i => ((X [i]).1, d49 (fun s => X (i :: s)) k (!b)))
  have hf := b94 c k (!b)
  have he : {X | d49 X (k+1) b = true} = f ⁻¹' d59 := by
    ext X
    simp [d49, f, d59, c85,
      e96, d23]
  change (W {X | d49 X (k+1) b = true}).toReal = _
  rw [he, ← Measure.map_apply hf.measurable a28, hf.map_eq,
    b19, ENNReal.toReal_ofReal (c82 _ _).le]
lemma a74 (k : ℕ) :
    ∀ X, d49 X k false = true → d49 X k true = true := by
  induction k with
  | zero => simp [d49]
  | succ k ih =>
    intro X h
    simp only [d49, Bool.not_false, Bool.not_true, decide_eq_true_eq] at h ⊢
    intro i hi hb
    exact h i hi ⟨hb.1, ih _ hb.2⟩
lemma a17 (k : ℕ) :
    (∀ X, d49 X k false = true → d49 X (k+1) false = true) ∧
      (∀ X, d49 X (k+1) true = true → d49 X k true = true) := by
  induction k with
  | zero => simp only [d49, Bool.false_eq_true, false_implies, implies_true, and_self]
  | succ k ih =>
    constructor <;> intro X h
    · rw [d49, decide_eq_true_eq] at h ⊢
      simp only [Bool.not_false] at h ⊢
      intro i hi hb
      exact h i hi ⟨hb.1, ih.2 _ hb.2⟩
    · rw [d49, decide_eq_true_eq] at h ⊢
      simp only [Bool.not_true] at h ⊢
      intro i hi hb
      exact h i hi ⟨hb.1, ih.1 _ hb.2⟩
lemma b7 (c : NNReal) {j k : ℕ} {b d : Bool}
    (h : ∀ X, d49 X j b = true → d49 X k d = true) :
    (d19 c j b : ℝ) ≤ (d19 c k d : ℝ) := by
  have := c33
  have : IsProbabilityMeasure (e83 c) := by unfold e83; infer_instance
  have : IsProbabilityMeasure (d72 c) := by unfold d72; infer_instance
  change ((d72 c) {X | d49 X j b = true}).toReal ≤
    ((d72 c) {X | d49 X k d = true}).toReal
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact measure_mono fun X hx => h X hx
lemma a54 (c : NNReal) :
    Monotone (fun k => (d19 c k false : ℝ)) ∧
      Antitone (fun k => (d19 c k true : ℝ)) ∧
      ∀ k, 0 ≤ (d19 c k false : ℝ) ∧
        (d19 c k false : ℝ) ≤ (d19 c k true : ℝ) ∧
        (d19 c k true : ℝ) ≤ 1 := by
  exact ⟨monotone_nat_of_le_succ fun k => b7 c (a17 k).1,
    antitone_nat_of_succ_le fun k => b7 c (a17 k).2,
    fun k => ⟨(d19 c k false).2.1,
      b7 c (a74 k),
      (d19 c k true).2.2⟩⟩
lemma a22 (c : NNReal) (hc : 0 < (c : ℝ)) :
    Tendsto (fun k => (d19 c k true : ℝ) -
      (d19 c k false : ℝ)) atTop (𝓝 0) := by
  obtain ⟨hL, hB, hunit⟩ := a54 c
  exact b36 hc _ _ hL hB hunit
    (fun k => ⟨b95 c k false, b95 c k true⟩)
lemma a41 (c : NNReal) (k : ℕ) :
    ((d72 c) {X | d49 X k false ≠ d49 X k true}).toReal =
      (d19 c k true : ℝ) - (d19 c k false : ℝ) := by
  have := c33
  have : IsProbabilityMeasure (e83 c) := by unfold e83; infer_instance
  have : IsProbabilityMeasure (d72 c) := by unfold d72; infer_instance
  let W := d72 c
  let L : Set (List ℕ → ℝ × ℝ × ℕ) := {X | d49 X k false = true}
  let B : Set (List ℕ → ℝ × ℝ × ℕ) := {X | d49 X k true = true}
  have hL : MeasurableSet L := a26 k false (measurableSet_singleton _)
  have hsub : L ⊆ B := fun X => a74 k X
  have he : {X | d49 X k false ≠ d49 X k true} = B \ L := by
    ext X
    change _ ↔ (d49 X k true = true ∧ d49 X k false ≠ true)
    have hh := a74 k X
    cases h₁ : d49 X k false <;> cases h₂ : d49 X k true <;>
      simp_all
  change (W _).toReal = (W B).toReal - (W L).toReal
  rw [he, measure_sdiff hsub hL.nullMeasurableSet (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _)]
noncomputable def c43 {n : ℕ} (P : Profile n) (A : Admissibility n)
    (k : ℕ) : Finset (Fin n × Fin n) := by
  classical
  let b := f17 (c31 P A) k
  exact Finset.univ.filter fun e => A e ∧
    (¬ (b.1 (.inl e) ↔ b.2 (.inl e)) ∨ ¬ (b.1 (.inr e) ↔ b.2 (.inr e)))
lemma a13 {n : ℕ} {P : Profile n} {A : Admissibility n}
    {M N : PartialMatching n} (hM : IsPartialStable P A M) (hN : IsPartialStable P A N)
    (k : ℕ) {m w : Fin n} (hMew : (m,w) ∈ M.pairs) (hNew : (m,w) ∉ N.pairs) :
    (m,w) ∈ c43 P A k := by
  classical
  let b := f17 (c31 P A) k
  have ha := hM.1 _ hMew
  have hMb := (e90 _ (c94 hM)).2.2 k
  have hNb := (e90 _ (c94 hN)).2.2 k
  have hMm := ((f28 hM m w).2.2 ha).mp hMew
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ha, ?_⟩
  change ¬ (b.1 (.inl (m,w)) ↔ b.2 (.inl (m,w))) ∨
    ¬ (b.1 (.inr (m,w)) ↔ b.2 (.inr (m,w)))
  by_contra! h
  refine hNew (((f28 hN m w).2.2 ha).mpr ⟨?_, ?_⟩)
  · exact hNb.1 (.inl (m,w)) (h.1.mpr (hMb.2 (.inl (m,w)) hMm.1))
  · exact hNb.1 (.inr (m,w)) (h.2.mpr (hMb.2 (.inr (m,w)) hMm.2))
lemma a20 {n : ℕ} {P : Profile n} {A : Admissibility n}
    {M N : PartialMatching n} (hM : IsPartialStable P A M) (hN : IsPartialStable P A N)
    (k : ℕ) {m : Fin n} (hm : m ∉ (c43 P A k).image Prod.fst) (w : Fin n) :
    (m,w) ∈ M.pairs ↔ (m,w) ∈ N.pairs := by
  classical
  constructor
  · intro h
    by_contra hn
    exact hm (Finset.mem_image.mpr ⟨(m,w), a13 hM hN k h hn, rfl⟩)
  · intro h
    by_contra hn
    exact hm (Finset.mem_image.mpr ⟨(m,w), a13 hN hM k h hn, rfl⟩)
def e10 {n : ℕ} (P : Profile n) (A : Admissibility n)
    (M : PartialMatching n) (m : Fin n) : ℕ :=
  ∑ w, if (m,w) ∈ M.pairs then wifeRank P A m w else 0
lemma a66 {n : ℕ} {P : Profile n} {A : Admissibility n}
    {M : PartialMatching n} (hM : IsPartialStable P A M) (m : Fin n) :
    e10 P A M m ≤ e0 A m := by
  unfold e10
  by_cases hm : ∃ w, (m,w) ∈ M.pairs
  · obtain ⟨w, hw⟩ := hm
    rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _) ?_, if_pos hw]
    · exact d21 P A (hM.1 _ hw)
    · intro v _ hv
      apply if_neg
      intro h
      exact hv (congrArg Prod.snd (M.left_inj h hw rfl))
  · push Not at hm
    simp [hm]
lemma c14 {n : ℕ} (P : Profile n) (A : Admissibility n)
    (M : PartialMatching n) :
    totalWifeRank P A M = ∑ m, e10 P A M m := by
  classical
  unfold totalWifeRank e10
  rw [← Finset.sum_product' Finset.univ Finset.univ
      (fun m w => if (m,w) ∈ M.pairs then wifeRank P A m w else 0),
    Finset.univ_product_univ, ← Finset.sum_filter]
  simp
def f16 {n : ℕ} (A : Admissibility n) (D : ℕ) : ℕ :=
  ∑ m, if D < e0 A m then e0 A m else 0
lemma a73 {n : ℕ} {P : Profile n} {A : Admissibility n}
    {M N : PartialMatching n} (hM : IsPartialStable P A M) (hN : IsPartialStable P A N)
    (k D : ℕ) :
    |(totalWifeRank P A M : ℝ) - totalWifeRank P A N| ≤
      (D * (c43 P A k).card + f16 A D : ℕ) := by
  classical
  let U := c43 P A k
  let S := U.image Prod.fst
  let d := e0 A
  have he (m : Fin n) :
      |(e10 P A M m : ℝ) - e10 P A N m| ≤
        (if m ∈ S then (D : ℝ) else 0) + (if D < d m then (d m : ℝ) else 0) := by
    by_cases hm : m ∈ S
    · have hM' : (e10 P A M m : ℝ) ≤ (d m : ℝ) :=
        Nat.cast_le.mpr (a66 hM m)
      have hN' : (e10 P A N m : ℝ) ≤ (d m : ℝ) :=
        Nat.cast_le.mpr (a66 hN m)
      have hM₀ : 0 ≤ (e10 P A M m : ℝ) := by positivity
      have hN₀ : 0 ≤ (e10 P A N m : ℝ) := by positivity
      have habs : |(e10 P A M m : ℝ) - e10 P A N m| ≤ (d m : ℝ) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      apply habs.trans
      by_cases hD : D < d m
      · simp [hm, hD]
      · simpa [hm, hD] using (Nat.cast_le.mpr (Nat.le_of_not_gt hD) : (d m : ℝ) ≤ D)
    · have h := a20 hM hN k hm
      have heq : e10 P A M m = e10 P A N m := by
        unfold e10
        exact Finset.sum_congr rfl fun w _ => if_congr (h w) rfl rfl
      rw [heq, sub_self, abs_zero]
      exact add_nonneg (by simp [hm]) (by split <;> positivity)
  have hcard : S.card ≤ U.card := Finset.card_image_le
  have H : ∑ m, (if m ∈ S then (D : ℝ) else 0) = (D : ℝ) * S.card := by
    rw [← Finset.sum_filter]
    simp [mul_comm]
  rw [c14, c14]
  push_cast
  calc
    _ ≤ ∑ m, |(e10 P A M m : ℝ) - e10 P A N m| := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m, ((if m ∈ S then (D : ℝ) else 0) + (if D < d m then (d m : ℝ) else 0)) :=
      Finset.sum_le_sum fun m _ => he m
    _ = (D : ℝ) * S.card + f16 A D := by
      rw [Finset.sum_add_distrib, H]
      simp [f16, d, Nat.cast_sum, apply_ite Nat.cast]
    _ ≤ _ := by gcongr
noncomputable def d89 {n : ℕ} (P : Profile n) (A : Admissibility n) : ENNReal :=
  ⨆ M : {M : PartialMatching n // IsPartialStable P A M},
    ⨆ N : {N : PartialMatching n // IsPartialStable P A N},
      ENNReal.ofReal |(totalWifeRank P A M.val : ℝ) - totalWifeRank P A N.val|
lemma c36 {n : ℕ} (P : Profile n) (A : Admissibility n) (k D : ℕ) :
    d89 P A ≤ (D * (c43 P A k).card + f16 A D : ℕ) := by
  refine iSup_le fun M => iSup_le fun N => ?_
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal
    (a73 M.2 N.2 k D)
lemma c72 {n : ℕ} (p : unitInterval) (a b : Fin n × Fin n) :
    marketLaw n p {ω | ω.2 a ∧ ω.2 b} =
      ENNReal.ofReal (p : ℝ) ^ (if a = b then 1 else 2) := by
  have he : {ω : Profile n × Admissibility n | ω.2 a ∧ ω.2 b} =
      (Set.univ : Set (Profile n)) ×ˢ e26 {a,b} := by
    ext ω
    simp [e26]
  rw [he, marketLaw, Measure.prod_prod, measure_univ, one_mul]
  change g12 p (e26 {a,b}) = _
  rw [b98]
  by_cases hab : a = b
  · simp [hab]
  · simp [hab, Finset.card_insert_of_notMem]
lemma d36 {n : ℕ} (A : Admissibility n) (m : Fin n) :
    (e0 A m : ENNReal)^2 =
      ∑ w : Fin n, ∑ v : Fin n, if A (m,w) ∧ A (m,v) then 1 else 0 := by
  have hd : (e0 A m : ENNReal) =
      ∑ w : Fin n, if A (m,w) then 1 else 0 := by
    simp [e0]
  rw [hd, pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro v _
  by_cases hw : A (m,w) <;> by_cases hv : A (m,v) <;> simp [hw,hv]
lemma a51 {n : ℕ} (p : unitInterval) (m : Fin n) :
    (∫⁻ ω : Profile n × Admissibility n, (e0 ω.2 m : ENNReal)^2 ∂marketLaw n p) ≤
      (n : ENNReal) * ENNReal.ofReal (p : ℝ) + ((n : ENNReal) * ENNReal.ofReal (p : ℝ))^2 := by
  classical
  let μ := marketLaw n p
  let q := ENNReal.ofReal (p : ℝ)
  let E (w v : Fin n) : Set (Profile n × Admissibility n) := {ω | ω.2 (m,w) ∧ ω.2 (m,v)}
  let f (w v : Fin n) := (E w v).indicator (1 : (Profile n × Admissibility n) → ENNReal)
  have hf (w v : Fin n) : Measurable (f w v) := Measurable.of_discrete
  have hsum (ω : Profile n × Admissibility n) :
      (e0 ω.2 m : ENNReal)^2 = ∑ w, ∑ v, f w v ω := by
    rw [d36]
    simp only [f, E, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  have hmass (w v : Fin n) : μ (E w v) ≤ (if w = v then q else 0) + q^2 := by
    rw [show μ (E w v) = q ^ (if (m,w) = (m,v) then 1 else 2) from
      c72 p (m,w) (m,v)]
    by_cases h : w = v <;> simp [h]
  simp_rw [hsum]
  rw [lintegral_finsetSum (f := fun w ω => ∑ v, f w v ω) _
    (fun w _ => Finset.measurable_sum _ fun v _ => hf w v)]
  calc
    _ = ∑ w, ∑ v, μ (E w v) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [lintegral_finsetSum (f := f w) _ (fun v _ => hf w v)]
      exact Finset.sum_congr rfl fun v _ => lintegral_indicator_one MeasurableSet.of_discrete
    _ ≤ ∑ w : Fin n, ∑ v : Fin n, ((if w = v then q else 0) + q^2) :=
      Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun v _ => hmass w v
    _ = _ := by
      simp [Finset.sum_add_distrib, nsmul_eq_mul, q]
      ring
lemma c22 (D d : ℕ) (hD : 0 < D) :
    (if D < d then (d : ENNReal) else 0) ≤ (d : ENNReal)^2 / D := by
  by_cases h : D < d
  · rw [if_pos h]
    apply (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hD.ne')) (Or.inl (ENNReal.natCast_ne_top D))).2
    rw [pow_two]
    gcongr
  · simp [h]
lemma b77 {n : ℕ} (p : unitInterval) (D : ℕ) (hD : 0 < D)
    (C : ENNReal) (hC : (n : ENNReal) * ENNReal.ofReal (p : ℝ) ≤ C) :
    (∫⁻ ω : Profile n × Admissibility n, (f16 ω.2 D : ENNReal) ∂marketLaw n p) ≤
      (n : ENNReal) * (C + C^2) / D := by
  classical
  let μ := marketLaw n p
  let f (m : Fin n) (ω : Profile n × Admissibility n) : ENNReal :=
    if D < e0 ω.2 m then (e0 ω.2 m : ENNReal) else 0
  let g (m : Fin n) (ω : Profile n × Admissibility n) : ENNReal := (e0 ω.2 m : ENNReal)^2
  have hsum (ω : Profile n × Admissibility n) :
      (f16 ω.2 D : ENNReal) = ∑ m, f m ω := by simp [f, f16, Nat.cast_sum, apply_ite Nat.cast]
  have hmarkov (m : Fin n) : (∫⁻ ω, f m ω ∂μ) ≤ (C + C^2) / D := calc
    _ ≤ ∫⁻ ω, g m ω / D ∂μ := lintegral_mono fun ω => c22 D _ hD
    _ = (∫⁻ ω, g m ω ∂μ) / D := by simp [div_eq_mul_inv, lintegral_mul_const _ Measurable.of_discrete]
    _ ≤ _ := by
      gcongr
      exact (a51 p m).trans (add_le_add hC (pow_le_pow_left' hC 2))
  simp_rw [hsum]
  rw [lintegral_finsetSum _ (fun _ _ => Measurable.of_discrete)]
  calc
    _ ≤ ∑ _m : Fin n, (C + C^2) / D := Finset.sum_le_sum fun m _ => hmarkov m
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_assoc]
lemma b71 {n : ℕ} (P : Profile n) (A : Admissibility n) :
    d89 P A ≠ ⊤ := by
  exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (c36 P A 0 0)
lemma a16 {n : ℕ} {P : Profile n} {A : Admissibility n}
    {M N : PartialMatching n} (hM : IsPartialStable P A M) (hN : IsPartialStable P A N) :
    |(totalWifeRank P A M : ℝ) - totalWifeRank P A N| ≤ (d89 P A).toReal := by
  have h : ENNReal.ofReal |(totalWifeRank P A M : ℝ) - totalWifeRank P A N| ≤ d89 P A := by
    unfold d89
    exact le_iSup_of_le ⟨M,hM⟩ (le_iSup_of_le ⟨N,hN⟩ le_rfl)
  simpa using ENNReal.toReal_mono (b71 P A) h
lemma a75 {n : ℕ} (p : unitInterval) (k D : ℕ) (hD : 0 < D)
    (C : ENNReal) (hC : (n : ENNReal) * ENNReal.ofReal (p : ℝ) ≤ C) :
    (∫⁻ ω : Profile n × Admissibility n, d89 ω.1 ω.2 ∂marketLaw n p) ≤
      D * (∫⁻ ω : Profile n × Admissibility n,
        ((c43 ω.1 ω.2 k).card : ENNReal) ∂marketLaw n p) +
      (n : ENNReal) * (C + C^2) / D := by
  let μ := marketLaw n p
  let f (ω : Profile n × Admissibility n) : ENNReal := (c43 ω.1 ω.2 k).card
  let g (ω : Profile n × Admissibility n) : ENNReal := f16 ω.2 D
  have hf : Measurable f := Measurable.of_discrete
  have hp (ω : Profile n × Admissibility n) :
      d89 ω.1 ω.2 ≤ (D : ENNReal) * f ω + g ω := by
    simpa only [Nat.cast_add, Nat.cast_mul, f, g] using c36 ω.1 ω.2 k D
  calc
    _ ≤ ∫⁻ ω, (D : ENNReal) * f ω + g ω ∂μ := lintegral_mono hp
    _ = (D : ENNReal) * (∫⁻ ω, f ω ∂μ) + ∫⁻ ω, g ω ∂μ := by
      have hDf : Measurable (fun ω => (D : ENNReal) * f ω) := measurable_const.mul hf
      rw [lintegral_add_left hDf, lintegral_const_mul _ hf]
    _ ≤ _ := add_le_add_right (b77 p D hD C hC) _
noncomputable def d50 {n : ℕ} (p : unitInterval)
    (ω : Profile n × Admissibility n) : ℝ :=
  (d89 ω.1 ω.2).toReal / Real.sqrt ((p : ℝ) * (n : ℝ)^3)
lemma c77 {n : ℕ} (p : unitInterval) :
    Real.sqrt ((p : ℝ) * (n : ℝ)^3) = n * Real.sqrt ((p : ℝ) * n) := by
  rw [show (p : ℝ) * (n : ℝ)^3 = (n : ℝ)^2 * ((p : ℝ) * n) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
lemma a50 {n : ℕ} (p : unitInterval) (hn : 0 < n)
    (hp : 0 < (p : ℝ)) {v : ℝ} (hv : 0 < v) :
    marketLaw n p {ω | v ≤ d50 p ω} ≤
      (∫⁻ ω : Profile n × Admissibility n, d89 ω.1 ω.2 ∂marketLaw n p) /
        ENNReal.ofReal (v * Real.sqrt ((p : ℝ) * (n : ℝ)^3)) := by
  let s := Real.sqrt ((p : ℝ) * (n : ℝ)^3)
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hp (pow_pos (Nat.cast_pos.mpr hn) _))
  let f (ω : Profile n × Admissibility n) := d89 ω.1 ω.2
  change marketLaw n p {ω | v ≤ d50 p ω} ≤ (∫⁻ ω, f ω ∂marketLaw n p) / ENNReal.ofReal (v*s)
  calc
    _ ≤ marketLaw n p {ω | ENNReal.ofReal (v*s) ≤ f ω} := by
      apply measure_mono
      intro ω hω
      have h := ENNReal.ofReal_le_ofReal ((le_div_iff₀ hs).mp hω)
      simpa [f, ENNReal.ofReal_toReal (b71 ω.1 ω.2)] using h
    _ ≤ _ := meas_ge_le_lintegral_div Measurable.of_discrete.aemeasurable
      (ENNReal.ofReal_pos.mpr (mul_pos hv hs)).ne' ENNReal.ofReal_ne_top
def e73 {n : ℕ} (s t : Finset (Fin n)) : Set (Profile n × Admissibility n) :=
  {ω | ∀ m ∈ s, ∀ w ∈ t, ¬ ω.2 (m,w)}
lemma d48 {n : ℕ} (M : PartialMatching n) :
    (Finset.univ \ M.pairs.image Prod.fst).card = n - M.pairs.card ∧
      (Finset.univ \ M.pairs.image Prod.snd).card = n - M.pairs.card := by
  constructor
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injOn M.left_inj]
    simp
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injOn M.right_inj]
    simp
lemma c30 {n : ℕ} {P : Profile n} {A : Admissibility n} {M : PartialMatching n}
    (hM : IsPartialStable P A M) :
    (P,A) ∈ e73 (Finset.univ \ M.pairs.image Prod.fst)
      (Finset.univ \ M.pairs.image Prod.snd) := by
  intro m hm w hw hA
  refine hM.2 m w ⟨hA, fun v hv => ?_, fun u hu => ?_⟩
  · exact False.elim ((Finset.mem_sdiff.mp hm).2 (Finset.mem_image_of_mem _ hv))
  · exact False.elim ((Finset.mem_sdiff.mp hw).2 (Finset.mem_image_of_mem _ hu))
lemma c96 {n : ℕ} (p : unitInterval) (s t : Finset (Fin n)) :
    marketLaw n p (e73 s t) =
      ENNReal.ofReal (1 - (p : ℝ)) ^ (s.card * t.card) := by
  classical
  let R := s ×ˢ t
  let F : Fin n × Fin n → Set Bool := fun e => if e ∈ R then {false} else Set.univ
  have hE : e73 s t = (Set.univ : Set (Profile n)) ×ˢ Set.univ.pi F := by
    ext ⟨P,A⟩
    simp only [e73, Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_pi, forall_const]
    constructor
    · intro h e
      by_cases he : e ∈ R
      · have hm := Finset.mem_product.mp he
        simp [F, he, Bool.eq_false_iff.mpr (h e.1 hm.1 e.2 hm.2)]
      · simp [F, he]
    · intro h m hm w hw
      have he : (m,w) ∈ R := Finset.mem_product.mpr ⟨hm,hw⟩
      simpa [F, he] using h (m,w)
  rw [hE, marketLaw, Measure.prod_prod, measure_univ, one_mul]
  change (Measure.pi fun _ : Fin n × Fin n =>
    ProbabilityTheory.bernoulliMeasure true false p) (Set.univ.pi F) = _
  rw [Measure.pi_pi, ← Finset.card_product]
  calc
    _ = ∏ e : Fin n × Fin n, if e ∈ R then ENNReal.ofReal (1 - (p : ℝ)) else 1 := by
      apply Finset.prod_congr rfl
      intro e _
      by_cases he : e ∈ R
      · simp [F, he, unitInterval.toNNReal, ENNReal.ofReal,
          Real.toNNReal_of_nonneg (sub_nonneg.mpr p.2.2)]
        rfl
      · simp [F, he]
    _ = _ := by rw [Finset.prod_ite_mem_eq]; simp [R]
def e97 {n : ℕ} (b : ℝ) : Set (Profile n × Admissibility n) :=
  {ω | ∃ M : PartialMatching n, IsPartialStable ω.1 ω.2 M ∧ b < ((n - M.pairs.card : ℕ) : ℝ)}
lemma c16 {n : ℕ} (b : ℝ) :
    e97 (n := n) b ⊆ ⋃ (st : Finset (Fin n) × Finset (Fin n)),
      if b < (st.1.card : ℝ) ∧ b < (st.2.card : ℝ) then e73 st.1 st.2 else ∅ := by
  intro ω hω
  obtain ⟨M, hM, hb⟩ := hω
  let s := Finset.univ \ M.pairs.image Prod.fst
  let t := Finset.univ \ M.pairs.image Prod.snd
  apply Set.mem_iUnion.mpr
  refine ⟨(s,t), ?_⟩
  have h := d48 M
  have hs : b < (s.card : ℝ) := by simpa only [s, h.1] using hb
  have ht : b < (t.card : ℝ) := by simpa only [t, h.2] using hb
  change ω ∈ (if b < (s.card : ℝ) ∧ b < (t.card : ℝ) then e73 s t else ∅)
  rw [if_pos (And.intro hs ht)]
  exact c30 hM
lemma d29 {n : ℕ} (p : unitInterval) (s t : Finset (Fin n))
    {b : ℝ} (hb : 0 ≤ b) (hs : b ≤ s.card) (ht : b ≤ t.card) :
    marketLaw n p (e73 s t) ≤ ENNReal.ofReal (Real.exp (-(p : ℝ)*b^2)) := by
  rw [c96, ← ENNReal.ofReal_pow (sub_nonneg.mpr p.2.2)]
  apply ENNReal.ofReal_le_ofReal
  calc
    (1 - (p : ℝ))^(s.card * t.card) ≤ (Real.exp (-(p : ℝ)))^(s.card * t.card) :=
      pow_le_pow_left₀ (sub_nonneg.mpr p.2.2) (by linarith [Real.add_one_le_exp (-(p : ℝ))]) _
    _ = Real.exp (-(p : ℝ)*((s.card : ℝ)*(t.card : ℝ))) := by
      rw [← Real.exp_nat_mul, Nat.cast_mul]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have h := mul_le_mul hs ht hb (by positivity : (0 : ℝ) ≤ s.card)
      rw [pow_two]
      exact mul_le_mul_of_nonpos_left h (neg_nonpos.mpr p.2.1))
lemma c45 {n : ℕ} (p : unitInterval) {b : ℝ} (hb : 0 ≤ b) :
    marketLaw n p (e97 b) ≤
      ENNReal.ofReal (Real.exp ((n : ℝ)*Real.log 4 - (p : ℝ)*b^2)) := by
  classical
  let E (st : Finset (Fin n) × Finset (Fin n)) :=
    if b < (st.1.card : ℝ) ∧ b < (st.2.card : ℝ) then e73 st.1 st.2 else ∅
  have hcard : Fintype.card (Finset (Fin n) × Finset (Fin n)) = 4^n := by
    simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, ← mul_pow]
    norm_num
  calc
    _ ≤ marketLaw n p (⋃ st, E st) := measure_mono (c16 b)
    _ ≤ ∑ st, marketLaw n p (E st) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _st : Finset (Fin n) × Finset (Fin n),
        ENNReal.ofReal (Real.exp (-(p : ℝ)*b^2)) := by
      apply Finset.sum_le_sum
      intro st _
      dsimp [E]
      split
      · rename_i h
        exact d29 p _ _ hb h.1.le h.2.le
      · simp
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow, Nat.cast_ofNat, Real.exp_sub,
        Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4), neg_mul, Real.exp_neg, div_eq_mul_inv]
lemma d51 {n : ℕ} (p : unitInterval) (hc : 0 < (p : ℝ) * n) :
    (p : ℝ) * ((n : ℝ) * ((p : ℝ)*n) ^ (-(1/4 : ℝ)))^2 =
      (n : ℝ) * Real.sqrt ((p : ℝ)*n) := by
  let c : ℝ := (p : ℝ)*n
  have hc' : 0 < c := hc
  have hpow : (c ^ (-(1/4 : ℝ)))^2 = c ^ (-(1/2 : ℝ)) := by
    rw [← Real.rpow_mul_natCast hc'.le]
    norm_num
  have hs : c * c ^ (-(1/2 : ℝ)) = Real.sqrt c := by
    rw [show c * c ^ (-(1/2 : ℝ)) = c ^ (1 : ℝ) * c ^ (-(1/2 : ℝ)) by rw [Real.rpow_one], ← Real.rpow_add hc', Real.sqrt_eq_rpow]
    norm_num
  calc
    _ = (n : ℝ) * (c * c ^ (-(1/2 : ℝ))) := by
      change (p : ℝ)*((n : ℝ)*c ^ (-(1/4 : ℝ)))^2 = _
      rw [mul_pow, hpow]
      dsimp [c]
      ring
    _ = _ := by rw [hs]
lemma e17 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ∀ i, unitInterval)
    (hc : Tendsto (fun i => (p i : ℝ) * (ns i : ℝ)) atTop atTop) :
    Tendsto (fun i => marketLaw (ns i) (p i) (e97
      ((ns i : ℝ) * ((p i : ℝ) * (ns i : ℝ)) ^ (-(1/4 : ℝ))))) atTop (𝓝 0) := by
  let c (i : ℕ) : ℝ := (p i : ℝ) * (ns i : ℝ)
  have hs : Tendsto (fun i => Real.sqrt (c i)) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow, c, Function.comp_def] using (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hc
  have ht : Tendsto (fun i => (ns i : ℝ) * (Real.sqrt (c i) - Real.log 4)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hns).atTop_mul_atTop₀
      (tendsto_atTop_add_const_right _ _ hs)
  have he : Tendsto (fun i => ENNReal.ofReal (Real.exp (-((ns i : ℝ) *
      (Real.sqrt (c i) - Real.log 4))))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he (.of_forall fun _ => bot_le) ?_
  filter_upwards [hc.eventually_ge_atTop 1] with i hi
  have hcpos : 0 < c i := lt_of_lt_of_le (by norm_num) hi
  refine (c45 (p i) (by positivity)).trans_eq ?_
  rw [d51 (p i) hcpos]
  congr 2
  ring
lemma b6 {ns : ℕ → ℕ} (p : ∀ i, unitInterval)
    (hc : Tendsto (fun i => (p i : ℝ) * (ns i : ℝ)) atTop atTop) :
    ∀ᶠ i in atTop, ∀ M : PartialMatching (ns i),
      ((ns i - M.pairs.card : ℕ) : ℝ) ≤
        (ns i : ℝ) * ((p i : ℝ) * (ns i : ℝ)) ^ (-(1/4 : ℝ)) →
      ns i ≤ 2 * M.pairs.card := by
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hc
  filter_upwards [(tendsto_order.mp ht).2 (1/2) (by norm_num)] with i hi M hm
  have hc' : M.pairs.card ≤ ns i := by
    simpa [Finset.card_image_of_injOn M.left_inj] using Finset.card_le_univ (M.pairs.image Prod.fst)
  change ((p i : ℝ) * (ns i : ℝ)) ^ (-(1/4 : ℝ)) < 1 / 2 at hi
  have hmul := mul_le_mul_of_nonneg_left hi.le (show (0 : ℝ) ≤ ns i by positivity)
  rw [Nat.cast_sub hc'] at hm
  exact_mod_cast (show (ns i : ℝ) ≤ 2 * (M.pairs.card : ℝ) by linarith only [hm, hmul])
noncomputable def e91 {Ω : Type*} (E : Set Ω) (ω : Ω) : ℝ :=
  E.indicator (fun _ => 1) ω
lemma d14 {Ω : Type*} (E : Set Ω) (ω : Ω) :
    e91 E ω ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  by_cases h : ω ∈ E <;> simp [e91, h]
lemma f25 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E) (l : ℝ) :
    ProbabilityTheory.mgf (e91 E) μ l = 1 + μ.real E * (Real.exp l - 1) := by
  classical
  have heq : (fun ω => Real.exp (l * e91 E ω)) =
      (fun ω => (1 : ℝ) + E.indicator (fun _ => Real.exp l - 1) ω) := by
    funext ω
    by_cases h : ω ∈ E <;> simp [e91, h]
  rw [ProbabilityTheory.mgf, heq, integral_add (integrable_const _)
    ((integrable_const _).indicator hE), integral_const,
    integral_indicator hE, setIntegral_const]
  simp [measureReal_def, smul_eq_mul]
lemma c44 (l : ℝ) (hl : |l| ≤ 1) :
    Real.exp l - 1 ≤ l + l^2 := by
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hl)).2
  linarith
lemma a78 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E) (l : ℝ) (hl : |l| ≤ 1) :
    ProbabilityTheory.mgf (e91 E) μ l ≤
      Real.exp (μ.real E * (l + l^2)) := by
  rw [f25 μ hE]
  calc
    _ ≤ 1 + μ.real E * (l + l^2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (c44 l hl) measureReal_nonneg) _
    _ ≤ _ := by linarith [Real.add_one_le_exp (μ.real E * (l + l^2))]
lemma d69 {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (I : Finset ι) (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (hind : ProbabilityTheory.iIndepFun (fun i ω => e91 (E i) ω) μ)
    (l : ℝ) (hl : |l| ≤ 1) :
    ProbabilityTheory.mgf (fun ω => ∑ i ∈ I, e91 (E i) ω) μ l ≤
      Real.exp ((∑ i ∈ I, μ.real (E i)) * (l + l^2)) := by
  have := hind.isProbabilityMeasure
  have hf (i : ι) : Measurable (e91 (E i)) :=
    measurable_const.indicator (hE i)
  have heq : (fun ω => ∑ i ∈ I, e91 (E i) ω) = ∑ i ∈ I, e91 (E i) := by
    ext ω
    simp only [Finset.sum_apply]
  rw [heq, hind.mgf_sum hf, Finset.sum_mul, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => ProbabilityTheory.mgf_nonneg)
    (fun i _ => a78 μ (hE i) l hl)
lemma b32 {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (I : Finset ι) (E : ι → Set Ω)
    (hE : ∀ i, MeasurableSet (E i)) (l : ℝ) :
    Integrable (fun ω => Real.exp (l * (∑ i ∈ I, e91 (E i) ω))) μ := by
  refine (integrable_const (Real.exp (|l| * I.card))).mono' ?_ ?_
  · exact ((Finset.measurable_sum I (fun i _ => measurable_const.indicator (hE i))).const_mul l).exp.aestronglyMeasurable
  · refine ae_of_all _ fun ω => ?_
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    have hS : 0 ≤ ∑ i ∈ I, e91 (E i) ω :=
      Finset.sum_nonneg fun i _ => (d14 (E i) ω).1
    calc
      _ ≤ |l| * (∑ i ∈ I, e91 (E i) ω) :=
        mul_le_mul_of_nonneg_right (le_abs_self l) hS
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa using Finset.sum_le_sum (s := I) (fun i _ => (d14 (E i) ω).2))
        (abs_nonneg _)
lemma d52 {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (I : Finset ι) (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (hind : ProbabilityTheory.iIndepFun (fun i ω => e91 (E i) ω) μ)
    (v l : ℝ) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    let a := ∑ i ∈ I, μ.real (E i)
    let S (ω : Ω) := ∑ i ∈ I, e91 (E i) ω
    μ.real {ω | a+v ≤ S ω} ≤ Real.exp (-l*v + a*l^2) ∧
      μ.real {ω | S ω ≤ a-v} ≤ Real.exp (-l*v + a*l^2) := by
  dsimp only
  have := hind.isProbabilityMeasure
  let a := ∑ i ∈ I, μ.real (E i)
  let S (ω : Ω) := ∑ i ∈ I, e91 (E i) ω
  have hb₁ := d69 μ I E hE hind l (by rw [abs_of_nonneg hl]; exact hl')
  have hb₂ := d69 μ I E hE hind (-l) (by rw [abs_neg, abs_of_nonneg hl]; exact hl')
  change μ.real {ω | a+v ≤ S ω} ≤ _ ∧ μ.real {ω | S ω ≤ a-v} ≤ _
  constructor
  · calc
      _ ≤ Real.exp (-l*(a+v)) * ProbabilityTheory.mgf S μ l :=
        ProbabilityTheory.measure_ge_le_exp_mul_mgf _ hl (b32 μ I E hE l)
      _ ≤ Real.exp (-l*(a+v)) * Real.exp (a*(l+l^2)) :=
        mul_le_mul_of_nonneg_left hb₁ (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · calc
      _ ≤ Real.exp (-(-l)*(a-v)) * ProbabilityTheory.mgf S μ (-l) :=
        ProbabilityTheory.measure_le_le_exp_mul_mgf _ (neg_nonpos.mpr hl)
          (b32 μ I E hE (-l))
      _ ≤ Real.exp (-(-l)*(a-v)) * Real.exp (a*((-l)+(-l)^2)) :=
        mul_le_mul_of_nonneg_left hb₂ (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
lemma e9 {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    let l := v / (2*(a+v))
    0 ≤ l ∧ l ≤ 1 ∧ -l*v+a*l^2 ≤ -v^2/(4*(a+v)) := by
  let l := v / (2*(a+v))
  have hd : 0 < 2*(a+v) := by positivity
  have hl : 0 ≤ l := (div_pos hv hd).le
  have hl' : l ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have ha' : a*l ≤ v/2 := by
    dsimp [l]
    rw [← mul_div_assoc, div_le_iff₀ hd]
    nlinarith only [sq_nonneg v]
  refine ⟨hl, hl', ?_⟩
  calc
    -l*v+a*l^2 = l*(a*l-v) := by ring
    _ ≤ l*(-(v/2)) := mul_le_mul_of_nonneg_left (by linarith only [ha']) hl
    _ = _ := by dsimp [l]; field_simp; ring
lemma e78 {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (I : Finset ι) (E : ι → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (hind : ProbabilityTheory.iIndepFun (fun i ω => e91 (E i) ω) μ)
    {v : ℝ} (hv : 0 < v) :
    let a := ∑ i ∈ I, μ.real (E i)
    μ {ω | v ≤ |(∑ i ∈ I, e91 (E i) ω)-a|} ≤
      ENNReal.ofReal (2 * Real.exp (-v^2/(4*(a+v)))) := by
  let a := ∑ i ∈ I, μ.real (E i)
  let S (ω : Ω) := ∑ i ∈ I, e91 (E i) ω
  let l := v / (2*(a+v))
  have := hind.isProbabilityMeasure
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  obtain ⟨hl, hl', hlam⟩ := e9 ha hv
  obtain ⟨hu, hd⟩ := d52 μ I E hE hind v l hl hl'
  have he : {ω | v ≤ |S ω-a|} = {ω | a+v ≤ S ω} ∪ {ω | S ω ≤ a-v} := by
    ext ω
    change v ≤ |S ω-a| ↔ a+v ≤ S ω ∨ S ω ≤ a-v
    rw [le_abs]
    constructor <;> intro h <;> rcases h with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  change μ {ω | v ≤ |S ω-a|} ≤ _
  rw [he, ← ofReal_measureReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  exact (measureReal_union_le _ _).trans
    (by linarith only [hu, hd, Real.exp_le_exp.mpr hlam])
lemma e81 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ 1 + (Real.exp 1 - 1) * t := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr ht1) ht0 (show (1-t)+t=1 by ring)
  simpa [smul_eq_mul, show 1-t+t*Real.exp 1 = 1+(Real.exp 1-1)*t by ring] using h
lemma c55 {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → ℝ)
    {s t : Finset ι} (h : s.card = t.card) :
    (∑ σ : Equiv.Perm ι, ∏ i ∈ s, y (σ i)) = ∑ σ : Equiv.Perm ι, ∏ i ∈ t, y (σ i) := by
  classical
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_map_finset_eq s t h
  rw [← hτ]
  simp only [Finset.prod_map, Equiv.toEmbedding_apply]
  exact (Equiv.sum_comp (Equiv.mulRight τ) (fun σ : Equiv.Perm ι => ∏ i ∈ s, y (σ i))).symm
lemma c24 {m : ℕ} (hm : 0 < m) (y : Fin m → ℝ) (hy : ∀ i, 0 ≤ y i)
    (s : Finset (Fin m)) :
    (∑ σ : Equiv.Perm (Fin m), ∏ i ∈ s, y (σ i)) ≤
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ((∑ i, y i)/m)^s.card := by
  classical
  let P := (Finset.univ : Finset (Fin m)).powersetCard s.card
  let A := ((∑ i, y i)/m)^s.card
  let C : ℝ := m.choose s.card
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast Nat.choose_pos (card_finset_fin_le s)
  apply (mul_le_mul_iff_right₀ hC).mp
  have hP : (P.card : ℝ) = C := by simp [P, C]
  calc
    _ = ∑ t ∈ P, ∑ σ : Equiv.Perm (Fin m), ∏ i ∈ t, y (σ i) := by
      rw [Finset.sum_congr rfl (fun t ht => (c55 y ((Finset.mem_powersetCard.mp ht).2))),
        Finset.sum_const, nsmul_eq_mul, hP, mul_comm]
    _ = ∑ σ : Equiv.Perm (Fin m), f90 s.card (y ∘ σ) := Finset.sum_comm
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), C * A := by
      apply Finset.sum_le_sum
      intro σ _
      have h := g13 hm s.card (y ∘ σ) (fun i => hy (σ i))
      have he : ∑ i, (y ∘ σ) i = ∑ i, y i := Equiv.sum_comp σ y
      rwa [he] at h
    _ = _ := by simp [A, Finset.sum_const, nsmul_eq_mul, mul_assoc, mul_left_comm, mul_comm]
lemma b52 {m : ℕ} (hm : 0 < m) (a y : Fin m → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hy : ∀ i, 0 ≤ y i) :
    (∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, (1 + a i * y (σ i))) ≤
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ∏ i : Fin m, (1+a i*((∑ j, y j)/m)) := by
  classical
  let A := (∑ j, y j)/(m : ℝ)
  let C : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let P := (Finset.univ : Finset (Fin m)).powerset
  calc
    _ = ∑ s ∈ P, (∏ i ∈ s, a i) * (∑ σ : Equiv.Perm (Fin m), ∏ i ∈ s, y (σ i)) := by
      simp_rw [Finset.prod_one_add, Finset.prod_mul_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun s _ => (Finset.mul_sum _ _ _).symm)
    _ ≤ ∑ s ∈ P, (∏ i ∈ s, a i) * (C * A^s.card) := by
      exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (c24 hm y hy s) (Finset.prod_nonneg fun i _ => ha i)
    _ = C * ∏ i : Fin m, (1+a i*A) := by
      rw [Finset.prod_one_add, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      ring
lemma e82 {p : ℝ} {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (p*v) ≤ 1 + (Real.exp p - 1) * v := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ p)
    (sub_nonneg.mpr hv.2) hv.1 (show (1-v)+v=1 by ring)
  simpa [smul_eq_mul, mul_comm v p,
    show 1-v+v*Real.exp p = 1+(Real.exp p-1)*v by ring] using h
lemma c81 {m : ℕ} (hm : 0 < m) (p : unitInterval) (x y : Fin m → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) :
    (∑ σ : Equiv.Perm (Fin m), Real.exp ((p : ℝ) * ∑ i : Fin m, x i * y (σ i))) ≤
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
      Real.exp ((Real.exp 1-1) * (p : ℝ) * (∑ i, x i) * (∑ i, y i) / m) := by
  let a (i : Fin m) := (Real.exp (p : ℝ)-1)*x i
  let A := (∑ i, y i)/(m : ℝ)
  let C : ℝ := Fintype.card (Equiv.Perm (Fin m))
  have he : 0 ≤ Real.exp (p : ℝ)-1 := by
    rw [sub_nonneg, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr p.2.1
  have ha (i : Fin m) : 0 ≤ a i := mul_nonneg he (hx i).1
  have hA : 0 ≤ A := div_nonneg (Finset.sum_nonneg fun i _ => (hy i).1) (by positivity)
  have hp : Real.exp (p : ℝ)-1 ≤ (Real.exp 1-1)*(p : ℝ) := by
    linarith only [e81 p.2.1 p.2.2]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, (1+a i*y (σ i)) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Finset.mul_sum, Real.exp_sum]
      apply Finset.prod_le_prod (fun _ _ => Real.exp_nonneg _)
      intro i _
      have hxy : x i*y (σ i) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg (hx i).1 (hy (σ i)).1,
          (mul_le_of_le_one_right (hx i).1 (hy (σ i)).2).trans (hx i).2⟩
      simpa only [a, mul_assoc] using e82 (p := (p : ℝ)) hxy
    _ ≤ C * ∏ i : Fin m, (1+a i*A) :=
      b52 hm a y ha (fun i => (hy i).1)
    _ ≤ C * Real.exp (∑ i : Fin m, a i*A) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_sum]
      exact Finset.prod_le_prod (fun i _ => add_nonneg zero_le_one (mul_nonneg (ha i) hA))
        (fun i _ => by linarith only [Real.add_one_le_exp (a i*A)])
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      calc
        _ = (Real.exp (p : ℝ)-1) * ((∑ i, x i)*A) := by
          simp only [a, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
        _ ≤ ((Real.exp 1-1)*(p : ℝ))*((∑ i, x i)*A) :=
          mul_le_mul_of_nonneg_right hp (mul_nonneg (Finset.sum_nonneg fun i _ => (hx i).1) hA)
        _ = _ := by dsimp [A]; ring
lemma c70 (m : ℕ) :
    ∀ᵐ y ∂Measure.pi (fun _ : Fin m => f89),
      ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := by
  have := c33
  refine ae_all_iff.mpr fun i => ?_
  exact (measurePreserving_eval (fun _ : Fin m => f89) i).quasiMeasurePreserving.ae
    (ae_restrict_mem measurableSet_Icc)
lemma c15 (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    MeasurePreserving (fun y : Fin m → ℝ => y ∘ σ)
      (Measure.pi fun _ : Fin m => f89) (Measure.pi fun _ : Fin m => f89) := by
  have := c33
  have h := measurePreserving_piCongrLeft (fun _ : Fin m => f89) σ.symm
  convert h using 1
  funext y i
  simpa [Function.comp_def] using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) σ.symm y (σ i)).symm
lemma a40 (m : ℕ) (σ : Equiv.Perm (Fin m))
    (f : (Fin m → ℝ) → ENNReal) (hf : Measurable f) :
    (∫⁻ y, f (y ∘ σ) ∂Measure.pi (fun _ : Fin m => f89)) =
      ∫⁻ y, f y ∂Measure.pi (fun _ : Fin m => f89) :=
  (c15 m σ).lintegral_comp hf
lemma f99 {m : ℕ} (hm : 0 < m) (p : unitInterval) (x : Fin m → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (W : (Fin m → ℝ) → ENNReal) (hW : Measurable W)
    (hperm : ∀ (σ : Equiv.Perm (Fin m)) y, W (y ∘ σ) = W y) :
    let μ := Measure.pi (fun _ : Fin m => f89)
    (∫⁻ y, W y * ENNReal.ofReal (Real.exp ((p : ℝ)*∑ i, x i*y i)) ∂μ) ≤
      ∫⁻ y, W y * ENNReal.ofReal
        (Real.exp ((Real.exp 1-1)*(p : ℝ)*(∑ i, x i)*(∑ i, y i)/m)) ∂μ := by
  let μ := Measure.pi (fun _ : Fin m => f89)
  let C : ENNReal := Fintype.card (Equiv.Perm (Fin m))
  let f (σ : Equiv.Perm (Fin m)) (y : Fin m → ℝ) : ENNReal :=
    W y * ENNReal.ofReal (Real.exp ((p : ℝ)*∑ i, x i*y (σ i)))
  let g (y : Fin m → ℝ) : ENNReal := W y * ENNReal.ofReal
    (Real.exp ((Real.exp 1-1)*(p : ℝ)*(∑ i, x i)*(∑ i, y i)/m))
  have hf (σ : Equiv.Perm (Fin m)) : Measurable (f σ) := by
    have hcoord (i : Fin m) : Measurable (fun y : Fin m → ℝ => x i*y (σ i)) :=
      measurable_const.mul (measurable_pi_apply (σ i))
    apply hW.mul
    exact ENNReal.continuous_ofReal.measurable.comp (((Finset.measurable_sum _
      (fun i _ => hcoord i)).const_mul (p : ℝ)).exp)
  have hg : Measurable g := by
    apply hW.mul
    exact ENNReal.continuous_ofReal.measurable.comp ((((Finset.measurable_sum _
      (fun i _ => measurable_pi_apply i)).const_mul _).div_const _).exp)
  have he (σ : Equiv.Perm (Fin m)) : (∫⁻ y, f σ y ∂μ) = ∫⁻ y, f 1 y ∂μ := by
    convert a40 m σ (f 1) (hf 1) using 1
    congr 1 with y
    simp [f, hperm]
  change (∫⁻ y, f 1 y ∂μ) ≤ ∫⁻ y, g y ∂μ
  have hC : C ≠ 0 := by dsimp [C]; positivity
  have hCt : C ≠ ⊤ := ENNReal.natCast_ne_top _
  apply (ENNReal.mul_le_mul_iff_right hC hCt).mp
  calc
    _ = ∫⁻ y, ∑ σ : Equiv.Perm (Fin m), f σ y ∂μ := by
      rw [lintegral_finsetSum _ (fun σ _ => hf σ)]
      simp_rw [he]
      simp [C, nsmul_eq_mul]
    _ ≤ ∫⁻ y, C * g y ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [c70 m] with y hy
      calc
        _ = W y * ENNReal.ofReal (∑ σ : Equiv.Perm (Fin m),
            Real.exp ((p : ℝ)*∑ i, x i*y (σ i))) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.exp_nonneg _), Finset.mul_sum]
        _ ≤ W y * ENNReal.ofReal ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
            Real.exp ((Real.exp 1-1)*(p : ℝ)*(∑ i, x i)*(∑ i, y i)/m)) :=
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (c81 hm p x y hx hy))
        _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
          dsimp [C,g]
          ac_rfl
    _ = _ := lintegral_const_mul _ hg
noncomputable def e89 {p : ℝ} (m n : ℕ) (z : ℝ) : ENNReal :=
  ENNReal.ofReal (Real.log (p * (n : ℝ)^2 / z) *
    (Real.exp ((Real.exp 1-1)/(m : ℝ)*z) * f23 m z))
lemma d11 {n : ℕ} (hn : 0 < n) {p z : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hz : 0 < z) :
    Real.log (p*(n : ℝ)^2/z) ≤ 2*Real.log n +
      (Set.Ioc (0 : ℝ) 1).indicator (fun z => -Real.log z) z := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogp := Real.log_nonpos hp.1.le hp.2
  rw [Real.log_div (mul_ne_zero hp.1.ne' (pow_ne_zero _ hn'.ne')) hz.ne',
    Real.log_mul hp.1.ne' (pow_ne_zero _ hn'.ne'), Real.log_pow, Nat.cast_ofNat]
  by_cases h : z ≤ 1
  · rw [Set.indicator_of_mem (show z ∈ Set.Ioc (0 : ℝ) 1 from ⟨hz,h⟩)]
    linarith
  · rw [Set.indicator_of_notMem (show z ∉ Set.Ioc (0 : ℝ) 1 from fun h' => h h'.2)]
    linarith [Real.log_nonneg (le_of_not_ge h)]
lemma a95 {m : ℕ} (hm : 2 ≤ m)
    {b z : ℝ} (hb : b/(m : ℝ) ≤ 1) (hz : z ∈ Set.Ioc (0 : ℝ) 1) :
    -Real.log z * (Real.exp (b / (m : ℝ)*z) * f23 m z)
      ≤ ((m-1).factorial : ℝ)⁻¹ := by
  have hlog : -Real.log z ≤ z⁻¹ := by
    linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hz.1), Real.log_inv z]
  have hp : z^(m-1) ≤ z := by
    simpa using (pow_le_pow_of_le_one hz.1.le hz.2 (show 1 ≤ m-1 by omega))
  have hexp : Real.exp (b/(m : ℝ)*z + -z) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hb hz.1.le
    linarith
  have he : -Real.log z * (Real.exp (b/(m : ℝ)*z)*f23 m z) =
      (-Real.log z * (z^(m-1)*Real.exp (b/(m : ℝ)*z + -z))) / ((m-1).factorial : ℝ) := by
    rw [f23, Real.exp_add]
    ring
  rw [he, ← one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ z⁻¹ * (z^(m-1) * Real.exp (b/(m : ℝ)*z + -z)) :=
      mul_le_mul_of_nonneg_right hlog (mul_nonneg (pow_nonneg hz.1.le _) (Real.exp_nonneg _))
    _ ≤ z⁻¹*(z*1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hp hexp (Real.exp_nonneg _) hz.1.le) (inv_nonneg.mpr hz.1.le)
    _ = 1 := by rw [mul_one, inv_mul_cancel₀ hz.1.ne']
lemma b22 {m : ℕ} (hm : 2 ≤ m)
    {b : ℝ} (hb : b/(m : ℝ) ≤ 1) :
    (∫⁻ z : ℝ in Set.Ioc 0 1, ENNReal.ofReal
      (-Real.log z * (Real.exp (b/(m : ℝ)*z) * f23 m z))) ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹^(m-2)) := by
  have hfac : (2 : ℝ)^(m-2) ≤ (m-1).factorial := by
    exact_mod_cast (show 2^(m-2) ≤ (m-1).factorial by
      have h := @Nat.factorial_mul_pow_le_factorial 1 (m-2)
      simpa [show 1+(m-2) = m-1 by omega] using h)
  calc
    _ ≤ ∫⁻ _ : ℝ in Set.Ioc 0 1, ENNReal.ofReal (((m-1).factorial : ℝ)⁻¹) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      exact ENNReal.ofReal_le_ofReal (a95 hm hb hz)
    _ = ENNReal.ofReal (((m-1).factorial : ℝ)⁻¹) := by
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
      norm_num
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [inv_pow]
      exact inv_anti₀ (by positivity) hfac
lemma b41 {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) (E : Set ℝ) :
    let b := Real.exp 1-1
    (∫⁻ z in E ∩ Set.Ioc 0 (p*(n : ℝ)^2), e89 (p := p) m n z) ≤
      ENNReal.ofReal (2*Real.log n) *
        (∫⁻ z in Set.Ioi 0 ∩ E, ENNReal.ofReal (Real.exp (b/(m : ℝ)*z)*f23 m z)) +
        ENNReal.ofReal ((2 : ℝ)⁻¹^(m-2)) := by
  let b := Real.exp 1-1
  let F (z : ℝ) := Real.exp (b/(m : ℝ)*z)*f23 m z
  let K (z : ℝ) := ENNReal.ofReal (F z)
  let H (z : ℝ) := ENNReal.ofReal (-Real.log z * F z)
  let S := E ∩ Set.Ioc 0 (p*(n : ℝ)^2)
  let R := Set.Ioi (0 : ℝ) ∩ E
  let J := Set.Ioc (0 : ℝ) 1
  let A := ENNReal.ofReal (2*Real.log n)
  have hSR : S ⊆ R := fun _ hz => ⟨hz.2.1,hz.1⟩
  have hK : Measurable K := by unfold K F f23; fun_prop
  have hH : Measurable H := by unfold H F f23; fun_prop
  have hJ : MeasurableSet J := measurableSet_Ioc
  have hb : b/(m : ℝ) ≤ 1 := by
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    exact (div_le_one (by positivity)).mpr (by dsimp [b]; linarith [Real.exp_one_lt_three])
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hA : 0 ≤ 2*Real.log n := mul_nonneg (by norm_num) (Real.log_nonneg hn')
  calc
    _ ≤ ∫⁻ z in R, e89 (p := p) m n z := lintegral_mono_set hSR
    _ ≤ ∫⁻ z in R, A*K z + J.indicator H z := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (s := R)
        Set.inter_subset_left (ae_restrict_mem measurableSet_Ioi)] with z hz
      have hz0 : 0 < z := hz
      have hF : 0 ≤ F z := by unfold F f23; positivity
      have hh := d11 hn hp hz0
      change ENNReal.ofReal (Real.log (p*(n : ℝ)^2/z)*F z) ≤ A*K z+J.indicator H z
      by_cases h : z ∈ J
      · rw [Set.indicator_of_mem h] at hh ⊢
        have hl := Real.log_nonpos h.1.le h.2
        rw [show A*K z = ENNReal.ofReal ((2*Real.log n)*F z) by
          dsimp [A,K]; rw [ENNReal.ofReal_mul hA], show H z = ENNReal.ofReal (-Real.log z * F z) from rfl, ← ENNReal.ofReal_add (mul_nonneg hA hF)
            (mul_nonneg (neg_nonneg.mpr hl) hF), ← add_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hh hF)
      · rw [Set.indicator_of_notMem h, add_zero]
        have hz' : z ∉ Set.Ioc (0 : ℝ) 1 := h
        rw [Set.indicator_of_notMem hz'] at hh
        rw [show A*K z = ENNReal.ofReal ((2*Real.log n)*F z) by dsimp [A,K]; rw [ENNReal.ofReal_mul hA]]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by simpa only [add_zero] using hh) hF)
    _ = A*(∫⁻ z in R, K z) + ∫⁻ z in R, J.indicator H z := by
      have hm : Measurable (fun z => A*K z) := measurable_const.mul hK
      rw [lintegral_add_left hm, lintegral_const_mul _ hK]
    _ ≤ _ := by
      apply add_le_add_right
      refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
      rw [lintegral_indicator hJ]
      exact b22 hm hb
lemma c39 {m n : ℕ} (hm : 4 ≤ m) (hn : 2 ≤ n)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    (∫⁻ z in Set.Ioc 0 (p*(n : ℝ)^2), e89 (p := p) m n z) ≤
      ENNReal.ofReal ((2*Real.exp (2*(Real.exp 1-1)) + (Real.log 2)⁻¹) * Real.log n) := by
  let b := Real.exp 1-1
  have hb : 2*b ≤ (m : ℝ) := by
    have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [b]
    linarith [Real.exp_one_lt_three]
  have hlt : b/(m : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by
    have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [b]
    linarith [Real.exp_one_lt_three])
  have hm' : 1 ≤ m := by omega
  have hmass :
      (∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (b/(m : ℝ)*z)*f23 m z)) ≤
        ENNReal.ofReal (Real.exp (2*b)) := by
    rw [f83 m hm' hlt]
    apply ENNReal.ofReal_le_ofReal
    have h := b58 m (by omega) hb
    rw [d68 m (by omega)] at h
    exact h
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn'
  have hlogn : 0 ≤ Real.log n := hlog₂.le.trans hlog
  have hpow : (2 : ℝ)⁻¹ ^ (m-2) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hrem : (2 : ℝ)⁻¹ ^ (m-2) ≤ (Real.log 2)⁻¹ * Real.log n :=
    hpow.trans (by
      have h := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hlog₂.le)
      rwa [inv_mul_cancel₀ hlog₂.ne'] at h)
  have h := b41 (m := m) (n := n) (by omega) (by omega) hp Set.univ
  simp only [Set.univ_inter, Set.inter_univ] at h
  refine h.trans ?_
  calc
    _ ≤ ENNReal.ofReal (2*Real.log n) * ENNReal.ofReal (Real.exp (2*b)) +
          ENNReal.ofReal ((Real.log 2)⁻¹ * Real.log n) :=
      add_le_add (mul_le_mul' le_rfl hmass) (ENNReal.ofReal_le_ofReal hrem)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hlogn), ← ENNReal.ofReal_add
        (mul_nonneg (mul_nonneg (by norm_num) hlogn) (Real.exp_nonneg _))
        (mul_nonneg (inv_nonneg.mpr hlog₂.le) hlogn)]
      congr 1
      dsimp [b]
      ring
lemma b25 {n m : ℕ} (hm : 4 ≤ m) (hn : 2 ≤ n) (hmn : n ≤ 2*m)
    {p θ κ : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hκ : 0 < κ)
    (hhi : (∫⁻ z : ℝ in Set.Ioi 0 ∩ {z | (1+θ)*(m : ℝ) < z},
      ENNReal.ofReal (Real.exp ((Real.exp 1-1)/(m : ℝ)*z) * f23 m z)) ≤
        ENNReal.ofReal (Real.exp (-κ*m)))
    (hlo : (∫⁻ z : ℝ in Set.Ioi 0 ∩ {z | z < (1-θ)*(m : ℝ)},
      ENNReal.ofReal (Real.exp ((Real.exp 1-1)/(m : ℝ)*z) * f23 m z)) ≤
        ENNReal.ofReal (Real.exp (-κ*m))) :
    (∫⁻ z in {z : ℝ | (1+θ)*(m : ℝ) < z ∨ z < (1-θ)*(m : ℝ)} ∩
        Set.Ioc 0 (p*(n : ℝ)^2), e89 (p := p) m n z) ≤
      ENNReal.ofReal ((4*Real.log n + 4) *
        Real.exp (-(min κ (Real.log 2)) / 2 * (n : ℝ))) := by
  let D := {z : ℝ | (1+θ)*(m : ℝ) < z ∨ z < (1-θ)*(m : ℝ)}
  let F (z : ℝ) := ENNReal.ofReal (Real.exp ((Real.exp 1-1)/(m : ℝ)*z) * f23 m z)
  let rate := min κ (Real.log 2)
  let Q := Real.exp (-rate / 2 * (n : ℝ))
  have hRate : 0 < rate := lt_min hκ (Real.log_pos (by norm_num))
  have hmn' : (n : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast hmn
  have hrate (x : ℝ) (hx : rate ≤ x) : Real.exp (-x*m) ≤ Q := by
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_right hx (show 0 ≤ (m : ℝ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hmn' hRate.le
    linarith only [h₁, h₂]
  have hD : Set.Ioi (0 : ℝ) ∩ D =
      (Set.Ioi 0 ∩ {z : ℝ | (1+θ)*(m : ℝ) < z}) ∪ (Set.Ioi 0 ∩ {z : ℝ | z < (1-θ)*(m : ℝ)}) := by
    ext z
    simp only [D, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hT : (∫⁻ z in Set.Ioi 0 ∩ D, F z) ≤ ENNReal.ofReal (2*Q) := by
    rw [hD]
    refine (lintegral_union_le F _ _).trans ((add_le_add hhi hlo).trans ?_)
    rw [two_mul, ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
    exact add_le_add (ENNReal.ofReal_le_ofReal (hrate κ (min_le_left _ _)))
      (ENNReal.ofReal_le_ofReal (hrate κ (min_le_left _ _)))
  have hsmall : (2 : ℝ)⁻¹^(m-2) ≤ 4*Q := by
    have hme : ((m-2 : ℕ) : ℝ) = (m : ℝ)-2 := Nat.cast_sub (by omega)
    calc
      _ = Real.exp (-(Real.log 2) * ((m : ℝ)-2)) := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg, ← Real.exp_nat_mul,
          hme, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      _ = 4*Real.exp (-(Real.log 2)*m) := by
        rw [show -(Real.log 2)*((m : ℝ)-2) =
          (2 : ℕ)*Real.log 2 + (-(Real.log 2)*m) by push_cast; ring, Real.exp_add, Real.exp_nat_mul,
          Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (hrate (Real.log 2) (min_le_right _ _)) (by norm_num)
  have hln : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  refine (b41 (by omega) (by omega) hp D).trans ?_
  calc
    _ ≤ ENNReal.ofReal (2*Real.log n) * ENNReal.ofReal (2*Q) + ENNReal.ofReal (4*Q) :=
      add_le_add (mul_le_mul' le_rfl hT) (ENNReal.ofReal_le_ofReal hsmall)
    _ = _ := by
      have h₂ : 0 ≤ 2*Real.log n := by positivity
      have hQ : 0 ≤ Q := Real.exp_nonneg _
      rw [← ENNReal.ofReal_mul h₂, ← ENNReal.ofReal_add (mul_nonneg h₂ (by positivity))
        (by positivity)]
      congr 1
      ring
lemma d7 {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, (4*Real.log n + 4) * Real.exp (-a*(n : ℝ)) ≤ 1 := by
  have ht : Tendsto (fun n : ℕ => a*(n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have h₁ : Tendsto (fun n : ℕ => (4/a)*(a*(n : ℝ) * Real.exp (-(a*(n : ℝ))))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).const_mul (4/a)
  have h₂ : Tendsto (fun n : ℕ => 4 * Real.exp (-(a*(n : ℝ)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul (4 : ℝ)
  have h := h₁.add h₂
  simp only [add_zero] at h
  filter_upwards [(tendsto_order.mp h).2 1 zero_lt_one, eventually_ge_atTop (1 : ℕ)] with n hn hpos
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL := Real.log_le_sub_one_of_pos hn'
  have hm : (4/a)*(a*(n : ℝ)*Real.exp (-(a*(n : ℝ)))) =
      4*(n : ℝ)*Real.exp (-(a*(n : ℝ))) := by field_simp
  rw [hm, ← add_mul, ← neg_mul] at hn
  exact (mul_le_mul_of_nonneg_right (by linarith only [hL] : 4*Real.log n+4 ≤ 4*(n : ℝ)+4)
    (Real.exp_nonneg _)).trans hn.le
lemma d95 (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ a > 0, ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ) (p : ℝ), n ≤ 2*m →
      p ∈ Set.Ioc (0 : ℝ) 1 →
      ((∫⁻ z in Set.Ioc 0 (p*(n : ℝ)^2), e89 (p := p) m n z) ≤
        ENNReal.ofReal ((2*Real.exp (2*(Real.exp 1-1)) + (Real.log 2)⁻¹) * Real.log n)) ∧
      (∫⁻ z in {z : ℝ | (1+θ)*(m : ℝ) < z ∨ z < (1-θ)*(m : ℝ)} ∩
        Set.Ioc 0 (p*(n : ℝ)^2), e89 (p := p) m n z) ≤
        ENNReal.ofReal (Real.exp (-a*(n : ℝ))) := by
  obtain ⟨κ, hκ, he⟩ := f86 (Real.exp 1-1) θ hθ hθ'
  obtain ⟨M, hM⟩ := eventually_atTop.mp he
  let a := min κ (Real.log 2) / 4
  have ha : 0 < a := div_pos (lt_min hκ (Real.log_pos (by norm_num))) (by norm_num)
  refine ⟨a, ha, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * max M 4), d7 ha] with n hn hA m p hnm hp
  have hm : max M 4 ≤ m := by omega
  have hh := hM m ((le_max_left _ _).trans hm)
  have hnm' : 4 ≤ m := (le_max_right _ _).trans hm
  have hn₂ : 2 ≤ n := by
    have h := le_max_right M 4
    omega
  refine ⟨c39 hnm' hn₂ hp,
    (b25 hnm' hn₂ hnm hp hκ hh.1 hh.2).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  rw [show -(min κ (Real.log 2))/2*(n : ℝ) = (-a*(n : ℝ)) + (-a*(n : ℝ)) by dsimp [a]; ring,
    Real.exp_add, ← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_nonneg _) hA
lemma d33 (d : ℕ) :
    Measure.pi (fun _ : Fin d => f89) =
      (volume : Measure (Fin d → ℝ)).restrict (g4 d) := by
  rw [g4, volume_pi, Measure.restrict_pi_pi]
  rfl
lemma a34 (d : ℕ) :
    Measurable (fun T => (volume : Measure (Fin d → ℝ)) (f35 d T)) := by
  let A : Set (ℝ × (Fin d → ℝ)) :=
    (Set.univ ×ˢ g4 d) ∩ {z | z.1 - ∑ i, z.2 i ∈ Set.Icc (0 : ℝ) 1}
  have hm : MeasurableSet A := by
    apply MeasurableSet.inter
    · exact MeasurableSet.univ.prod (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
    · exact measurableSet_Icc.preimage
        (show Measurable (fun z : ℝ × (Fin d → ℝ) => z.1 - ∑ i, z.2 i) by fun_prop)
  have he (T : ℝ) : Prod.mk T ⁻¹' A = f35 d T := by ext z; simp [A, f35]
  simpa only [he] using (measurable_measure_prodMk_left (ν := (volume : Measure (Fin d → ℝ))) hm)
lemma b69 (d : ℕ) (f : ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ x : Fin (d+1) → ℝ, f (∑ i, x i) ∂Measure.pi fun _ : Fin (d+1) => f89) =
      ∫⁻ T in Set.Ioc 0 ((d : ℝ)+1),
        f T * (ENNReal.ofReal (T^d/d.factorial)*f65 d T) := by
  let σ (x : Fin (d+1) → ℝ) := ∑ i, x i
  have hσ : Measurable σ := Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  let A := Set.Ioc (0 : ℝ) ((d : ℝ)+1)
  let g (T : ℝ) := volume (f35 d T)
  have hg : Measurable g := a34 d
  have hm : ((volume : Measure (Fin (d+1) → ℝ)).restrict (g4 (d+1))).map σ =
      ((volume : Measure ℝ).restrict A).withDensity g := by
    ext B hB
    rw [withDensity_apply g hB, Measure.restrict_restrict hB, Set.inter_comm]
    rw [f20 d B hB]
    change _ = ∫⁻ T in A ∩ B, g T
    rw [Set.inter_comm A B]
    apply setLIntegral_congr_fun (hB.inter measurableSet_Ioc)
    intro T hT
    exact (c48 d hT.2.1).symm
  rw [d33, ← lintegral_map hf hσ, hm,
    lintegral_withDensity_eq_lintegral_mul _ hg hf]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro T hT
  change g T * f T = f T * (ENNReal.ofReal (T^d / d.factorial) * f65 d T)
  rw [mul_comm, ← c48 d hT.1]
lemma b28 (d : ℕ) (f : ℝ × ℝ → ENNReal) (hf : Measurable f) :
    let μ := Measure.pi (fun _ : Fin (d+1) => f89)
    let A := Set.Ioc 0 ((d : ℝ)+1)
    (∫⁻ x : (Fin (d+1) → ℝ) × (Fin (d+1) → ℝ), f (∑ i, x.1 i, ∑ i, x.2 i) ∂μ.prod μ) =
      ∫⁻ a in A, ∫⁻ b in A,
        f (a,b) * (ENNReal.ofReal (a^d/d.factorial)*f65 d a) *
          (ENNReal.ofReal (b^d/d.factorial)*f65 d b) := by
  have := c33
  let μ := Measure.pi (fun _ : Fin (d+1) => f89)
  let s (x : Fin (d+1) → ℝ) := ∑ i, x i
  let σ := μ.map s
  let A := Set.Ioc 0 ((d : ℝ)+1)
  let g (T : ℝ) := volume (f35 d T)
  have hg : Measurable g := a34 d
  have hσ : Measurable s := Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have hMeas (h : ℝ → ENNReal) (hh : Measurable h) :
      (∫⁻ T, h T ∂σ) = ∫⁻ T in A, h T*g T := by
    rw [lintegral_map hh hσ]
    refine (b69 d h hh).trans ?_
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro T hT
    change h T*(ENNReal.ofReal (T^d/d.factorial)*f65 d T) = h T*g T
    rw [← c48 d hT.1]
  dsimp only
  change (∫⁻ x, f (Prod.map s s x) ∂μ.prod μ) = _
  rw [← lintegral_map hf (hσ.prodMap hσ), ← Measure.map_prod_map _ _ hσ hσ,
    lintegral_prod _ hf.aemeasurable]
  have hf' (a : ℝ) : Measurable (fun b => f (a,b)) := hf.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ a, ∫⁻ b, f (a,b) ∂σ ∂σ) = _
  rw [hMeas _ (hf.lintegral_prod_right')]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro a ha
  calc
    (∫⁻ b, f (a,b) ∂σ)*g a =
        (∫⁻ b in A, f (a,b)*g b)*g a := by rw [hMeas _ (hf' a)]
    _ = _ := by
      have hh : Measurable (fun b => f (a,b)*g b) := (hf' a).mul hg
      rw [← lintegral_mul_const (g a) hh]
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro b hb
      change f (a,b)*g b*g a = f (a,b) * (ENNReal.ofReal (a^d/d.factorial)*f65 d a) *
        (ENNReal.ofReal (b^d/d.factorial)*f65 d b)
      rw [← c48 d ha.1, ← c48 d hb.1]
      ac_rfl
noncomputable def e38 (m u : ℕ) (p : unitInterval) (a b : ℝ) : ENNReal :=
  ENNReal.ofReal (Real.exp (-(p : ℝ)*a*b + (Real.exp 1-1)*(p : ℝ)*a*b/m -
    (p : ℝ)*u*(a+b) - (p : ℝ)*(u : ℝ)^2))
lemma b21 (m u : ℕ) (p : unitInterval) (a b : ℝ) :
    e38 m u p a b =
      ENNReal.ofReal (Real.exp (-(p : ℝ)*(a+u)*(b+u))) *
        ENNReal.ofReal (Real.exp ((Real.exp 1-1)*(p : ℝ)*a*b/m)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  unfold e38
  congr 2
  ring
lemma a0 {m : ℕ} (hm : 0 < m) (u : ℕ) (p : unitInterval)
    (E : Set (ℝ × ℝ)) (hE : MeasurableSet E) :
    let μ := Measure.pi (fun _ : Fin m => f89)
    let s (z : Fin m → ℝ) := ∑ i, z i
    (∫⁻ xy, E.indicator (fun _ => (1 : ENNReal)) (s xy.1,s xy.2) *
      ENNReal.ofReal (Real.exp (-(p : ℝ)*(s xy.1+u)*(s xy.2+u) +
        (p : ℝ)*∑ i, xy.1 i*xy.2 i)) ∂μ.prod μ) ≤
      ∫⁻ xy, E.indicator (fun _ => (1 : ENNReal)) (s xy.1,s xy.2) *
        e38 m u p (s xy.1) (s xy.2) ∂μ.prod μ := by
  have := c33
  let μ := Measure.pi (fun _ : Fin m => f89)
  let s (z : Fin m → ℝ) := ∑ i, z i
  let f (xy : (Fin m → ℝ) × (Fin m → ℝ)) :=
    E.indicator (fun _ => (1 : ENNReal)) (s xy.1,s xy.2) *
      ENNReal.ofReal (Real.exp (-(p : ℝ)*(s xy.1+u)*(s xy.2+u) +
        (p : ℝ)*∑ i, xy.1 i*xy.2 i))
  let g (xy : (Fin m → ℝ) × (Fin m → ℝ)) :=
    E.indicator (fun _ => (1 : ENNReal)) (s xy.1,s xy.2) * e38 m u p (s xy.1) (s xy.2)
  have hs : Measurable s := Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have hI : Measurable (E.indicator (fun _ => (1 : ENNReal))) :=
    measurable_const.indicator hE
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g e38; fun_prop
  change (∫⁻ xy, f xy ∂μ.prod μ) ≤ _
  rw [lintegral_prod _ hf.aemeasurable, lintegral_prod _ hg.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [c70 m] with x hx
  let W (y : Fin m → ℝ) : ENNReal := E.indicator (fun _ => (1 : ENNReal)) (s x,s y) *
    ENNReal.ofReal (Real.exp (-(p : ℝ)*(s x+u)*(s y+u)))
  have hW : Measurable W := by unfold W; fun_prop
  have hp (τ : Equiv.Perm (Fin m)) (y : Fin m → ℝ) : W (y ∘ τ) = W y := by
    have he : s (y ∘ τ) = s y := Equiv.sum_comp τ y
    dsimp [W]
    rw [he]
  convert f99 hm p x hx W hW hp using 1
  · congr 1 with y
    dsimp [W,f]
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    ac_rfl
  · congr 1 with y
    dsimp [g,W]
    rw [b21]
    dsimp [s]
    ac_rfl
def f84 (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
lemma f2 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : (f84 x : ℝ) = x := by
  simp [f84, min_eq_right hx.2, max_eq_right hx.1]
noncomputable def e16 {m u : ℕ} (p : unitInterval)
    (x y : Fin m → unitInterval) : ENNReal :=
  (∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, ENNReal.ofReal (1-(p : ℝ)*(x i : ℝ)*(y j : ℝ))) *
  (∏ i : Fin m, ENNReal.ofReal (1-(p : ℝ)*(x i : ℝ))^u) *
  (∏ j : Fin m, ENNReal.ofReal (1-(p : ℝ)*(y j : ℝ))^u) *
  ENNReal.ofReal (1-(p : ℝ))^(u*u)
lemma d46 {m u : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) :
    let X := ∑ i, (x i : ℝ)
    let Y := ∑ i, (y i : ℝ)
    e16 (u := u) p x y ≤ ENNReal.ofReal
      (Real.exp (-(p : ℝ)*(X+u)*(Y+u)+(p : ℝ)*∑ i, (x i : ℝ)*(y i : ℝ))) := by
  have h₁ (z : unitInterval) : 0 ≤ 1-(p : ℝ)*(z : ℝ) :=
    sub_nonneg.mpr ((mul_le_of_le_one_right p.2.1 z.2.2).trans p.2.2)
  have h₂ (z w : unitInterval) : 0 ≤ 1-(p : ℝ)*(z : ℝ)*(w : ℝ) :=
    sub_nonneg.mpr ((mul_le_of_le_one_right (mul_nonneg p.2.1 z.2.1) w.2.2).trans
      (sub_nonneg.mp (h₁ z)))
  dsimp only [e16]
  simp_rw [← ENNReal.ofReal_pow (h₁ _), ← ENNReal.ofReal_pow (sub_nonneg.mpr p.2.2),
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => pow_nonneg (h₁ _) _)]
  have hinner (i : Fin m) :
      (∏ j ∈ Finset.univ.erase i, ENNReal.ofReal (1-(p : ℝ)*(x i : ℝ)*(y j : ℝ))) =
        ENNReal.ofReal (∏ j ∈ Finset.univ.erase i, (1-(p : ℝ)*(x i : ℝ)*(y j : ℝ))) :=
    (ENNReal.ofReal_prod_of_nonneg fun j _ => h₂ (x i) (y j)).symm
  simp_rw [hinner]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => Finset.prod_nonneg fun j _ => h₂ (x i) (y j)),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => h₂ (x i) (y j)),
    ← ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => h₂ (x i) (y j))
      (Finset.prod_nonneg fun i _ => pow_nonneg (h₁ (x i)) _)),
    ← ENNReal.ofReal_mul (mul_nonneg
      (mul_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => h₂ (x i) (y j))
        (Finset.prod_nonneg fun i _ => pow_nonneg (h₁ (x i)) _))
      (Finset.prod_nonneg fun j _ => pow_nonneg (h₁ (y j)) _))]
  exact ENNReal.ofReal_le_ofReal (e43 (u := u) p x y)
abbrev e59 (m u : ℕ) := (Fin m ⊕ Fin u) × (Fin m ⊕ Fin u)
def f5 {m u : ℕ} (i : Fin m) : e59 m u := (.inl i, .inl i)
abbrev d97 (m u : ℕ) :=
  {e : e59 m u // ¬ ∃ i : Fin m, f5 i = e}
def e80 {m u : ℕ} (x y : Fin m → unitInterval) :
    e59 m u → Set (Bool × ℝ × ℝ)
  | (.inl i, .inl j) => if i = j then Set.univ else e49 (some (x i)) (some (y j))
  | (.inl i, .inr _) => e49 (some (x i)) none
  | (.inr _, .inl j) => e49 none (some (y j))
  | (.inr _, .inr _) => e49 none none
lemma b43 {m u : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) :
    (Measure.pi fun _ : d97 m u => g10 p)
      (Set.univ.pi fun e => e80 x y e.val) =
        e16 (u := u) p x y := by
  classical
  have := c33
  have : IsProbabilityMeasure (g10 p) := by unfold g10; infer_instance
  have hD (e : {e : e59 m u // e ∈ Set.range f5}) :
      e80 x y e.val = Set.univ := by
    obtain ⟨i,hi⟩ := e.2
    rw [← hi]
    simp [e80, f5]
  have hs := e79 (m := m) (u := u) p x y
  change (Measure.pi fun _ : e59 m u => g10 p)
    (Set.univ.pi (e80 x y)) = e16 p x y at hs
  rw [Measure.pi_pi, ← hs, Measure.pi_pi,
    ← Fintype.prod_subtype_mul_prod_subtype (fun e : e59 m u => ∃ i : Fin m, f5 i = e)]
  have hd : (∏ e : {e : e59 m u // ∃ i : Fin m, f5 i = e},
      g10 p (e80 x y e.val)) = 1 := by
    apply Finset.prod_eq_one
    intro e _
    rw [hD e, measure_univ]
  rw [hd, one_mul]
lemma c5 : Measurable (fun x : ℝ => (f84 x : ℝ)) := by
  change Measurable (fun x : ℝ => max 0 (min 1 x))
  fun_prop
lemma a2 {Ω : Type*} [MeasurableSpace Ω]
    (a b : Option (Ω → ℝ)) (ha : ∀ f ∈ a, Measurable f) (hb : ∀ f ∈ b, Measurable f)
    (v : Ω → Bool × ℝ × ℝ) (hv : Measurable v) :
    MeasurableSet {ω | v ω ∈
      e49 (a.map fun f => f84 (f ω)) (b.map fun f => f84 (f ω))} := by
  have hA : MeasurableSet {ω | (v ω).2.1 ∈ e34 (a.map fun f => f84 (f ω))} := by
    cases a with
    | none => simp [e34]
    | some f =>
      exact measurableSet_lt (measurable_fst.comp (measurable_snd.comp hv))
        (c5.comp (ha f rfl))
  have hB : MeasurableSet {ω | (v ω).2.2 ∈ e34 (b.map fun f => f84 (f ω))} := by
    cases b with
    | none => simp [e34]
    | some f =>
      exact measurableSet_lt (measurable_snd.comp (measurable_snd.comp hv))
        (c5.comp (hb f rfl))
  exact ((measurable_fst.comp hv) (measurableSet_singleton true)).inter (hA.inter hB) |>.compl
abbrev c8 (m u : ℕ) :=
  ((Fin m → ℝ) × (Fin m → ℝ)) × ((Fin m → Bool) × (d97 m u → Bool × ℝ × ℝ))
noncomputable def d34 (m u : ℕ) (p : unitInterval) :
    Measure (c8 m u) :=
  let μ := Measure.pi (fun _ : Fin m => f89)
  (μ.prod μ).prod ((g12 p : Measure (Fin m → Bool)).prod
    (Measure.pi fun _ : d97 m u => g10 p))
def c49 {m u : ℕ} (B : Set (ℝ × ℝ)) :
    Set (c8 m u) :=
  {z | (∑ i, z.1.1 i, ∑ i, z.1.2 i) ∈ B ∧ (∀ i, z.2.1 i = true) ∧
    ∀ e, z.2.2 e ∈ e80 (f84 ∘ z.1.1) (f84 ∘ z.1.2) e.val}
lemma a12 {m u : ℕ} {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    MeasurableSet (c49 (m := m) (u := u) B) := by
  classical
  let Z := c8 m u
  have hxy : Measurable (fun z : Z => (∑ i, z.1.1 i, ∑ i, z.1.2 i)) := by fun_prop
  have hD : MeasurableSet {z : Z | ∀ i, z.2.1 i = true} := by
    rw [show {z : Z | ∀ i, z.2.1 i = true} =
      ⋂ i : Fin m, (fun z : Z => z.2.1 i) ⁻¹' {true} by ext z; simp]
    exact MeasurableSet.iInter fun i =>
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)) (measurableSet_singleton true)
  have hE (e : d97 m u) : MeasurableSet {z : Z |
      z.2.2 e ∈ e80 (f84 ∘ z.1.1) (f84 ∘ z.1.2) e.val} := by
    have hv : Measurable (fun z : Z => z.2.2 e) :=
      (measurable_pi_apply e).comp (measurable_snd.comp measurable_snd)
    have hx (i : Fin m) : Measurable (fun z : Z => z.1.1 i) :=
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
    have hy (j : Fin m) : Measurable (fun z : Z => z.1.2 j) :=
      (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
    rcases e with ⟨⟨i,j⟩,he⟩
    rcases i with i|i <;> rcases j with j|j
    · by_cases h : i=j
      · subst j
        simp [e80]
      · simpa [e80, h, Function.comp_def] using
          a2 (some _) (some _) (by simp [hx]) (by simp [hy]) _ hv
    · simpa [e80, Function.comp_def] using
        a2 (some _) none (by simp [hx]) (by simp) _ hv
    · simpa [e80, Function.comp_def] using
        a2 none (some _) (by simp) (by simp [hy]) _ hv
    · exact a2 none none (by simp) (by simp) _ hv
  have hAll : MeasurableSet {z : Z | ∀ e, z.2.2 e ∈ e80
      (f84 ∘ z.1.1) (f84 ∘ z.1.2) e.val} := by
    rw [show {z : Z | ∀ e, z.2.2 e ∈ e80
      (f84 ∘ z.1.1) (f84 ∘ z.1.2) e.val} =
      ⋂ e, {z : Z | z.2.2 e ∈ e80 (f84 ∘ z.1.1) (f84 ∘ z.1.2) e.val} by
        ext z; simp]
    exact MeasurableSet.iInter hE
  exact (hxy hB).inter (hD.inter hAll)
lemma a91 {ι J A : Type*} [Fintype ι] [Fintype J]
    [MeasurableSpace A] [DecidableEq ι] (μ : Measure A) [IsProbabilityMeasure μ] (e : J ↪ ι) :
    MeasurePreserving (fun x : ι → A => (fun j => x (e j), fun i : {i // ¬ ∃ j, e j = i} => x i.val))
      (Measure.pi fun _ : ι => μ)
      ((Measure.pi fun _ : J => μ).prod (Measure.infinitePi fun _ : {i // ¬ ∃ j, e j = i} => μ)) := by
  rw [Measure.infinitePi_eq_pi]
  let R := {i : ι // ∃ j, e j = i}
  let e' : J ≃ R := Equiv.ofInjective e e.injective
  have hf := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) (fun i => ∃ j, e j = i)
  let g (x : R → A) : J → A := x ∘ e'
  have hg : MeasurePreserving g (Measure.pi fun _ : R => μ) (Measure.pi fun _ : J => μ) := by
    convert measurePreserving_piCongrLeft (α := fun _ : J => A) (fun _ => μ) e'.symm using 1
    funext x j
    simp [g, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  exact (hg.prod (MeasurePreserving.id _)).comp hf
def b37 {m u : ℕ} (z : e59 m u → Bool × ℝ × ℝ) :
    c8 m u :=
  ((fun i => (z (f5 i)).2.1, fun i => (z (f5 i)).2.2),
    (fun i => (z (f5 i)).1, fun e => z e.val))
lemma a29 (m u : ℕ) (p : unitInterval) :
    MeasurePreserving (@b37 m u)
      (Measure.pi fun _ : e59 m u => g10 p) (d34 m u p) := by
  have := c33
  have : IsProbabilityMeasure (g10 p) := by unfold g10; infer_instance
  let e : Fin m ↪ e59 m u :=
    ⟨f5, fun a b h => Sum.inl.inj (congrArg Prod.fst h)⟩
  have h₂ := measurePreserving_arrowProdEquivProdArrow Bool (ℝ × ℝ) (Fin m)
    (fun _ => ProbabilityTheory.bernoulliMeasure true false p) (fun _ => f89.prod f89)
  have h₃ := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m) (fun _ => f89) (fun _ => f89)
  let A := Measure.pi fun _ : Fin m => ProbabilityTheory.bernoulliMeasure true false p
  let B := (Measure.pi fun _ : Fin m => f89).prod (Measure.pi fun _ : Fin m => f89)
  let C := Measure.pi fun _ : d97 m u => g10 p
  have h₁ : MeasurePreserving
      (fun x : e59 m u → Bool × ℝ × ℝ =>
        (fun i : Fin m => x (f5 i), fun i : d97 m u => x i.val))
      (Measure.pi fun _ : e59 m u => g10 p)
      ((Measure.pi fun _ : Fin m => g10 p).prod C) := by
    have heC : C = Measure.infinitePi (fun _ : d97 m u => g10 p) :=
      (Measure.infinitePi_eq_pi _).symm
    rw [heC]
    exact a91 (g10 p) e
  have hswap : MeasurePreserving (fun z : ((Fin m → Bool) × ((Fin m → ℝ) × (Fin m → ℝ))) ×
      (d97 m u → Bool × ℝ × ℝ) => (z.1.2, (z.1.1, z.2)))
      ((A.prod B).prod C) (B.prod (A.prod C)) := by
    have h := (measurePreserving_prodAssoc B A C).comp
      ((Measure.measurePreserving_swap (μ := A) (ν := B)).prod (MeasurePreserving.id C))
    exact h
  exact hswap.comp (((MeasurePreserving.id _).prod h₃).prod (MeasurePreserving.id C) |>.comp
    ((h₂.prod (MeasurePreserving.id C)).comp h₁))
lemma a65 {m u : ℕ} (p : unitInterval) (B : Set (ℝ × ℝ))
    (hB : MeasurableSet B) :
    let μ := Measure.pi (fun _ : Fin m => f89)
    d34 m u p (c49 B) =
      ENNReal.ofReal (p : ℝ)^m *
        ∫⁻ xy, B.indicator (fun _ => (1 : ENNReal)) (∑ i, xy.1 i, ∑ i, xy.2 i) *
          e16 (u := u) p (f84 ∘ xy.1) (f84 ∘ xy.2)
          ∂μ.prod μ := by
  classical
  have := c33
  have : IsProbabilityMeasure (g10 p) := by unfold g10; infer_instance
  let P := ENNReal.ofReal (p : ℝ)^m
  let A := g12 p (ι := Fin m)
  let C := Measure.pi fun _ : d97 m u => g10 p
  let μ := Measure.pi (fun _ : Fin m => f89)
  let S := c49 (m := m) (u := u) B
  let W (xy : (Fin m → ℝ) × (Fin m → ℝ)) :=
    B.indicator (fun _ => (1 : ENNReal)) (∑ i, xy.1 i, ∑ i, xy.2 i) *
      e16 (u := u) p (f84 ∘ xy.1) (f84 ∘ xy.2)
  have hslice (xy : (Fin m → ℝ) × (Fin m → ℝ)) :
      (A.prod C) (Prod.mk xy ⁻¹' S) = P * W xy := by
    by_cases h : (∑ i, xy.1 i, ∑ i, xy.2 i) ∈ B
    · have he : Prod.mk xy ⁻¹' S =
          e26 Finset.univ ×ˢ
            Set.univ.pi (fun e => e80 (f84 ∘ xy.1) (f84 ∘ xy.2) e.val) := by
        ext z
        simp [S, c49, h, e26]
      dsimp only [A,C]
      rw [he, Measure.prod_prod, b98, Finset.card_univ, Fintype.card_fin,
        b43]
      simp [P, W, h]
    · have he : Prod.mk xy ⁻¹' S = ∅ := by ext z; simp [S, c49, h]
      simp [he, W, h]
  change (μ.prod μ).prod (A.prod C) S = P * ∫⁻ z, W z ∂μ.prod μ
  rw [Measure.prod_apply (a12 hB)]
  change (∫⁻ xy, (A.prod C) (Prod.mk xy ⁻¹' S) ∂μ.prod μ) = _
  simp_rw [hslice]
  exact lintegral_const_mul' P W (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
lemma a76 {m u : ℕ} (p : unitInterval) (B : Set (ℝ × ℝ))
    (hB : MeasurableSet B) :
    let μ := Measure.pi (fun _ : Fin m => f89)
    d34 m u p (c49 B) ≤ ENNReal.ofReal (p : ℝ)^m *
      ∫⁻ xy, B.indicator (fun _ => (1 : ENNReal)) (∑ i, xy.1 i, ∑ i, xy.2 i) *
        ENNReal.ofReal (Real.exp (-(p : ℝ)*((∑ i, xy.1 i)+u)*((∑ i, xy.2 i)+u) +
          (p : ℝ)*∑ i, xy.1 i*xy.2 i)) ∂μ.prod μ := by
  have := c33
  rw [a65 p B hB]
  refine mul_le_mul' le_rfl ?_
  apply lintegral_mono_ae
  let μ := Measure.pi (fun _ : Fin m => f89)
  filter_upwards [(measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (c70 m), (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
    (c70 m)] with xy h₁ h₂
  refine mul_le_mul' le_rfl ?_
  have h := d46 (u := u) p (f84 ∘ xy.1) (f84 ∘ xy.2)
  simpa only [Function.comp_apply, f2 (h₁ _), f2 (h₂ _)] using h
noncomputable def c79 {n : ℕ} (z : (Fin n × Fin n) → Bool × ℝ × ℝ) :
    Profile n × Admissibility n :=
  (f47 (fun i j => (z (i,j)).2.1, fun j i => (z (i,j)).2.2), fun e => (z e).1)
lemma c63 (n : ℕ) :
    MeasurePreserving (fun x : Fin n × Fin n → ℝ => fun i j => x (i,j))
      (Measure.pi fun _ : Fin n × Fin n => f89) (f93 n) := by
  have := c33
  refine ⟨(MeasurableEquiv.curry (Fin n) (Fin n) ℝ).measurable, ?_⟩
  have h := Measure.infinitePi_map_curry (fun (_ _ : Fin n) => f89)
  rw [Measure.infinitePi_eq_pi (ι := Fin n × Fin n)] at h
  simp_rw [Measure.infinitePi_eq_pi (ι := Fin n)] at h
  exact h
lemma d8 (n : ℕ) :
    MeasurePreserving (fun x : Fin n × Fin n → ℝ => fun i => x i.swap)
      (Measure.pi fun _ : Fin n × Fin n => f89)
      (Measure.pi fun _ : Fin n × Fin n => f89) := by
  have := c33
  refine ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _, ?_⟩
  have h := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Fin n × Fin n => f89) Prod.swap_injective
  simpa only [Measure.infinitePi_eq_pi] using h
lemma c52 (n : ℕ) (p : unitInterval) :
    MeasurePreserving
      (fun z : (Fin n × Fin n → Bool × ℝ × ℝ) =>
        ((fun i j => (z (i,j)).2.1, fun j i => (z (i,j)).2.2), fun e => (z e).1))
      (Measure.pi fun _ : Fin n × Fin n => g10 p)
      (((f93 n).prod (f93 n)).prod (Admissibility.law n p)) := by
  have := c33
  let I := Fin n × Fin n
  let A := Admissibility.law n p
  let R := f93 n
  have : IsProbabilityMeasure R := by unfold R f93; infer_instance
  have h₁ := measurePreserving_arrowProdEquivProdArrow Bool (ℝ × ℝ) I
    (fun _ => ProbabilityTheory.bernoulliMeasure true false p) (fun _ => f89.prod f89)
  have h₂ := measurePreserving_arrowProdEquivProdArrow ℝ ℝ I (fun _ => f89) (fun _ => f89)
  have h₃ := (c63 n).prod ((c63 n).comp (d8 n))
  have h₄ := (Measure.measurePreserving_swap (μ := A) (ν := R.prod R))
  exact h₄.comp (((MeasurePreserving.id A).prod (h₃.comp h₂)).comp h₁)
set_option maxHeartbeats 800000 in
lemma a64 (n : ℕ) (p : unitInterval) :
    MeasurePreserving (@c79 n)
      (Measure.pi fun _ : Fin n × Fin n => g10 p) (marketLaw n p) := by
  let R := f93 n
  let A := Admissibility.law n p
  have := c33
  have : IsProbabilityMeasure R := by unfold R f93; infer_instance
  have h : MeasurePreserving (fun z : ((Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) × Admissibility n =>
      (f47 z.1,z.2)) ((R.prod R).prod A) (marketLaw n p) :=
    ⟨((b47 n).comp measurable_fst).prodMk measurable_snd, f42 n p⟩
  change MeasurePreserving
    ((fun z : ((Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)) × Admissibility n =>
        (f47 z.1,z.2)) ∘
      (fun z : (Fin n × Fin n → Bool × ℝ × ℝ) =>
        ((fun i j => (z (i,j)).2.1, fun j i => (z (i,j)).2.2), fun e => (z e).1))) _ _
  exact h.comp (c52 n p)
lemma c88 {n : ℕ} (M : PartialMatching n) :
    let m := M.pairs.card
    let u := n-m
    ∃ f g : Fin n ≃ Fin m ⊕ Fin u, ∀ a b,
      (a,b) ∈ M.pairs ↔ ∃ i, f a = .inl i ∧ g b = .inl i := by
  let m := M.pairs.card
  have hmn : m ≤ n := by
    simpa [m, Finset.card_image_of_injOn M.left_inj] using Finset.card_le_univ (M.pairs.image Prod.fst)
  let e : Fin m ⊕ Fin (n-m) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmn))
  obtain ⟨f,g,i,h⟩ := e4 M
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair i (fun j => e (.inl j))
    i.injective (e.injective.comp Sum.inl_injective)
  refine ⟨(f.trans τ).trans e.symm,(g.trans τ).trans e.symm,fun a b => ?_⟩
  rw [h]
  refine exists_congr fun j => ?_
  simp only [Equiv.trans_apply, Equiv.symm_apply_eq, ← hτ j, τ.apply_eq_iff_eq]
lemma c25 (n : ℕ) :
    ∀ᵐ z ∂f93 n, (∀ i, Function.Injective (z i)) ∧
      ∀ i j, z i j ∈ Set.Icc (0 : ℝ) 1 := by
  have := c33
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin n => f89) := inferInstance
  have h (i : Fin n) : ∀ᵐ z ∂f93 n, ∀ j, z i j ∈ Set.Icc (0 : ℝ) 1 :=
    (measurePreserving_eval (fun _ : Fin n => Measure.pi fun _ : Fin n => f89)
      i).quasiMeasurePreserving.ae (c70 n)
  filter_upwards [b85 n, ae_all_iff.mpr h] with z ht hb
  exact ⟨ht,hb⟩
lemma c17 (n : ℕ) (p : unitInterval) :
    ∀ᵐ z ∂Measure.pi (fun _ : Fin n × Fin n => g10 p),
      ((∀ i, Function.Injective fun j => (z (i,j)).2.1) ∧
        ∀ i j, (z (i,j)).2.1 ∈ Set.Icc (0 : ℝ) 1) ∧
      ((∀ j, Function.Injective fun i => (z (i,j)).2.2) ∧
        ∀ j i, (z (i,j)).2.2 ∈ Set.Icc (0 : ℝ) 1) := by
  have := c33
  let R := f93 n
  let A := Admissibility.law n p
  have : IsProbabilityMeasure R := by unfold R f93; infer_instance
  have h₁ := (measurePreserving_fst (μ := R) (ν := R)).comp
    (measurePreserving_fst (μ := R.prod R) (ν := A))
  have h₂ := (measurePreserving_snd (μ := R) (ν := R)).comp
    (measurePreserving_fst (μ := R.prod R) (ν := A))
  let h := c52 n p
  exact Filter.Eventually.and ((h₁.comp h).quasiMeasurePreserving.ae (c25 n))
    ((h₂.comp h).quasiMeasurePreserving.ae (c25 n))
def e93 {n : ℕ} (M : PartialMatching n) (B : Set (ℝ × ℝ)) :
    Set ((Fin n × Fin n) → Bool × ℝ × ℝ) :=
  {z | IsPartialStable (c79 z).1 (c79 z).2 M ∧
    (∑ e ∈ M.pairs, (z e).2.1, ∑ e ∈ M.pairs, (z e).2.2) ∈ B}
lemma a96 {n m u : ℕ} (M : PartialMatching n)
    (f g : Fin n ≃ Fin m ⊕ Fin u) (hlabel : ∀ a b,
      (a,b) ∈ M.pairs ↔ ∃ i, f a = .inl i ∧ g b = .inl i)
    (B : Set (ℝ × ℝ)) (z : Fin n × Fin n → Bool × ℝ × ℝ)
    (hX : ∀ i, Function.Injective fun j => (z (i,j)).2.1)
    (hY : ∀ j, Function.Injective fun i => (z (i,j)).2.2)
    (hx : ∀ i j, (z (i,j)).2.1 ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ j i, (z (i,j)).2.2 ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ e93 M B) :
    b37 (fun e => z (f.symm e.1, g.symm e.2)) ∈
      c49 B := by
  classical
  let a (i : Fin m) := f.symm (.inl i)
  let b (i : Fin m) := g.symm (.inl i)
  let X (i : Fin m) := (z (a i,b i)).2.1
  let Y (i : Fin m) := (z (a i,b i)).2.2
  let P := (c79 z).1
  let A := (c79 z).2
  have hM : IsPartialStable P A M := hz.1
  have hm (i : Fin m) : (a i, b i) ∈ M.pairs :=
    (hlabel _ _).mpr ⟨i, f.apply_symm_apply _, g.apply_symm_apply _⟩
  let em : Fin m ↪ Fin n × Fin n :=
    ⟨fun i => (a i,b i), fun i j he => Sum.inl_injective (f.symm.injective (congrArg Prod.fst he))⟩
  have he : M.pairs = Finset.univ.map em := by
    ext ⟨a',b'⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro h
      obtain ⟨i,hf,hg⟩ := (hlabel a' b').mp h
      exact ⟨i, Prod.ext (f.symm_apply_eq.mpr hf.symm) (g.symm_apply_eq.mpr hg.symm)⟩
    · rintro ⟨i,hi⟩
      exact hi ▸ hm i
  have hXs : (∑ e ∈ M.pairs, (z e).2.1) = ∑ i, X i := by
    rw [he, Finset.sum_map]
    rfl
  have hYs : (∑ e ∈ M.pairs, (z e).2.2) = ∑ i, Y i := by
    rw [he, Finset.sum_map]
    rfl
  have htotal : (∑ i, X i, ∑ i, Y i) ∈ B := by
    rw [← hXs, ← hYs]
    exact hz.2
  have hxcmp (i : Fin n) (v w : Fin n) :
      P.manRank i v < P.manRank i w ↔ (z (i,v)).2.1 < (z (i,w)).2.1 :=
    e11 _ (hX i) v w
  have hycmp (j : Fin n) (v w : Fin n) :
      P.womanRank j v < P.womanRank j w ↔ (z (v,j)).2.2 < (z (w,j)).2.2 :=
    e11 _ (hY j) v w
  have hleft {c : Fin m ⊕ Fin u} {j : Fin n} :
      (z (f.symm c,j)).2.1 ∈ e34 (c.elim (fun i => some (f84 (X i))) (fun _ => none)) →
      ∀ v, (f.symm c,v) ∈ M.pairs → P.manRank (f.symm c) j < P.manRank (f.symm c) v := by
    intro hs v hv
    obtain ⟨i,hi,hv'⟩ := (hlabel _ _).mp hv
    rw [f.apply_symm_apply] at hi
    subst c
    change (z (a i,j)).2.1 < (f84 (X i) : ℝ) at hs
    rw [f2 (hx (a i) (b i))] at hs
    have heq : v = b i := by symm; exact g.symm_apply_eq.mpr hv'.symm
    rw [heq]
    exact (hxcmp _ j _).mpr hs
  have hright {c : Fin m ⊕ Fin u} {i : Fin n} :
      (z (i,g.symm c)).2.2 ∈ e34 (c.elim (fun j => some (f84 (Y j))) (fun _ => none)) →
      ∀ v, (v,g.symm c) ∈ M.pairs → P.womanRank (g.symm c) i < P.womanRank (g.symm c) v := by
    intro hs v hv
    obtain ⟨j,hv',hj⟩ := (hlabel _ _).mp hv
    rw [g.apply_symm_apply] at hj
    subst c
    change (z (i,b j)).2.2 < (f84 (Y j) : ℝ) at hs
    rw [f2 (hy (b j) (a j))] at hs
    have heq : v = a j := by symm; exact f.symm_apply_eq.mpr hv'.symm
    rw [heq]
    exact (hycmp _ i _).mpr hs
  refine ⟨htotal, fun i => hM.1 _ (hm i), ?_⟩
  rintro ⟨⟨c,d⟩,hnd⟩
  have hset : e80 (f84 ∘ X) (f84 ∘ Y) (c,d) =
      e49 (c.elim (fun i => some (f84 (X i))) (fun _ => none))
        (d.elim (fun j => some (f84 (Y j))) (fun _ => none)) := by
    rcases c with i|i <;> rcases d with j|j <;> simp [e80, Function.comp_def]
    intro h
    subst j
    exact (hnd ⟨i,rfl⟩).elim
  change z (f.symm c,g.symm d) ∈ e80 (f84 ∘ X) (f84 ∘ Y) (c,d)
  rw [hset]
  rintro ⟨ha,hx',hy'⟩
  exact hM.2 _ _ ⟨ha, hleft hx', hright hy'⟩
lemma a36 {n : ℕ} (p : unitInterval) (M : PartialMatching n)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    (Measure.pi fun _ : Fin n × Fin n => g10 p) (e93 M B) ≤
      d34 M.pairs.card (n-M.pairs.card) p (c49 B) := by
  have := c33
  have : IsProbabilityMeasure (g10 p) := by unfold g10; infer_instance
  let m := M.pairs.card
  let u := n-m
  obtain ⟨f,g,hlabels⟩ := c88 M
  let e : (Fin n × Fin n) ≃ e59 m u := f.prodCongr g
  let G (z : (Fin n × Fin n) → Bool × ℝ × ℝ) (i : e59 m u) :=
    z (f.symm i.1, g.symm i.2)
  have hG : MeasurePreserving G
      (Measure.pi fun _ : Fin n × Fin n => g10 p)
      (Measure.pi fun _ : e59 m u => g10 p) := by
    convert measurePreserving_piCongrLeft (α := fun _ : e59 m u => Bool × ℝ × ℝ)
      (fun _ => g10 p) e using 1
    funext z i
    have hh := (MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ => Bool × ℝ × ℝ) e z (e.symm i)).symm
    rw [e.apply_symm_apply] at hh
    rcases i with ⟨i,j⟩
    simpa [G, e] using hh
  let F := @b37 m u ∘ G
  have hF := (a29 m u p).comp hG
  have h := a12 (m := m) (u := u) hB
  rw [← hF.measure_preimage h.nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [c17 n p] with z hZ hz
  exact a96 M f g hlabels B z hZ.1.1 hZ.2.1 hZ.1.2 hZ.2.2 hz
noncomputable def d79 (d u : ℕ) (p : unitInterval) (B : Set (ℝ × ℝ)) : ENNReal :=
  ∫⁻ a in Set.Ioc 0 ((d : ℝ)+1), ∫⁻ b in Set.Ioc 0 ((d : ℝ)+1),
    B.indicator (fun _ => (1 : ENNReal)) (a,b) * e38 (d+1) u p a b *
      (ENNReal.ofReal (a^d/(d.factorial : ℝ))*f65 d a) *
      (ENNReal.ofReal (b^d/(d.factorial : ℝ))*f65 d b)
lemma a24 (p : unitInterval) (d u : ℕ)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    d34 (d+1) u p (c49 B) ≤
      ENNReal.ofReal (p : ℝ)^(d+1) * d79 d u p B := by
  refine (a76 p B hB).trans ?_
  refine (mul_le_mul' le_rfl (a0 (by omega) u p B hB)).trans_eq ?_
  congr 1
  let f (z : ℝ × ℝ) := B.indicator (fun _ => (1 : ENNReal)) z * e38 (d+1) u p z.1 z.2
  have hf : Measurable f := by
    refine (measurable_const.indicator hB).mul ?_
    unfold e38
    fun_prop
  exact b28 d f hf
lemma d35 (p : unitInterval) (n d : ℕ) (hn : d+1 ≤ n)
    [Fintype (PartialMatching n)]
    [DecidablePred (fun M : PartialMatching n => M.pairs.card = d+1)]
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    (∑ M : {M : PartialMatching n // M.pairs.card = d+1},
      (Measure.pi fun _ : Fin n × Fin n => g10 p) (e93 M B)) ≤
      ((n.choose (n-(d+1)) : ENNReal)^2 * ((d+1).factorial : ENNReal)) *
        (ENNReal.ofReal (p : ℝ)^(d+1) * d79 d (n-(d+1)) p B) := by
  classical
  let C := ENNReal.ofReal (p : ℝ)^(d+1) * d79 d (n-(d+1)) p B
  calc
    _ ≤ ∑ _M : {M : PartialMatching n // M.pairs.card = d+1}, C := by
      apply Finset.sum_le_sum
      intro M _
      have h := a36 p M.val B hB
      rw [M.2] at h
      exact h.trans (a24 p d (n-(d+1)) B hB)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, e71,
        Nat.choose_symm hn, pow_two, Nat.cast_mul, Nat.cast_mul]
lemma d26 (d : ℕ) (T : ℝ) : f65 d T ≤ 1 := by
  by_cases hT : T = 0
  · simp [f65, hT]
  · rw [f65, if_neg hT]
    exact (ENNReal.div_le_div_right (measure_mono (c74 d T)) _).trans ENNReal.div_self_le_one
lemma f57 {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (d : ℕ) :
    x^d ≤ (x+u)^d * Real.exp (-(d : ℝ)*u/(x+u)) := by
  let A := x+u
  have hA : 0 < A := add_pos_of_pos_of_nonneg hx hu
  have he : x = A*(1-u/A) := by dsimp [A] at *; field_simp; ring
  have hsub : 0 ≤ 1-u/A := sub_nonneg.mpr ((div_le_one hA).mpr (by dsimp [A]; linarith))
  have hexp : 1-u/A ≤ Real.exp (-(u/A)) := by linarith [Real.add_one_le_exp (-(u/A))]
  calc
    _ = A^d * (1-u/A)^d := by rw [← mul_pow, ← he]
    _ ≤ A^d * (Real.exp (-(u/A)))^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsub hexp _) (pow_nonneg hA.le _)
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 2
      ring
lemma c71 {A B p : ℝ} (hA : 0 < A) (hB : 0 < B) (hp : 0 < p) :
    2*Real.sqrt (p/(p*A*B)) ≤ (1/A)+(1/B) := by
  have hAB : 0 < A*B := mul_pos hA hB
  have he : p/(p*A*B) = (A*B)⁻¹ := by field_simp
  have hs : 0 < Real.sqrt (A*B) := Real.sqrt_pos.mpr hAB
  have hA' := Real.sq_sqrt hA.le
  have hB' := Real.sq_sqrt hB.le
  have hamb : 2*Real.sqrt (A*B) ≤ A+B := by
    rw [Real.sqrt_mul hA.le B]
    nlinarith only [sq_nonneg (Real.sqrt A - Real.sqrt B), hA', hB']
  rw [he, Real.sqrt_inv]
  have he₂ : (1/A)+(1/B) = (A+B)/(A*B) := by field_simp; ring
  rw [he₂]
  apply (le_div_iff₀ hAB).2
  rw [show 2*(Real.sqrt (A*B))⁻¹*(A*B) = 2*Real.sqrt (A*B) by
    have h := Real.sq_sqrt hAB.le
    field_simp
    nlinarith only [h]]
  exact hamb
lemma d15 {x y u p : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 ≤ u) (hp : 0 < p) (d : ℕ) :
    x^d*y^d ≤ ((x+u)*(y+u))^d *
      Real.exp (-2*(d : ℝ)*u*Real.sqrt (p/(p*(x+u)*(y+u)))) := by
  let A := x+u
  let B := y+u
  have hA : 0 < A := add_pos_of_pos_of_nonneg hx hu
  have hB : 0 < B := add_pos_of_pos_of_nonneg hy hu
  have he := c71 hA hB hp
  calc
    _ ≤ (A^d * Real.exp (-(d : ℝ)*u/A)) * (B^d * Real.exp (-(d : ℝ)*u/B)) :=
      mul_le_mul (f57 hx hu d) (f57 hy hu d) (pow_nonneg hy.le _)
        (mul_nonneg (pow_nonneg hA.le _) (Real.exp_nonneg _))
    _ = (A*B)^d * Real.exp (-(d : ℝ)*u/A + -(d : ℝ)*u/B) := by
      rw [mul_pow, Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have h := mul_le_mul_of_nonpos_left he (show -(d : ℝ)*u ≤ 0 by
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) hu)
      change -(d : ℝ)*u/A+ -(d : ℝ)*u/B ≤ -2*(d : ℝ)*u*Real.sqrt (p/(p*A*B))
      exact (show _ ≤ _ from (by simpa only [mul_add, mul_one_div] using h)).trans_eq (by ring)
lemma d87 {x y u p : ℝ} {m : ℕ} (hm : 0 < m) (hx : 0 < x) (hy : 0 < y)
    (hu : 0 ≤ u) (hp : 0 ≤ p) :
    -(p*x*y)+(Real.exp 1-1)*p*x*y/m-p*u*(x+y)-p*u^2 ≤
      -(p*(x+u)*(y+u)) + (Real.exp 1-1)*(p*(x+u)*(y+u))/m := by
  have hxy := mul_le_mul (show x ≤ x+u by linarith) (show y ≤ y+u by linarith)
    hy.le (by positivity : 0 ≤ x+u)
  have he : 0 ≤ (Real.exp 1-1) := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  have h := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hxy (mul_nonneg he hp)) (by positivity : (0 : ℝ) ≤ m)
  calc
    _ = -(p*(x+u)*(y+u)) + (Real.exp 1-1)*p*(x*y)/m := by ring
    _ ≤ -(p*(x+u)*(y+u)) + (Real.exp 1-1)*p*((x+u)*(y+u))/m := add_le_add_right h _
    _ = _ := by ring
lemma b50 (t u : ℝ) (f : ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ x in Set.Ioc 0 t, f (x+u)) = ∫⁻ x in Set.Ioc u (t+u), f x := by
  have he : (fun x : ℝ => x+u) ⁻¹' Set.Ioc u (t+u) = Set.Ioc 0 t := by
    ext x
    simp
  rw [← he]
  exact (measurePreserving_add_right (volume : Measure ℝ) u).setLIntegral_comp_preimage measurableSet_Ioc hf
lemma b33 (t u : ℝ) (f : ℝ × ℝ → ENNReal) (hf : Measurable f) :
    (∫⁻ a in Set.Ioc 0 t, ∫⁻ b in Set.Ioc 0 t, f (a+u,b+u)) =
      ∫⁻ a in Set.Ioc u (t+u), ∫⁻ b in Set.Ioc u (t+u), f (a,b) := by
  have hh (a : ℝ) : Measurable (fun b => f (a,b)) := hf.comp (measurable_const.prodMk measurable_id)
  simp_rw [b50 t u _ (hh _)]
  exact b50 t u _ hf.lintegral_prod_right'
noncomputable def f50 (d u : ℕ) (p : unitInterval) (E : Set ℝ) (z : ℝ) : ENNReal :=
  E.indicator (fun _ => (1 : ENNReal)) z *
    ENNReal.ofReal (Real.exp (-z+(Real.exp 1-1)*z/(d+1))) *
    ENNReal.ofReal (Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/z)))
lemma b96 (d u : ℕ) (p : unitInterval) (E : Set ℝ) (hE : MeasurableSet E) :
    Measurable (f50 d u p E) := by
  unfold f50
  exact ((measurable_const.indicator hE).mul (by fun_prop)).mul (by fun_prop)
lemma c37 (d u : ℕ) (p : unitInterval) (hp : 0 < (p : ℝ))
    (E : Set ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    {z : ℝ × ℝ | (p : ℝ)*(z.1+u)*(z.2+u) ∈ E}.indicator (fun _ => (1 : ENNReal)) (x,y) *
      e38 (d+1) u p x y *
        (ENNReal.ofReal (x^d/(d.factorial : ℝ))*f65 d x) *
        (ENNReal.ofReal (y^d/(d.factorial : ℝ))*f65 d y) ≤
      ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2) *
        (ENNReal.ofReal (((x+u)*(y+u))^d) * f50 d u p E ((p : ℝ)*(x+u)*(y+u))) := by
  let A := x+(u : ℝ)
  let B := y+(u : ℝ)
  let z := (p : ℝ)*A*B
  have ha : 0 < A := by dsimp [A]; positivity
  have hb : 0 < B := by dsimp [B]; positivity
  by_cases hE : z ∈ E
  · have he : (x,y) ∈ {z : ℝ × ℝ | (p : ℝ)*(z.1+u)*(z.2+u) ∈ E} := hE
    rw [Set.indicator_of_mem he, one_mul]
    unfold f50
    rw [Set.indicator_of_mem hE, one_mul]
    have hxcap := mul_le_of_le_one_right' (d26 d x)
      (a := ENNReal.ofReal (x^d/(d.factorial : ℝ)))
    have hycap := mul_le_of_le_one_right' (d26 d y)
      (a := ENNReal.ofReal (y^d/(d.factorial : ℝ)))
    have hW : e38 (d+1) u p x y ≤
        ENNReal.ofReal (Real.exp (-z+(Real.exp 1-1)*z/(d+1))) := by
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      simpa only [Nat.cast_add, Nat.cast_one, z, A, B, neg_mul] using
        (d87 (m := d+1) (u := (u : ℝ)) (p := (p : ℝ)) (by omega) hx hy (by positivity) hp.le)
    refine (mul_le_mul' (mul_le_mul' hW hxcap) hycap).trans ?_
    have hpow : x^d/(d.factorial : ℝ) * (y^d/(d.factorial : ℝ)) ≤
        (d.factorial : ℝ)⁻¹^2 * ((A*B)^d * Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/z))) := by
      calc
        _ = (d.factorial : ℝ)⁻¹^2 * (x^d*y^d) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (d15 hx hy (by positivity) hp d) (by positivity)
    have h := ENNReal.ofReal_le_ofReal hpow
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ x^d/(d.factorial : ℝ)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (d.factorial : ℝ)⁻¹^2),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (A*B)^d)] at h
    calc
      _ = ENNReal.ofReal (Real.exp (-z+(Real.exp 1-1)*z/(d+1))) *
          (ENNReal.ofReal (x^d/(d.factorial : ℝ))*ENNReal.ofReal (y^d/(d.factorial : ℝ))) := by
        ac_rfl
      _ ≤ ENNReal.ofReal (Real.exp (-z+(Real.exp 1-1)*z/(d+1))) *
          (ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2) *
            (ENNReal.ofReal ((A*B)^d) * ENNReal.ofReal (Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/z))))) :=
        mul_le_mul' le_rfl h
      _ = _ := by dsimp only [A, B, z]; ac_rfl
  · have he : (x,y) ∉ {z : ℝ × ℝ | (p : ℝ)*(z.1+u)*(z.2+u) ∈ E} := hE
    rw [Set.indicator_of_notMem he, zero_mul, zero_mul, zero_mul]
    exact bot_le
lemma c10 (p : unitInterval) (hp : 0 < (p : ℝ))
    (d u n : ℕ) (hn : d+1+u = n) (E : Set ℝ) (hE : MeasurableSet E) :
    d79 d u p {xy | (p : ℝ)*(xy.1+u)*(xy.2+u) ∈ E} ≤
      ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2) *
        (∫⁻ z in Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
          ENNReal.ofReal ((p : ℝ)⁻¹^(d+1)*z^d) * f50 d u p E z *
            ENNReal.ofReal (Real.log ((p : ℝ)*(n : ℝ)^2/z))) := by
  let t := (d : ℝ)+1
  let C := ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2)
  let F (a b : ℝ) := ENNReal.ofReal ((a*b)^d) * f50 d u p E ((p : ℝ)*a*b)
  have hF : Measurable (Function.uncurry F) := by
    apply Measurable.mul
    · exact ((measurable_fst.mul measurable_snd).pow_const _).ennreal_ofReal
    · exact (b96 d u p E hE).comp ((measurable_fst.const_mul _).mul measurable_snd)
  have ht : t+(u : ℝ) = n := by
    dsimp [t]
    exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsub : Set.Ioc (u : ℝ) (t+u) ⊆ Set.Ioc (0 : ℝ) n := by
    rw [ht]
    exact Set.Ioc_subset_Ioc_left (by positivity)
  have hCt : C ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    _ ≤ ∫⁻ a in Set.Ioc 0 t, ∫⁻ b in Set.Ioc 0 t, C * F (a+u) (b+u) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
      exact c37 d u p hp E ha.1 hb.1
    _ = C * (∫⁻ a in Set.Ioc 0 t, ∫⁻ b in Set.Ioc 0 t, F (a+u) (b+u)) := by
      simp_rw [lintegral_const_mul' C _ hCt]
    _ = C * (∫⁻ a in Set.Ioc (u : ℝ) (t+u), ∫⁻ b in Set.Ioc (u : ℝ) (t+u), F a b) := by
      exact congrArg (C * ·) (b33 t u (Function.uncurry F) hF)
    _ ≤ C * (∫⁻ a in Set.Ioc 0 (n : ℝ), ∫⁻ b in Set.Ioc 0 (n : ℝ), F a b) :=
      mul_le_mul' le_rfl ((lintegral_mono_set hsub).trans (lintegral_mono fun _ => lintegral_mono_set hsub))
    _ = _ := by exact congrArg (C * ·) (d90 d hp hn' _
      (b96 d u p E hE))
noncomputable def e18 (d u n : ℕ) (p : unitInterval) (E : Set ℝ) : ENNReal :=
  ∫⁻ z in E ∩ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
    e89 (p := (p : ℝ)) (d+1) n z *
      ENNReal.ofReal (Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/z)))
lemma b62 (p : unitInterval) (hp : 0 < (p : ℝ)) (d u n : ℕ)
    (E : Set ℝ) {z : ℝ} (hz : z ∈ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2)) :
    (ENNReal.ofReal (p : ℝ)^(d+1) * ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2)) *
      (ENNReal.ofReal ((p : ℝ)⁻¹^(d+1)*z^d) * f50 d u p E z *
        ENNReal.ofReal (Real.log ((p : ℝ)*(n : ℝ)^2/z))) =
      ENNReal.ofReal ((d.factorial : ℝ)⁻¹) *
        E.indicator (fun t => e89 (p := (p : ℝ)) (d+1) n t *
          ENNReal.ofReal (Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/t)))) z := by
  let s : ℝ := d.factorial
  let R := (p : ℝ)*(n : ℝ)^2/z
  have hR : 0 ≤ Real.log R := Real.log_nonneg ((le_div_iff₀ hz.1).mpr
    (by simpa using hz.2))
  have h₁ : ENNReal.ofReal (p : ℝ)^(d+1) * ENNReal.ofReal (s⁻¹^2) *
      ENNReal.ofReal ((p : ℝ)⁻¹^(d+1)*z^d) =
      ENNReal.ofReal s⁻¹ * ENNReal.ofReal (z^d/s) := by
    rw [← ENNReal.ofReal_pow hp.le, ← ENNReal.ofReal_mul (pow_nonneg hp.le _),
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hp.le _) (sq_nonneg _)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ s⁻¹)]
    congr 1
    have h : (p : ℝ)^(d+1)*(p : ℝ)⁻¹^(d+1)=1 := by rw [← mul_pow, mul_inv_cancel₀ hp.ne', one_pow]
    calc
      _ = ((p : ℝ)^(d+1)*(p : ℝ)⁻¹^(d+1))*(s⁻¹^2*z^d) := by ring
      _ = _ := by rw [h]; ring
  have h₂ : ENNReal.ofReal (z^d/s) * ENNReal.ofReal (Real.exp (-z+(Real.exp 1-1)*z/(d+1))) *
      ENNReal.ofReal (Real.log R) = e89 (p := (p : ℝ)) (d+1) n z := by
    have hz₀ : 0 ≤ z^d/s := div_nonneg (pow_nonneg hz.1.le _) (by positivity)
    rw [← ENNReal.ofReal_mul hz₀, ← ENNReal.ofReal_mul (mul_nonneg hz₀ (Real.exp_nonneg _))]
    unfold e89 f23
    rw [Nat.add_sub_cancel, Real.exp_add]
    congr 1
    dsimp [R,s]
    push_cast
    ring
  by_cases hE : z ∈ E
  · unfold f50
    rw [Set.indicator_of_mem hE, Set.indicator_of_mem hE, one_mul]
    calc
      _ = (ENNReal.ofReal (p : ℝ)^(d+1) * ENNReal.ofReal (s⁻¹^2) *
          ENNReal.ofReal ((p : ℝ)⁻¹^(d+1)*z^d)) *
        (ENNReal.ofReal (Real.exp (-z+(Real.exp 1-1)*z/(d+1))) *
          ENNReal.ofReal (Real.log R)) *
        ENNReal.ofReal (Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/z))) := by dsimp [s,R]; ac_rfl
      _ = _ := by rw [h₁]; rw [← h₂]; dsimp [s]; ac_rfl
  · simp [f50, Set.indicator_of_notMem hE]
lemma a37 (p : unitInterval) (hp : 0 < (p : ℝ))
    (d u n : ℕ) (hn : d+1+u = n) (E : Set ℝ) (hE : MeasurableSet E) :
    ENNReal.ofReal (p : ℝ)^(d+1) *
      d79 d u p {xy | (p : ℝ)*(xy.1+u)*(xy.2+u) ∈ E} ≤
        ENNReal.ofReal ((d.factorial : ℝ)⁻¹) * e18 d u n p E := by
  refine (mul_le_mul' le_rfl (c10 p hp d u n hn E hE)).trans_eq ?_
  let C := ENNReal.ofReal (p : ℝ)^(d+1) * ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2)
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  rw [← mul_assoc, ← lintegral_const_mul' C _ hC]
  unfold e18
  rw [← Measure.restrict_restrict hE, ← lintegral_indicator hE,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_congr_fun measurableSet_Ioc fun z hz =>
    b62 p hp d u n E hz
lemma e13 (p : unitInterval) (hp : 0 < (p : ℝ)) (n d : ℕ) (hn : d+1 ≤ n)
    [Fintype (PartialMatching n)]
    [DecidablePred (fun M : PartialMatching n => M.pairs.card = d+1)]
    (E : Set ℝ) (hE : MeasurableSet E) :
    let u := n-(d+1)
    (∑ M : {M : PartialMatching n // M.pairs.card = d+1},
      (Measure.pi fun _ : Fin n × Fin n => g10 p)
        (e93 M {xy | (p : ℝ)*(xy.1+u)*(xy.2+u) ∈ E})) ≤
      ((n.choose u : ENNReal)^2 * ((d+1 : ℕ) : ENNReal)) * e18 d u n p E := by
  let u := n-(d+1)
  let B : Set (ℝ × ℝ) := {xy | (p : ℝ)*(xy.1+u)*(xy.2+u) ∈ E}
  have hB : MeasurableSet B :=
    (show Measurable (fun xy : ℝ × ℝ => (p : ℝ)*(xy.1+u)*(xy.2+u)) by fun_prop) hE
  have hu : d+1+u = n := Nat.add_sub_of_le hn
  refine (d35 p n d hn B hB).trans ?_
  refine (mul_le_mul' le_rfl (a37 p hp d u n hu E hE)).trans_eq ?_
  have h : ((d+1).factorial : ENNReal)*ENNReal.ofReal ((d.factorial : ℝ)⁻¹) =
      ((d+1 : ℕ) : ENNReal) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  change ((n.choose u : ENNReal)^2 * ((d+1).factorial : ENNReal)) *
      (ENNReal.ofReal ((d.factorial : ℝ)⁻¹) * e18 d u n p E) = _
  rw [mul_assoc, ← mul_assoc (((d+1).factorial : ENNReal)), h, ← mul_assoc]
lemma a61 (d u n : ℕ) (p : unitInterval) (E : Set ℝ) :
    e18 d u n p E ≤
      ∫⁻ z in E ∩ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
        e89 (p := (p : ℝ)) (d+1) n z := by
  apply lintegral_mono
  intro z
  apply mul_le_of_le_one_right'
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  have hp : 0 ≤ (2 : ℝ) * d * u * Real.sqrt ((p : ℝ)/z) := by positivity
  linarith
lemma e5 {n : ℕ} (M : PartialMatching n) : M.pairs.card ≤ n := by
  simpa [Finset.card_image_of_injOn M.left_inj] using Finset.card_le_univ (M.pairs.image Prod.fst)
lemma b14 (a : ℝ) (ha : 0 < a) :
    ∃ ρ > 0, ∀ (n u : ℕ), 0 < n → u ≤ n → (u : ℝ)/n ≤ ρ →
      (n.choose u : ℝ)^2 ≤ Real.exp (a*n) := by
  let g := fun v : ℝ => 2 * (v - v * Real.log v)
  have hg : Continuous g :=
    continuous_const.mul (continuous_id.sub Real.continuous_mul_log)
  have hg0 : g 0 = 0 := by simp [g]
  obtain ⟨ε, hε, hεg⟩ := Metric.continuousAt_iff.mp hg.continuousAt a ha
  refine ⟨ε/2, by positivity, ?_⟩
  intro n u hn hu hsmall
  by_cases h0 : u = 0
  · subst u
    simp [Real.one_le_exp (show 0 ≤ a*(n : ℝ) by positivity)]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hu' : 0 < (u : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
  let v := (u : ℝ) / n
  have hv : 0 < v := div_pos hu' hn'
  have hvsmall : dist v 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hv]
    exact hsmall.trans_lt (by linarith)
  have hgsmall := hεg hvsmall
  rw [Real.dist_eq, hg0, sub_zero] at hgsmall
  have hglt := (abs_lt.mp hgsmall).2
  have hlog : Real.log (Real.exp 1 * (n : ℝ) / u) = 1 - Real.log v := by
    rw [show Real.exp 1 * (n : ℝ) / u = Real.exp 1 / v by dsimp [v]; field_simp,
      Real.log_div (Real.exp_ne_zero _) hv.ne', Real.log_exp]
  have hb' : 0 < Real.exp 1 * (n : ℝ) / u := by positivity
  calc
    (n.choose u : ℝ)^2 ≤ ((Real.exp 1 * (n : ℝ) / u)^u)^2 :=
      pow_le_pow_left₀ (by positivity) (d42 n u (Nat.pos_of_ne_zero h0) hu) _
    _ = Real.exp (g v * n) := by
      rw [← Real.exp_log hb', ← Real.exp_nat_mul, ← Real.exp_nat_mul, hlog]
      congr 1
      dsimp [g, v]
      field_simp
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hglt.le hn'.le)
noncomputable def d88 (p : unitInterval) (n m : ℕ) (E : Set ℝ) : ENNReal := by
  classical
  have : Finite (PartialMatching n) := (f48 n p 0).2.1
  letI : Fintype (PartialMatching n) := Fintype.ofFinite _
  exact ∑ M : {M : PartialMatching n // M.pairs.card = m},
    (Measure.pi fun _ : Fin n × Fin n => g10 p)
      (e93 M {xy | (p : ℝ)*(xy.1+(n-m : ℕ))*(xy.2+(n-m : ℕ)) ∈ E})
lemma b89 (p : unitInterval) (hp : 0 < (p : ℝ)) {n m : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (E : Set ℝ) (hE : MeasurableSet E) :
    d88 p n m E ≤ ((n.choose (n-m) : ENNReal)^2 * (m : ENNReal)) *
      (∫⁻ z in E ∩ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
        e89 (p := (p : ℝ)) m n z) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  classical
  have : Finite (PartialMatching n) := (f48 n p 0).2.1
  letI : Fintype (PartialMatching n) := Fintype.ofFinite _
  exact (e13 p hp n d hmn E hE).trans
    (mul_le_mul' le_rfl (a61 d (n-(d+1)) n p E))
lemma a52 (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)^k*Real.exp (-a*(n : ℝ))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => a*(n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp ht).const_mul ((a⁻¹)^k)
  simp only [mul_zero] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, mul_pow, ← neg_mul]
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow, one_mul]
abbrev e21 (n : ℕ) := (Fin n × Fin n) → Bool × ℝ × ℝ
noncomputable def f32 (n : ℕ) (p : unitInterval) : Measure (e21 n) :=
  Measure.pi fun _ : Fin n × Fin n => g10 p
noncomputable def d80 (n : ℕ) (p : unitInterval) : Set (e21 n) :=
  c79 ⁻¹' e97
    ((n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)))
lemma d4 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ∀ i, unitInterval)
    (hc : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop atTop) :
    Tendsto (fun i => f32 (ns i) (p i) (d80 (ns i) (p i))) atTop (𝓝 0) := by
  refine (e17 hns p hc).congr fun i => ?_
  symm
  exact (a64 (ns i) (p i)).measure_preimage
    MeasurableSet.of_discrete.nullMeasurableSet
noncomputable def f6 (n : ℕ) (p : unitInterval) : Finset ℕ :=
  (Finset.range (n+1)).filter fun m => 0 < m ∧ n ≤ 2*m ∧
    ((n-m : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ))
def e12 (m : ℕ) (θ : ℝ) : Set ℝ :=
  {z | (1+θ)*(m : ℝ) < z ∨ z < (1-θ)*(m : ℝ)}
def c69 (n : ℕ) (p : unitInterval) (θ : ℝ) : Set (e21 n) :=
  ⋃ m : ℕ, ⋃ M : {M : PartialMatching n // M.pairs.card = m},
    e93 M.val {xy | (p : ℝ)*(xy.1+(n-m : ℕ))*(xy.2+(n-m : ℕ)) ∈ e12 m θ}
lemma d63 (n m : ℕ) (p : unitInterval) (E : Set ℝ) :
    f32 n p (⋃ M : {M : PartialMatching n // M.pairs.card = m},
      e93 M.val {xy | (p : ℝ)*(xy.1+(n-m : ℕ))*(xy.2+(n-m : ℕ)) ∈ E}) ≤
      d88 p n m E := by
  classical
  have : Finite (PartialMatching n) := (f48 n p 0).2.1
  letI : Fintype (PartialMatching n) := Fintype.ofFinite _
  exact measure_iUnion_fintype_le _ _
lemma b26 {n : ℕ} (hn : 0 < n) (p : unitInterval) (θ : ℝ)
    (hh : ∀ M : PartialMatching n,
      ((n-M.pairs.card : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)) →
        n ≤ 2*M.pairs.card) :
    c69 n p θ ⊆
      d80 n p ∪ ⋃ m ∈ f6 n p,
        ⋃ M : {M : PartialMatching n // M.pairs.card = m},
          e93 M.val {xy | (p : ℝ)*(xy.1+(n-m : ℕ))*(xy.2+(n-m : ℕ)) ∈ e12 m θ} := by
  intro z hz
  obtain ⟨m, hz'⟩ := Set.mem_iUnion.mp hz
  obtain ⟨M,hM⟩ := Set.mem_iUnion.mp hz'
  by_cases h : z ∈ d80 n p
  · exact Or.inl h
  · have hu : ((n-M.val.pairs.card : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)) := by
      by_contra! ha
      exact h ⟨M.val,hM.1,ha⟩
    have hm := hh M.val hu
    have hm_le := e5 M.val
    rw [M.2] at hu hm hm_le
    have hwin : m ∈ f6 n p := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega, hm, hu⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr
      ⟨hwin, Set.mem_iUnion.mpr ⟨M,hM⟩⟩⟩)
lemma b57 {n : ℕ} (hn : 0 < n) (p : unitInterval) (θ : ℝ)
    (hh : ∀ M : PartialMatching n,
      ((n-M.pairs.card : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)) →
        n ≤ 2*M.pairs.card) :
    f32 n p (c69 n p θ) ≤
      f32 n p (d80 n p) +
        ∑ m ∈ f6 n p, d88 p n m (e12 m θ) := by
  let V (m : ℕ) := ⋃ M : {M : PartialMatching n // M.pairs.card = m},
    e93 M.val {xy | (p : ℝ)*(xy.1+(n-m : ℕ))*(xy.2+(n-m : ℕ)) ∈ e12 m θ}
  let μ := f32 n p
  calc
    _ ≤ μ (d80 n p ∪ ⋃ m ∈ f6 n p, V m) :=
      measure_mono (b26 hn p θ hh)
    _ ≤ μ (d80 n p) + μ (⋃ m ∈ f6 n p, V m) := measure_union_le _ _
    _ ≤ _ := add_le_add_right
      ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun m _ => d63 n m p _)) _
lemma b93 {n : ℕ} (hn : 0 < n) (p : unitInterval)
    (hp : 0 < (p : ℝ)) (a b : ℝ) (hb : 0 ≤ b) (E : ℕ → Set ℝ)
    (hE : ∀ m, MeasurableSet (E m))
    (hchoose : ∀ m ∈ f6 n p, (n.choose (n-m) : ℝ)^2 ≤ Real.exp (a*n))
    (hweight : ∀ m ∈ f6 n p,
      (∫⁻ z in E m ∩ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
        e89 (p := (p : ℝ)) m n z) ≤ ENNReal.ofReal b) :
    (∑ m ∈ f6 n p, d88 p n m (E m)) ≤
      ENNReal.ofReal (((n : ℝ)+1)*((n : ℝ)*Real.exp (a*n)*b)) := by
  let F := ENNReal.ofReal ((n : ℝ)*Real.exp (a*n)*b)
  have hF (m : ℕ) (hm : m ∈ f6 n p) :
      d88 p n m (E m) ≤ F := by
    obtain ⟨hmem, hm₀, _, _⟩ := Finset.mem_filter.mp hm
    have hmn : m ≤ n := by have hi := Finset.mem_range.mp hmem; omega
    refine (b89 p hp hm₀ hmn (E m) (hE m)).trans ?_
    have hm' : (m : ENNReal) ≤ n := by exact_mod_cast hmn
    have hc : (n.choose (n-m) : ENNReal)^2 ≤ ENNReal.ofReal (Real.exp (a*n)) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hchoose m hm)
    refine (mul_le_mul' (mul_le_mul' hc hm') (hweight m hm)).trans_eq ?_
    rw [show ENNReal.ofReal (Real.exp (a*n))*(n : ENNReal) =
      ENNReal.ofReal ((n : ℝ)*Real.exp (a*n)) by
        rw [mul_comm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]]
    exact (ENNReal.ofReal_mul (by positivity)).symm
  calc
    _ ≤ ∑ _m ∈ f6 n p, F := Finset.sum_le_sum hF
    _ = ((f6 n p).card : ENNReal)*F := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n+1 : ℕ) : ENNReal)*F := by
      apply mul_le_mul' _ le_rfl
      exact_mod_cast (show (f6 n p).card ≤ n+1 by
        unfold f6
        exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
    _ = _ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), Nat.cast_add, Nat.cast_one]
lemma a19 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ∀ i, unitInterval) (hc : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop atTop)
    (a : ℝ) (ha : 0 < a) :
    ∀ᶠ i in atTop, ∀ m ∈ f6 (ns i) (p i),
      ((ns i).choose (ns i-m) : ℝ)^2 ≤ Real.exp (a*(ns i : ℝ)) := by
  obtain ⟨ρ,hρ,hρ₁⟩ := b14 a ha
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hc
  filter_upwards [hns.eventually_ge_atTop 1, (tendsto_order.mp ht).2 ρ hρ] with i hni hi m hm
  obtain ⟨_, _, _, hU⟩ := Finset.mem_filter.mp hm
  have hns' : (0 : ℝ) < ns i := by exact_mod_cast (show 0 < ns i by omega)
  have hU' : (((ns i-m : ℕ) : ℝ)/(ns i : ℝ)) ≤ ((p i : ℝ)*(ns i : ℝ)) ^ (-(1/4 : ℝ)) :=
    (div_le_iff₀ hns').mpr (by simpa only [mul_comm] using hU)
  exact hρ₁ _ _ (by omega) (Nat.sub_le _ _) (hU'.trans hi.le)
lemma c23 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ∀ i, unitInterval) (hc : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop atTop)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    Tendsto (fun i => f32 (ns i) (p i) (c69 (ns i) (p i) θ))
      atTop (𝓝 0) := by
  obtain ⟨κ,hκ,hγ⟩ := d95 θ hθ hθ'
  have h₀ := d4 hns p hc
  have hPoly := ((a52 (κ/2) (half_pos hκ) 2).comp hns).const_mul (2 : ℝ)
  have hPoly' : Tendsto (fun i => ENNReal.ofReal (2*(ns i : ℝ)^2*Real.exp (-(κ/2)*(ns i : ℝ))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, mul_assoc, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hPoly
  have hsum := h₀.add hPoly'
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum (.of_forall fun _ => bot_le) ?_
  filter_upwards [hns.eventually_ge_atTop 1, hc.eventually_ge_atTop (1 : ℝ),
    b6 p hc, hns.eventually hγ,
    a19 hns p hc (κ/2) (half_pos hκ)] with i hni hi hhalf hγi hCi
  let n := ns i
  have hn : 0 < n := by omega
  have hcpos : 0 < (p i : ℝ)*(ns i : ℝ) := zero_lt_one.trans_le hi
  have hp : 0 < (p i : ℝ) := pos_of_mul_pos_left hcpos (Nat.cast_nonneg _)
  let E (m : ℕ) := e12 m θ
  have hE (m : ℕ) : MeasurableSet (E m) :=
    (measurableSet_lt measurable_const measurable_id).union (measurableSet_lt measurable_id measurable_const)
  have hw (m : ℕ) (hm : m ∈ f6 n (p i)) :
      (∫⁻ z in E m ∩ Set.Ioc 0 ((p i : ℝ)*(n : ℝ)^2),
        e89 (p := (p i : ℝ)) m n z) ≤ ENNReal.ofReal (Real.exp (-κ*(n : ℝ))) :=
    (hγi m (p i : ℝ) (Finset.mem_filter.mp hm).2.2.1 ⟨hp,(p i).2.2⟩).2
  have h := b93 hn (p i) hp (κ/2) (Real.exp (-κ*(n : ℝ)))
    (Real.exp_nonneg _) E hE hCi hw
  refine (b57 hn (p i) θ hhalf).trans (add_le_add_right (h.trans ?_) _)
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc (n : ℝ), ← Real.exp_add,
    show κ/2*(n : ℝ) + -κ*(n : ℝ) = -(κ/2)*(n : ℝ) by ring]
  have hnn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpref : ((n : ℝ)+1)*(n : ℝ) ≤ 2*(n : ℝ)^2 := by nlinarith only [hnn, mul_nonneg (sub_nonneg.mpr hnn) (show (0 : ℝ) ≤ n by positivity)]
  simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right hpref (Real.exp_nonneg (-(κ/2)*(n : ℝ))))
noncomputable def c40 : ℝ :=
  2*Real.exp (2*(Real.exp 1-1)) + (Real.log 2)⁻¹
lemma b15 (d u : ℕ) (p : unitInterval) (hp : 0 < (p : ℝ))
    (E : Set ℝ) (B : Set (ℝ × ℝ)) (δ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hB : (x,y) ∈ B → (p : ℝ)*(x+u)*(y+u) ∈ E ∧
      f65 d x * f65 d y ≤ ENNReal.ofReal δ) :
    B.indicator (fun _ => (1 : ENNReal)) (x,y) *
      e38 (d+1) u p x y *
        (ENNReal.ofReal (x^d/(d.factorial : ℝ))*f65 d x) *
        (ENNReal.ofReal (y^d/(d.factorial : ℝ))*f65 d y) ≤
      (ENNReal.ofReal δ * ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2)) *
        (ENNReal.ofReal (((x+u)*(y+u))^d) * f50 d u p E ((p : ℝ)*(x+u)*(y+u))) := by
  let A := x+(u : ℝ)
  let B' := y+(u : ℝ)
  let z := (p : ℝ)*A*B'
  have ha : 0 < A := by dsimp [A]; positivity
  have hb : 0 < B' := by dsimp [B']; positivity
  by_cases hxy : (x,y) ∈ B
  · obtain ⟨hE, hcap⟩ := hB hxy
    rw [Set.indicator_of_mem hxy, one_mul]
    unfold f50
    rw [Set.indicator_of_mem hE, one_mul]
    have hW : e38 (d+1) u p x y ≤
        ENNReal.ofReal (Real.exp (-z+(Real.exp 1-1)*z/(d+1))) := by
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      simpa only [Nat.cast_add, Nat.cast_one, z, A, B', neg_mul] using
        (d87 (m := d+1) (u := (u : ℝ)) (p := (p : ℝ)) (by omega) hx hy (by positivity) hp.le)
    have hpow : x^d/(d.factorial : ℝ) * (y^d/(d.factorial : ℝ)) ≤
        (d.factorial : ℝ)⁻¹^2 * ((A*B')^d * Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/z))) := by
      calc
        _ = (d.factorial : ℝ)⁻¹^2 * (x^d*y^d) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (d15 hx hy (by positivity) hp d) (by positivity)
    have h := ENNReal.ofReal_le_ofReal hpow
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ x^d/(d.factorial : ℝ)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (d.factorial : ℝ)⁻¹^2),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (A*B')^d)] at h
    calc
      _ = (e38 (d+1) u p x y *
          (ENNReal.ofReal (x^d/(d.factorial : ℝ)) * ENNReal.ofReal (y^d/(d.factorial : ℝ)))) *
          (f65 d x * f65 d y) := by ac_rfl
      _ ≤ (ENNReal.ofReal (Real.exp (-z+(Real.exp 1-1)*z/(d+1))) *
          (ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2) *
            (ENNReal.ofReal ((A*B')^d) * ENNReal.ofReal (Real.exp (-2*(d : ℝ)*u*Real.sqrt ((p : ℝ)/z)))))) *
          ENNReal.ofReal δ := mul_le_mul' (mul_le_mul' hW h) hcap
      _ = _ := by dsimp only [A, B', z]; ac_rfl
  · rw [Set.indicator_of_notMem hxy, zero_mul, zero_mul, zero_mul]
    exact bot_le
lemma b0 (p : unitInterval) (hp : 0 < (p : ℝ))
    (d u n : ℕ) (hn : d+1+u = n) (E : Set ℝ) (hE : MeasurableSet E) (B : Set (ℝ × ℝ)) (δ : ℝ)
    (hB : ∀ x y : ℝ, 0 < x → 0 < y → (x,y) ∈ B → (p : ℝ)*(x+u)*(y+u) ∈ E ∧
      f65 d x * f65 d y ≤ ENNReal.ofReal δ) :
    d79 d u p B ≤
      ENNReal.ofReal δ * (ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2) *
        (∫⁻ z in Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
          ENNReal.ofReal ((p : ℝ)⁻¹^(d+1)*z^d) * f50 d u p E z *
            ENNReal.ofReal (Real.log ((p : ℝ)*(n : ℝ)^2/z)))) := by
  let t := (d : ℝ)+1
  let C := ENNReal.ofReal δ * ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2)
  let F (a b : ℝ) := ENNReal.ofReal ((a*b)^d) * f50 d u p E ((p : ℝ)*a*b)
  have hF : Measurable (Function.uncurry F) := by
    apply Measurable.mul
    · exact ((measurable_fst.mul measurable_snd).pow_const _).ennreal_ofReal
    · exact (b96 d u p E hE).comp ((measurable_fst.const_mul _).mul measurable_snd)
  have ht : t+(u : ℝ) = n := by
    dsimp [t]
    exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsub : Set.Ioc (u : ℝ) (t+u) ⊆ Set.Ioc (0 : ℝ) n := by
    rw [ht]
    exact Set.Ioc_subset_Ioc_left (by positivity)
  have hCt : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  calc
    _ ≤ ∫⁻ a in Set.Ioc 0 t, ∫⁻ b in Set.Ioc 0 t, C * F (a+u) (b+u) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
      exact b15 d u p hp E B δ ha.1 hb.1 (hB a b ha.1 hb.1)
    _ = C * (∫⁻ a in Set.Ioc 0 t, ∫⁻ b in Set.Ioc 0 t, F (a+u) (b+u)) := by
      simp_rw [lintegral_const_mul' C _ hCt]
    _ = C * (∫⁻ a in Set.Ioc (u : ℝ) (t+u), ∫⁻ b in Set.Ioc (u : ℝ) (t+u), F a b) := by
      exact congrArg (C * ·) (b33 t u (Function.uncurry F) hF)
    _ ≤ C * (∫⁻ a in Set.Ioc 0 (n : ℝ), ∫⁻ b in Set.Ioc 0 (n : ℝ), F a b) :=
      mul_le_mul' le_rfl ((lintegral_mono_set hsub).trans (lintegral_mono fun _ => lintegral_mono_set hsub))
    _ = C * (∫⁻ z in Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
          ENNReal.ofReal ((p : ℝ)⁻¹^(d+1)*z^d) * f50 d u p E z *
            ENNReal.ofReal (Real.log ((p : ℝ)*(n : ℝ)^2/z))) := by
      exact congrArg (C * ·) (d90 d hp hn' _
        (b96 d u p E hE))
    _ = _ := mul_assoc _ _ _
lemma f18 (p : unitInterval) (hp : 0 < (p : ℝ))
    (d u n : ℕ) (E : Set ℝ) (hE : MeasurableSet E) :
    ENNReal.ofReal (p : ℝ)^(d+1) * (ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2) *
        (∫⁻ z in Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
          ENNReal.ofReal ((p : ℝ)⁻¹^(d+1)*z^d) * f50 d u p E z *
            ENNReal.ofReal (Real.log ((p : ℝ)*(n : ℝ)^2/z)))) =
      ENNReal.ofReal ((d.factorial : ℝ)⁻¹) * e18 d u n p E := by
  let C := ENNReal.ofReal (p : ℝ)^(d+1) * ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2)
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  rw [← mul_assoc, ← lintegral_const_mul' C _ hC]
  unfold e18
  rw [← Measure.restrict_restrict hE, ← lintegral_indicator hE,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_congr_fun measurableSet_Ioc fun z hz =>
    b62 p hp d u n E hz
lemma d1 (p : unitInterval) (d u : ℕ) (B : Set (ℝ × ℝ)) (w : ℝ)
    (hw : ∀ x y : ℝ, 0 < x → 0 < y → (x,y) ∈ B →
      Real.exp (-(p : ℝ)*u*(x+y) - (p : ℝ)*(u : ℝ)^2) ≤ w) :
    d79 d u p B ≤ ENNReal.ofReal w * d79 d 0 p B := by
  unfold d79
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
  by_cases hab : (a,b) ∈ B
  · rw [Set.indicator_of_mem hab, one_mul, one_mul]
    have h := hw a b ha.1 hb.1 hab
    have hw0 : 0 ≤ w := (Real.exp_pos _).le.trans h
    have hW : e38 (d+1) u p a b ≤ ENNReal.ofReal w * e38 (d+1) 0 p a b := by
      unfold e38
      rw [← ENNReal.ofReal_mul hw0]
      apply ENNReal.ofReal_le_ofReal
      have e1 : ∀ t : ℕ, Real.exp (-(p : ℝ)*a*b + (Real.exp 1-1)*(p : ℝ)*a*b/((d+1 : ℕ) : ℝ) -
          (p : ℝ)*t*(a+b) - (p : ℝ)*(t : ℝ)^2) =
          Real.exp (-(p : ℝ)*a*b + (Real.exp 1-1)*(p : ℝ)*a*b/((d+1 : ℕ) : ℝ)) *
            Real.exp (-(p : ℝ)*t*(a+b) - (p : ℝ)*(t : ℝ)^2) := by
        intro t; rw [← Real.exp_add]; congr 1; ring
      rw [e1 u, e1 0]
      simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Real.exp_zero, mul_one]
      calc _ ≤ Real.exp (-(p : ℝ)*a*b + (Real.exp 1-1)*(p : ℝ)*a*b/((d+1 : ℕ) : ℝ)) * w :=
            mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
        _ = _ := mul_comm _ _
    calc
      _ ≤ (ENNReal.ofReal w * e38 (d+1) 0 p a b) *
          (ENNReal.ofReal (a^d/(d.factorial : ℝ))*f65 d a) *
          (ENNReal.ofReal (b^d/(d.factorial : ℝ))*f65 d b) :=
        mul_le_mul' (mul_le_mul' hW le_rfl) le_rfl
      _ = _ := by ac_rfl
  · rw [Set.indicator_of_notMem hab]; simp
lemma f1 (p : unitInterval) (hp : 0 < (p : ℝ)) (n d : ℕ) (hn : d+1 ≤ n) (hd : 3 ≤ d)
    [Fintype (PartialMatching n)]
    [DecidablePred (fun M : PartialMatching n => M.pairs.card = d+1)]
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (w δ : ℝ)
    (hw : ∀ x y : ℝ, 0 < x → 0 < y → (x,y) ∈ B →
      Real.exp (-(p : ℝ)*((n-(d+1) : ℕ) : ℝ)*(x+y) - (p : ℝ)*((n-(d+1) : ℕ) : ℝ)^2) ≤ w)
    (hδ : ∀ x y : ℝ, 0 < x → 0 < y → (x,y) ∈ B →
      f65 d x * f65 d y ≤ ENNReal.ofReal δ) :
    (∑ M : {M : PartialMatching n // M.pairs.card = d+1},
      (Measure.pi fun _ : Fin n × Fin n => g10 p) (e93 M B)) ≤
      ((n.choose (n-(d+1)) : ENNReal)^2 * ((d+1 : ℕ) : ENNReal)) *
        (ENNReal.ofReal w * (ENNReal.ofReal δ *
          ENNReal.ofReal (c40 * Real.log ((d+1 : ℕ) : ℝ)))) := by
  let u := n-(d+1)
  have h1 := d35 p n d hn B hB
  have h2 := d1 p d u B w hw
  have h3 := b0 p hp d 0 (d+1) rfl Set.univ MeasurableSet.univ B δ
    (fun x y hx hy hxy => ⟨Set.mem_univ _, hδ x y hx hy hxy⟩)
  have h4 := f18 p hp d 0 (d+1) Set.univ MeasurableSet.univ
  have h5 : e18 d 0 (d+1) p Set.univ ≤
      ENNReal.ofReal (c40 * Real.log ((d+1 : ℕ) : ℝ)) :=
    (a61 d 0 (d+1) p Set.univ).trans (by
      rw [Set.univ_inter]
      exact c39 (m := d+1) (n := d+1) (by omega) (by omega) ⟨hp, p.2.2⟩)
  have hfac : ((d+1).factorial : ENNReal)*ENNReal.ofReal ((d.factorial : ℝ)⁻¹) =
      ((d+1 : ℕ) : ENNReal) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  calc
    _ ≤ ((n.choose u : ENNReal)^2 * ((d+1).factorial : ENNReal)) *
        (ENNReal.ofReal (p : ℝ)^(d+1) * d79 d u p B) := h1
    _ ≤ ((n.choose u : ENNReal)^2 * ((d+1).factorial : ENNReal)) *
        (ENNReal.ofReal (p : ℝ)^(d+1) * (ENNReal.ofReal w * (ENNReal.ofReal δ *
          (ENNReal.ofReal ((d.factorial : ℝ)⁻¹^2) *
          (∫⁻ z in Set.Ioc 0 ((p : ℝ)*((d+1 : ℕ) : ℝ)^2),
            ENNReal.ofReal ((p : ℝ)⁻¹^(d+1)*z^d) * f50 d 0 p Set.univ z *
              ENNReal.ofReal (Real.log ((p : ℝ)*((d+1 : ℕ) : ℝ)^2/z))))))) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (h2.trans (mul_le_mul' le_rfl h3)))
    _ = ((n.choose u : ENNReal)^2 * ((d+1).factorial : ENNReal)) *
        (ENNReal.ofReal w * (ENNReal.ofReal δ * (ENNReal.ofReal ((d.factorial : ℝ)⁻¹) *
          e18 d 0 (d+1) p Set.univ))) := by
      rw [← h4]; ring
    _ ≤ ((n.choose u : ENNReal)^2 * ((d+1).factorial : ENNReal)) *
        (ENNReal.ofReal w * (ENNReal.ofReal δ * (ENNReal.ofReal ((d.factorial : ℝ)⁻¹) *
          ENNReal.ofReal (c40 * Real.log ((d+1 : ℕ) : ℝ))))) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl h5)))
    _ = _ := by
      rw [← hfac]; ring
lemma f0 (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    ∑ u ∈ Finset.range (n+1), ((n.choose u : ℝ) * s^u)^2 ≤ Real.exp (2*n*s) := by
  have h1 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.range (n+1))
    (f := fun u => (n.choose u : ℝ) * s^u) (fun u _ => by positivity)
  have h2 : ∑ u ∈ Finset.range (n+1), (n.choose u : ℝ) * s^u = (s+1)^n := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [mul_comm]
  have h3 : (s+1)^n ≤ Real.exp (n*s) := by
    calc (s+1)^n ≤ (Real.exp s)^n := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp s]) n
      _ = _ := by rw [← Real.exp_nat_mul]
  calc
    _ ≤ (∑ u ∈ Finset.range (n+1), (n.choose u : ℝ) * s^u)^2 := h1
    _ = ((s+1)^n)^2 := by rw [h2]
    _ ≤ (Real.exp (n*s))^2 := pow_le_pow_left₀ (by positivity) h3 2
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
lemma c54 (s a : ℝ) (hs : 0 < s) (ha : 0 < a) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)^k * Real.exp (-a * (n : ℝ)^s)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ)^s) atTop atTop :=
    (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
  have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k : ℝ)/s) a ha).comp h1
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply]
  congr 1
  rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hs.ne', Real.rpow_natCast]
lemma f85 (p : unitInterval) (hp : 0 < (p : ℝ)) (d n : ℕ) (hd : 3 ≤ d) (hn : d+1 ≤ n)
    (hn2 : n ≤ 2*(d+1))
    [Fintype (PartialMatching n)]
    [DecidablePred (fun M : PartialMatching n => M.pairs.card = d+1)]
    {h v γ α β : ℝ} (hh : 0 < h) (hh' : h < (3/2 : ℝ)⁻¹) (hv : 0 < v) (hγ : 0 < γ)
    (hα : α = (1+v)/(3/2-h)) (hβ : β = (3/2+(3/2 : ℝ)⁻¹-2*h)/2)
    (hcap : ∀ (d : ℕ) (T : ℝ), 0 < T → f65 d T ≤ ENNReal.ofReal
        (Real.exp (-γ*(d+1 : ℕ)) +
          Real.exp (-((d+1 : ℕ) : ℝ) * Real.exp (-((1+v)*(d+1 : ℕ)/T))))) :
    (∑ M : {M : PartialMatching n // M.pairs.card = d+1},
      (Measure.pi fun _ : Fin n × Fin n => g10 p) (e93 M
        {xy | (3/2-h)*(n : ℝ)/Real.sqrt ((p : ℝ)*n) ≤ xy.1 ∧
          ((3/2 : ℝ)⁻¹-h)*(n : ℝ)/Real.sqrt ((p : ℝ)*n) ≤ xy.2})) ≤
      ((n.choose (n-(d+1)) : ENNReal)^2 * ((d+1 : ℕ) : ENNReal)) *
        (ENNReal.ofReal (Real.exp (-2*((n-(d+1) : ℕ) : ℝ)*β*Real.sqrt ((p : ℝ)*n))) *
          (ENNReal.ofReal (2*Real.exp (-min (γ/2) (1/2)*(n : ℝ)*Real.exp (-α*Real.sqrt ((p : ℝ)*n)))) *
            ENNReal.ofReal (c40 * Real.log ((d+1 : ℕ) : ℝ)))) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set sc := Real.sqrt ((p : ℝ)*n) with hsc_def
  have hsc : 0 < sc := Real.sqrt_pos.mpr (by positivity)
  have hsq : sc*sc = (p : ℝ)*n := Real.mul_self_sqrt (by positivity)
  have hh32 : (0 : ℝ) < 3/2-h := by
    have : (3/2 : ℝ)⁻¹ = 2/3 := by norm_num
    rw [this] at hh'; linarith
  have hh23 : (0 : ℝ) < (3/2 : ℝ)⁻¹-h := by linarith
  set K := min (γ/2) (1/2) with hK
  have hK0 : 0 < K := lt_min (by linarith) (by norm_num)
  have hKγ : K ≤ γ/2 := min_le_left _ _
  have hK2 : K ≤ 1/2 := min_le_right _ _
  have hmeas : MeasurableSet {xy : ℝ × ℝ | (3/2-h)*(n : ℝ)/sc ≤ xy.1 ∧ ((3/2 : ℝ)⁻¹-h)*(n : ℝ)/sc ≤ xy.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  have hpx : ∀ (c x : ℝ), c*(n : ℝ)/sc ≤ x → c*sc ≤ (p : ℝ)*x := by
    intro c x hx
    have h1 := mul_le_mul_of_nonneg_left hx hp.le
    have h2 : (p : ℝ)*(c*(n : ℝ)/sc) = c*sc := by
      calc (p : ℝ)*(c*(n : ℝ)/sc) = c*((p : ℝ)*n)/sc := by ring
        _ = c*(sc*sc)/sc := by rw [hsq]
        _ = _ := by field_simp
    linarith
  refine (f1 p hp n d hn hd _ hmeas (Real.exp (-2*((n-(d+1) : ℕ) : ℝ)*β*sc))
    (2*Real.exp (-K*(n : ℝ)*Real.exp (-α*sc))) ?_ ?_)
  · intro x y hx hy ⟨hx1, hy1⟩
    apply Real.exp_le_exp.mpr
    have hu0 : (0 : ℝ) ≤ ((n-(d+1) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hxy : 2*β*sc ≤ (p : ℝ)*(x+y) := by
      have := hpx _ _ hx1
      have := hpx _ _ hy1
      rw [hβ]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hxy hu0, mul_nonneg (mul_nonneg hp.le hu0) hu0]
  · intro x y hx hy ⟨hx1, hy1⟩
    refine (mul_le_of_le_one_right' (d26 d y)).trans ?_
    refine (hcap d x hx).trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp : Real.exp (-α*sc) ≤ 1 := by
      rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr
      have hα0 : 0 ≤ α := by rw [hα]; positivity
      nlinarith [mul_nonneg hα0 hsc.le]
    have hexp0 : 0 < Real.exp (-α*sc) := Real.exp_pos _
    have hd1 : (n : ℝ) ≤ 2*((d+1 : ℕ) : ℝ) := by exact_mod_cast hn2
    have hd2 : ((d+1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    have hd0 : (0 : ℝ) < ((d+1 : ℕ) : ℝ) := by positivity
    have e1 : Real.exp (-γ*((d+1 : ℕ) : ℝ)) ≤ Real.exp (-K*(n : ℝ)*Real.exp (-α*sc)) := by
      apply Real.exp_le_exp.mpr
      have : K*(n : ℝ)*Real.exp (-α*sc) ≤ γ*((d+1 : ℕ) : ℝ) := by
        calc K*(n : ℝ)*Real.exp (-α*sc) ≤ K*(n : ℝ)*1 :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ ≤ (γ/2)*(2*((d+1 : ℕ) : ℝ)) := by
              rw [mul_one]; exact mul_le_mul hKγ hd1 hnpos.le (by linarith)
          _ = _ := by ring
      linarith
    have e2 : Real.exp (-((d+1 : ℕ) : ℝ) * Real.exp (-((1+v)*((d+1 : ℕ) : ℝ)/x))) ≤
        Real.exp (-K*(n : ℝ)*Real.exp (-α*sc)) := by
      apply Real.exp_le_exp.mpr
      have h3 : (1+v)*((d+1 : ℕ) : ℝ)/x ≤ α*sc := by
        have hxpos : 0 < (3/2-h)*(n : ℝ)/sc := by positivity
        rw [div_le_iff₀ hx]
        have h4 : (3/2-h)*(n : ℝ)/sc ≤ x := hx1
        rw [div_le_iff₀ hsc] at h4
        have : α*sc*x ≥ α*sc*((3/2-h)*(n : ℝ)/sc) := mul_le_mul_of_nonneg_left (by
          rw [div_le_iff₀ hsc]; exact h4) (by rw [hα]; positivity)
        have h5 : α*sc*((3/2-h)*(n : ℝ)/sc) = (1+v)*(n : ℝ) := by
          have hne : (3 : ℝ) - 2*h ≠ 0 := (by linarith : (0:ℝ) < 3 - 2*h).ne'
          rw [hα]; field_simp
        nlinarith [mul_le_mul_of_nonneg_left hd2 (by linarith : (0:ℝ) ≤ 1+v)]
      have h6 : Real.exp (-(α*sc)) ≤ Real.exp (-((1+v)*((d+1 : ℕ) : ℝ)/x)) :=
        Real.exp_le_exp.mpr (by linarith)
      have : K*(n : ℝ)*Real.exp (-α*sc) ≤ ((d+1 : ℕ) : ℝ) * Real.exp (-((1+v)*((d+1 : ℕ) : ℝ)/x)) := by
        calc K*(n : ℝ)*Real.exp (-α*sc) ≤ ((d+1 : ℕ) : ℝ) * Real.exp (-α*sc) := by
              apply mul_le_mul_of_nonneg_right _ hexp0.le
              nlinarith
          _ ≤ _ := by
              apply mul_le_mul_of_nonneg_left _ hd0.le
              rw [neg_mul]; exact h6
      linarith
    linarith
lemma f45 (C m : ℕ) (w δ L : ℝ) (hw : 0 ≤ w) (hδ : 0 ≤ δ) (hL : 0 ≤ L) :
    ((C : ENNReal)^2 * (m : ENNReal)) * (ENNReal.ofReal w * (ENNReal.ofReal δ * ENNReal.ofReal L)) =
      ENNReal.ofReal ((C : ℝ)^2 * m * (w * (δ * L))) := by
  rw [ENNReal.ofReal_mul (show (0:ℝ) ≤ (C : ℝ)^2*m by positivity),
    ENNReal.ofReal_mul (show (0:ℝ) ≤ (C : ℝ)^2 by positivity),
    ENNReal.ofReal_mul hw, ENNReal.ofReal_mul hδ, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
lemma g14 (u : ℕ) (β sc : ℝ) :
    Real.exp (-2*(u : ℝ)*β*sc) = ((Real.exp (-β*sc))^u)^2 := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1; ring
lemma c75 (n : ℕ) (hn : 8 ≤ n) (p : unitInterval) (hp : 0 < (p : ℝ))
    {h v γ α β : ℝ} (hh : 0 < h) (hh' : h < (3/2 : ℝ)⁻¹) (hv : 0 < v) (hγ : 0 < γ)
    (hα : α = (1+v)/(3/2-h)) (hβ : β = (3/2+(3/2 : ℝ)⁻¹-2*h)/2)
    (hcap : ∀ (d : ℕ) (T : ℝ), 0 < T → f65 d T ≤ ENNReal.ofReal
        (Real.exp (-γ*(d+1 : ℕ)) +
          Real.exp (-((d+1 : ℕ) : ℝ) * Real.exp (-((1+v)*(d+1 : ℕ)/T))))) :
    f32 n p {z : e21 n | ∃ M : PartialMatching n,
        IsPartialStable (c79 z).1 (c79 z).2 M ∧
          n ≤ 2*M.pairs.card ∧
          (3/2-h)*(n : ℝ)/Real.sqrt ((p : ℝ)*n) ≤ ∑ e ∈ M.pairs, (z e).2.1 ∧
          ((3/2 : ℝ)⁻¹-h)*(n : ℝ)/Real.sqrt ((p : ℝ)*n) ≤ ∑ e ∈ M.pairs, (z e).2.2} ≤
      ENNReal.ofReal ((n : ℝ) * (2*Real.exp (-min (γ/2) (1/2)*(n : ℝ)*
        Real.exp (-α*Real.sqrt ((p : ℝ)*n)))) * (c40 * Real.log (n : ℝ)) *
        Real.exp (2*(n : ℝ)*Real.exp (-β*Real.sqrt ((p : ℝ)*n)))) := by
  classical
  have : Finite (PartialMatching n) := (f48 n p 0).2.1
  letI : Fintype (PartialMatching n) := Fintype.ofFinite _
  set sc := Real.sqrt ((p : ℝ)*n) with hsc
  set s := Real.exp (-β*sc) with hs
  set δ := 2*Real.exp (-min (γ/2) (1/2)*(n : ℝ)*Real.exp (-α*sc)) with hδ
  have hA : 0 ≤ c40 := by unfold c40; positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hδ0 : 0 ≤ δ := by positivity
  set S := (Finset.range (n+1)).filter (fun m => n ≤ 2*m) with hS
  set B : Set (ℝ × ℝ) := {xy | (3/2-h)*(n : ℝ)/sc ≤ xy.1 ∧ ((3/2 : ℝ)⁻¹-h)*(n : ℝ)/sc ≤ xy.2} with hB
  have hsub : {z : e21 n | ∃ M : PartialMatching n,
        IsPartialStable (c79 z).1 (c79 z).2 M ∧
          n ≤ 2*M.pairs.card ∧
          (3/2-h)*(n : ℝ)/sc ≤ ∑ e ∈ M.pairs, (z e).2.1 ∧
          ((3/2 : ℝ)⁻¹-h)*(n : ℝ)/sc ≤ ∑ e ∈ M.pairs, (z e).2.2} ⊆
      ⋃ m ∈ S, ⋃ M : {M : PartialMatching n // M.pairs.card = m}, e93 M.val B := by
    intro z ⟨M, hM, h2, hX, hY⟩
    exact Set.mem_iUnion.mpr ⟨M.pairs.card, Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := e5 M; omega), h2⟩,
      Set.mem_iUnion.mpr ⟨⟨M, rfl⟩, hM, hX, hY⟩⟩⟩
  have hterm (m : ℕ) (hm : m ∈ S) :
      f32 n p (⋃ M : {M : PartialMatching n // M.pairs.card = m}, e93 M.val B) ≤
      ENNReal.ofReal ((n : ℝ) * δ * (c40 * Real.log (n : ℝ)) *
        (((n.choose (n-m) : ℕ) : ℝ) * s^(n-m))^2) := by
    obtain ⟨hmr, hm2⟩ := Finset.mem_filter.mp hm
    have hmn : m ≤ n := by have := Finset.mem_range.mp hmr; omega
    obtain ⟨d, rfl⟩ : ∃ d, m = d+1 := ⟨m-1, by omega⟩
    refine (measure_iUnion_fintype_le _ _).trans ?_
    have h1 := f85 p hp d n (by omega) hmn hm2 hh hh' hv hγ hα hβ hcap
    refine h1.trans ?_
    have hw0 : 0 ≤ Real.exp (-2*((n-(d+1) : ℕ) : ℝ)*β*sc) := (Real.exp_pos _).le
    have hLm : 0 ≤ c40 * Real.log ((d+1 : ℕ) : ℝ) :=
      mul_nonneg hA (Real.log_nonneg (by exact_mod_cast (show 1 ≤ d+1 by omega)))
    rw [f45 _ _ _ _ _ hw0 hδ0 hLm]
    apply ENNReal.ofReal_le_ofReal
    rw [g14]
    have hlogle : Real.log ((d+1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hmn)
    have hmle : ((d+1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hmn
    have hsq : 0 ≤ (((n.choose (n-(d+1)) : ℕ) : ℝ) * s^(n-(d+1)))^2 := sq_nonneg _
    calc
      _ = (((n.choose (n-(d+1)) : ℕ) : ℝ) * s^(n-(d+1)))^2 *
          (((d+1 : ℕ) : ℝ) * (δ * (c40 * Real.log ((d+1 : ℕ) : ℝ)))) := by ring
      _ ≤ (((n.choose (n-(d+1)) : ℕ) : ℝ) * s^(n-(d+1)))^2 *
          ((n : ℝ) * (δ * (c40 * Real.log (n : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ hsq
        apply mul_le_mul hmle (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogle hA) hδ0)
          (by positivity) hnR.le
      _ = _ := by ring
  calc
    _ ≤ f32 n p (⋃ m ∈ S, ⋃ M : {M : PartialMatching n // M.pairs.card = m},
        e93 M.val B) := measure_mono hsub
    _ ≤ ∑ m ∈ S, f32 n p (⋃ M : {M : PartialMatching n // M.pairs.card = m},
        e93 M.val B) := measure_biUnion_finset_le _ _
    _ ≤ ∑ m ∈ S, ENNReal.ofReal ((n : ℝ) * δ * (c40 * Real.log (n : ℝ)) *
        (((n.choose (n-m) : ℕ) : ℝ) * s^(n-m))^2) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (∑ m ∈ S, (n : ℝ) * δ * (c40 * Real.log (n : ℝ)) *
        (((n.choose (n-m) : ℕ) : ℝ) * s^(n-m))^2) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro m _
      positivity
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [← Finset.mul_sum]
      have hs0 : 0 ≤ s := (Real.exp_pos _).le
      have hc0 : 0 ≤ (n : ℝ) * δ * (c40 * Real.log (n : ℝ)) := by positivity
      have hsum : ∑ m ∈ S, (((n.choose (n-m) : ℕ) : ℝ) * s^(n-m))^2 ≤ Real.exp (2*(n : ℝ)*s) := by
        calc
          _ ≤ ∑ m ∈ Finset.range (n+1), (((n.choose (n-m) : ℕ) : ℝ) * s^(n-m))^2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
          _ = ∑ u ∈ Finset.range (n+1), (((n.choose u : ℕ) : ℝ) * s^u)^2 := by
            have := Finset.sum_range_reflect (fun u => (((n.choose u : ℕ) : ℝ) * s^u)^2) (n+1)
            simpa using this
          _ ≤ _ := f0 s hs0 n
      calc
        _ ≤ (n : ℝ) * δ * (c40 * Real.log (n : ℝ)) * Real.exp (2*(n : ℝ)*s) :=
          mul_le_mul_of_nonneg_left hsum hc0
        _ = _ := by rw [hδ]
lemma d44 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) (p : ∀ i, unitInterval)
    (hc : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop atTop) {C : ℝ} (hC : 0 < C)
    (hcC : ∀ᶠ i in atTop, (p i : ℝ)*(ns i : ℝ) ≤ C*(Real.log (ns i))^2)
    {h v : ℝ} (hh : 0 < h) (hh' : h < (3/2 : ℝ)⁻¹) (hv : 0 < v)
    (hαβ : (1+v)/(3/2-h) < (3/2+(3/2 : ℝ)⁻¹-2*h)/2)
    (hαC : (1+v)/(3/2-h)*Real.sqrt C < 1) :
    Tendsto (fun i => f32 (ns i) (p i) {z : e21 (ns i) |
      ∃ M : PartialMatching (ns i),
        IsPartialStable (c79 z).1 (c79 z).2 M ∧
          ns i ≤ 2*M.pairs.card ∧
          (3/2-h)*(ns i : ℝ)/Real.sqrt ((p i : ℝ)*(ns i)) ≤ ∑ e ∈ M.pairs, (z e).2.1 ∧
          ((3/2 : ℝ)⁻¹-h)*(ns i : ℝ)/Real.sqrt ((p i : ℝ)*(ns i)) ≤ ∑ e ∈ M.pairs, (z e).2.2})
      atTop (𝓝 0) := by
  obtain ⟨γ, hγ, hcap⟩ := f59 hv
  set α := (1+v)/(3/2-h) with hα
  set β := (3/2+(3/2 : ℝ)⁻¹-2*h)/2 with hβ
  set K := min (γ/2) (1/2) with hK
  have hK0 : 0 < K := lt_min (by linarith) (by norm_num)
  have hA : 0 ≤ c40 := by unfold c40; positivity
  have hα0 : 0 < α := by
    have : (3/2 : ℝ)⁻¹ = 2/3 := by norm_num
    rw [hα]; apply div_pos (by linarith); rw [this] at hh'; linarith
  set s := 1 - α*Real.sqrt C with hs
  have hs0 : 0 < s := by linarith
  have hlim := (c54 s (K/2) hs0 (by positivity) 2).comp hns
  have hlim' : Tendsto (fun i => ENNReal.ofReal (2*c40 *
      ((ns i : ℝ)^2*Real.exp (-(K/2)*(ns i : ℝ)^s)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hlim.const_mul (2*c40))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (.of_forall fun _ => bot_le) ?_
  have hsc : Tendsto (fun i => Real.sqrt ((p i : ℝ)*(ns i))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hc
  have hexp : Tendsto (fun i => Real.exp (-(β-α)*Real.sqrt ((p i : ℝ)*(ns i)))) atTop (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hsc.const_mul_atTop (show 0 < β-α by linarith)))
    refine this.congr fun i => ?_
    simp only [Function.comp_apply]; ring_nf
  filter_upwards [hns.eventually_ge_atTop 8, hc.eventually_ge_atTop 1, hcC,
    (tendsto_order.mp hexp).2 (K/4) (by positivity)] with i hni hci hcCi hexpi
  set n := ns i with hn
  set sc := Real.sqrt ((p i : ℝ)*n) with hsc_def
  have hp : 0 < (p i : ℝ) := pos_of_mul_pos_left (by linarith [hci]) (Nat.cast_nonneg _)
  refine (c75 n hni (p i) hp hh hh' hv hγ hα hβ hcap).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hlogn : Real.log (n : ℝ) ≤ n := (Real.log_le_sub_one_of_pos hnR).trans (by linarith)
  have hsc0 : 0 < sc := Real.sqrt_pos.mpr (by positivity)
  have hscle : sc ≤ Real.sqrt C * Real.log n := by
    rw [hsc_def, show Real.sqrt C * Real.log n = Real.sqrt (C*(Real.log n)^2) by
      rw [Real.sqrt_mul hC.le, Real.sqrt_sq hL0]]
    exact Real.sqrt_le_sqrt hcCi
  have hns_le : (n : ℝ)^s ≤ (n : ℝ) * Real.exp (-α*sc) := by
    rw [Real.rpow_def_of_pos hnR]
    have : Real.log n * s = Real.log n + (-α*(Real.sqrt C * Real.log n)) := by rw [hs]; ring
    rw [this, Real.exp_add, Real.exp_log hnR]
    apply mul_le_mul_of_nonneg_left _ hnR.le
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hscle hα0.le]
  have hbeta : Real.exp (-β*sc) ≤ Real.exp (-α*sc) * (K/4) := by
    calc Real.exp (-β*sc) = Real.exp (-α*sc) * Real.exp (-(β-α)*sc) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexpi.le (Real.exp_nonneg _)
  have hmain : -K*(n : ℝ)*Real.exp (-α*sc) + 2*(n : ℝ)*Real.exp (-β*sc) ≤ -(K/2)*(n : ℝ)^s := by
    have h1 : 2*(n : ℝ)*Real.exp (-β*sc) ≤ (K/2)*((n : ℝ)*Real.exp (-α*sc)) := by
      calc 2*(n : ℝ)*Real.exp (-β*sc) ≤ 2*(n : ℝ)*(Real.exp (-α*sc) * (K/4)) :=
            mul_le_mul_of_nonneg_left hbeta (by positivity)
        _ = _ := by ring
    nlinarith
  have hexp_le : Real.exp (-K*(n : ℝ)*Real.exp (-α*sc)) * Real.exp (2*(n : ℝ)*Real.exp (-β*sc)) ≤
      Real.exp (-(K/2)*(n : ℝ)^s) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hmain
  calc
    _ = 2*(c40*(n : ℝ)*Real.log n) *
        (Real.exp (-K*(n : ℝ)*Real.exp (-α*sc)) *
          Real.exp (2*(n : ℝ)*Real.exp (-β*sc))) := by ring
    _ ≤ 2*(c40*(n : ℝ)*(n : ℝ)) * Real.exp (-(K/2)*(n : ℝ)^s) := by
      calc _ ≤ 2*(c40*(n : ℝ)*Real.log n) * Real.exp (-(K/2)*(n : ℝ)^s) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
            have := mul_le_mul_of_nonneg_left hlogn (mul_nonneg hA hnR.le)
            linarith
    _ = _ := by ring
def g11 {m u : ℕ} (i j : Fin m) (h : i ≠ j) : d97 m u :=
  ⟨(.inl i, .inl j), by
    rintro ⟨k, hk⟩
    simp only [f5, Prod.mk.injEq, Sum.inl.injEq] at hk
    exact h (hk.1.symm.trans hk.2)⟩
abbrev g7 (m : ℕ) := {k : Fin m × Fin m // k.1 ≠ k.2}
lemma d57 {m : ℕ} (g : Fin m → Fin m → ℝ) :
    ∑ k : g7 m, g k.1.1 k.1.2 = ∑ i, ∑ j ∈ Finset.univ.erase i, g i j := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun k : Fin m × Fin m => k.1 ≠ k.2)
    (by simp) (fun k : Fin m × Fin m => g k.1 k.2), Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.filter_ne]
noncomputable def f94 {m u : ℕ} (x y : Fin m → unitInterval)
    (off : d97 m u → Bool × ℝ × ℝ) : ℝ :=
  ∑ k : g7 m, e91 (f43 (x k.1.1) (y k.1.2))
    (off (g11 k.1.1 k.1.2 k.2))
def e42 (x y : unitInterval) : Set (Bool × ℝ × ℝ) :=
  {true} ×ˢ (Set.Ici (x : ℝ) ×ˢ Set.Iio (y : ℝ))
noncomputable def f37 {m u : ℕ} (x y : Fin m → unitInterval)
    (off : d97 m u → Bool × ℝ × ℝ) : ℝ :=
  ∑ k : g7 m, e91 (e42 (x k.1.2) (y k.1.1))
    (off (g11 k.1.2 k.1.1 k.2.symm))
lemma d76 {n m u : ℕ} (M : PartialMatching n) (f g : Fin n ≃ Fin m ⊕ Fin u)
    (hlabel : ∀ a b, (a,b) ∈ M.pairs ↔ ∃ i, f a = .inl i ∧ g b = .inl i)
    (z : Fin n × Fin n → Bool × ℝ × ℝ)
    (hX : ∀ i, Function.Injective fun j => (z (i,j)).2.1)
    (hY : ∀ j, Function.Injective fun i => (z (i,j)).2.2)
    (hx : ∀ i j, (z (i,j)).2.1 ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ j i, (z (i,j)).2.2 ∈ Set.Icc (0 : ℝ) 1)
    (hM : IsPartialStable (c79 z).1 (c79 z).2 M) :
    (totalWifeRank (c79 z).1 (c79 z).2 M : ℝ) = m +
      f94 (u := u) (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
        (fun e => z (f.symm e.val.1, g.symm e.val.2)) := by
  classical
  let a (i : Fin m) := f.symm (.inl i)
  let b (i : Fin m) := g.symm (.inl i)
  let X (i : Fin m) := (z (a i, b i)).2.1
  let Y (i : Fin m) := (z (a i, b i)).2.2
  let P := (c79 z).1
  let A := (c79 z).2
  have hm (i : Fin m) : (a i, b i) ∈ M.pairs :=
    (hlabel _ _).mpr ⟨i, f.apply_symm_apply _, g.apply_symm_apply _⟩
  let em : Fin m ↪ Fin n × Fin n :=
    ⟨fun i => (a i,b i), fun i j he => Sum.inl_injective (f.symm.injective (congrArg Prod.fst he))⟩
  have he : M.pairs = Finset.univ.map em := by
    ext ⟨a',b'⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro h
      obtain ⟨i,hf,hg⟩ := (hlabel a' b').mp h
      exact ⟨i, Prod.ext (f.symm_apply_eq.mpr hf.symm) (g.symm_apply_eq.mpr hg.symm)⟩
    · rintro ⟨i,hi⟩
      exact hi ▸ hm i
  have hxcmp (i : Fin n) (v w : Fin n) :
      P.manRank i v < P.manRank i w ↔ (z (i,v)).2.1 < (z (i,w)).2.1 :=
    e11 _ (hX i) v w
  have hycmp (j : Fin n) (v w : Fin n) :
      P.womanRank j v < P.womanRank j w ↔ (z (v,j)).2.2 < (z (w,j)).2.2 :=
    e11 _ (hY j) v w
  have hpl (i : Fin m) (w' : Fin n) (h : (a i, w') ∈ M.pairs) : w' = b i := by
    obtain ⟨i', hi', hw'⟩ := (hlabel _ _).mp h
    have : f (a i) = .inl i := f.apply_symm_apply _
    rw [this] at hi'
    have hii := Sum.inl.inj hi'
    subst hii
    exact g.eq_symm_apply.mpr hw'
  have hpr (j : Fin m) (m' : Fin n) (h : (m', b j) ∈ M.pairs) : m' = a j := by
    obtain ⟨i', hm', hj'⟩ := (hlabel _ _).mp h
    have : g (b j) = .inl j := g.apply_symm_apply _
    rw [this] at hj'
    have hii := Sum.inl.inj hj'
    subst hii
    exact f.eq_symm_apply.mpr hm'
  have hpr' (v : Fin n) (hv : ∀ j, v ≠ b j) (m' : Fin n) : (m', v) ∉ M.pairs := by
    intro h
    obtain ⟨i', _, hg⟩ := (hlabel _ _).mp h
    exact hv i' (g.eq_symm_apply.mpr hg)
  have hcount (i : Fin m) :
      (Finset.univ.filter fun v => A (a i, v) = true ∧ P.manRank (a i) v < P.manRank (a i) (b i)).card =
      ((Finset.univ.erase i).filter fun j =>
        z (a i, b j) ∈ f43 (f84 (X i)) (f84 (Y j))).card := by
    symm
    refine Finset.card_bij (fun j _ => b j) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
      obtain ⟨hz1, hz2, hz3⟩ := hj2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact (Set.mem_singleton_iff.mp hz1)
      · rw [hxcmp]
        have := hz2
        simp only [Set.mem_Iio] at this
        rwa [f2 (hx (a i) (b i))] at this
    · intro j₁ _ j₂ _ h
      exact Sum.inl_injective (g.symm.injective h)
    · intro v hv
      obtain ⟨_, hA, hr⟩ := Finset.mem_filter.mp hv
      have hvmatched : ∃ j, v = b j := by
        by_contra hcon
        push_neg at hcon
        refine hM.2 (a i) v ⟨hA, ?_, fun m' hm' => (hpr' v hcon m' hm').elim⟩
        intro w' hw'
        rw [hpl i w' hw']
        exact hr
      obtain ⟨j, rfl⟩ := hvmatched
      have hji : j ≠ i := by
        rintro rfl
        exact lt_irrefl _ hr
      have hxlt : (z (a i, b j)).2.1 < X i := (hxcmp _ _ _).mp hr
      have hylt : ¬ (z (a i, b j)).2.2 < Y j := by
        intro hyl
        refine hM.2 (a i) (b j) ⟨hA, ?_, ?_⟩
        · intro w' hw'
          rw [hpl i w' hw']
          exact hr
        · intro m' hm'
          rw [hpr j m' hm']
          exact (hycmp _ _ _).mpr hyl
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, ?_⟩, rfl⟩
      refine ⟨hA, ?_, ?_⟩
      · show (z (a i, b j)).2.1 < ((f84 (X i) : unitInterval) : ℝ)
        rw [f2 (hx (a i) (b i))]; exact hxlt
      · show ((f84 (Y j) : unitInterval) : ℝ) ≤ (z (a i, b j)).2.2
        rw [f2 (hy (b j) (a j))]; exact not_lt.mp hylt
  have hW : (totalWifeRank P A M : ℝ) = ∑ i : Fin m, (1 + ((Finset.univ.filter fun v =>
      A (a i, v) = true ∧ P.manRank (a i) v < P.manRank (a i) (b i)).card : ℝ)) := by
    unfold totalWifeRank
    rw [he, Finset.sum_map, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [wifeRank, Nat.cast_add, Nat.cast_one]
    rfl
  have hC : f94 (u := u) (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
        (fun e => z (f.symm e.val.1, g.symm e.val.2)) =
      ∑ i : Fin m, (((Finset.univ.erase i).filter fun j =>
        z (a i, b j) ∈ f43 (f84 (X i)) (f84 (Y j))).card : ℝ) := by
    unfold f94
    have hk : ∀ k : g7 m, e91
        (f43 ((f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1) k.1.1)
          ((f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) k.1.2))
        ((fun e : d97 m u => z (f.symm e.val.1, g.symm e.val.2))
          (g11 k.1.1 k.1.2 k.2)) =
        (fun i j : Fin m => if h : i ≠ j then e91
          (f43 (f84 (X i)) (f84 (Y j))) (z (a i, b j)) else 0)
          k.1.1 k.1.2 := fun k => by
      simp only [dif_pos k.2]; rfl
    rw [Finset.sum_congr rfl (fun k _ => hk k)]
    refine (d57 (fun i j : Fin m => if h : i ≠ j then e91
          (f43 (f84 (X i)) (f84 (Y j))) (z (a i, b j)) else 0)).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [dif_pos (Finset.ne_of_mem_erase hj).symm]
    simp only [e91, Set.indicator_apply]
  rw [hW, hC, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact_mod_cast hcount i
lemma c83 {n m u : ℕ} (M : PartialMatching n) (f g : Fin n ≃ Fin m ⊕ Fin u)
    (hlabel : ∀ a b, (a,b) ∈ M.pairs ↔ ∃ i, f a = .inl i ∧ g b = .inl i)
    (z : Fin n × Fin n → Bool × ℝ × ℝ)
    (hX : ∀ i, Function.Injective fun j => (z (i,j)).2.1)
    (hY : ∀ j, Function.Injective fun i => (z (i,j)).2.2)
    (hx : ∀ i j, (z (i,j)).2.1 ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ j i, (z (i,j)).2.2 ∈ Set.Icc (0 : ℝ) 1)
    (hM : IsPartialStable (c79 z).1 (c79 z).2 M) :
    (totalHusbandRank (c79 z).1 (c79 z).2 M : ℝ) = m +
      f37 (u := u) (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
        (fun e => z (f.symm e.val.1, g.symm e.val.2)) := by
  classical
  let a (i : Fin m) := f.symm (.inl i)
  let b (i : Fin m) := g.symm (.inl i)
  let X (i : Fin m) := (z (a i, b i)).2.1
  let Y (i : Fin m) := (z (a i, b i)).2.2
  let P := (c79 z).1
  let A := (c79 z).2
  have hm (i : Fin m) : (a i, b i) ∈ M.pairs :=
    (hlabel _ _).mpr ⟨i, f.apply_symm_apply _, g.apply_symm_apply _⟩
  let em : Fin m ↪ Fin n × Fin n :=
    ⟨fun i => (a i,b i), fun i j he => Sum.inl_injective (f.symm.injective (congrArg Prod.fst he))⟩
  have he : M.pairs = Finset.univ.map em := by
    ext ⟨a',b'⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro h
      obtain ⟨i,hf,hg⟩ := (hlabel a' b').mp h
      exact ⟨i, Prod.ext (f.symm_apply_eq.mpr hf.symm) (g.symm_apply_eq.mpr hg.symm)⟩
    · rintro ⟨i,hi⟩
      exact hi ▸ hm i
  have hxcmp (i : Fin n) (v w : Fin n) :
      P.manRank i v < P.manRank i w ↔ (z (i,v)).2.1 < (z (i,w)).2.1 :=
    e11 _ (hX i) v w
  have hycmp (j : Fin n) (v w : Fin n) :
      P.womanRank j v < P.womanRank j w ↔ (z (v,j)).2.2 < (z (w,j)).2.2 :=
    e11 _ (hY j) v w
  have hpl (i : Fin m) (w' : Fin n) (h : (a i, w') ∈ M.pairs) : w' = b i := by
    obtain ⟨i', hi', hw'⟩ := (hlabel _ _).mp h
    have : f (a i) = .inl i := f.apply_symm_apply _
    rw [this] at hi'
    have hii := Sum.inl.inj hi'
    subst hii
    exact g.eq_symm_apply.mpr hw'
  have hpr (j : Fin m) (m' : Fin n) (h : (m', b j) ∈ M.pairs) : m' = a j := by
    obtain ⟨i', hm', hj'⟩ := (hlabel _ _).mp h
    have : g (b j) = .inl j := g.apply_symm_apply _
    rw [this] at hj'
    have hii := Sum.inl.inj hj'
    subst hii
    exact f.eq_symm_apply.mpr hm'
  have hpl' (v : Fin n) (hv : ∀ j, v ≠ a j) (w' : Fin n) : (v, w') ∉ M.pairs := by
    intro h
    obtain ⟨i', hf, _⟩ := (hlabel _ _).mp h
    exact hv i' (f.eq_symm_apply.mpr hf)
  have hmatchedm (v : Fin n) : (∃ j, v = a j) ∨ ∀ j, v ≠ a j := by
    by_cases h : ∃ j, v = a j
    · exact Or.inl h
    · push_neg at h; exact Or.inr h
  have hcount (i : Fin m) :
      (Finset.univ.filter fun v => A (v, b i) = true ∧ P.womanRank (b i) v < P.womanRank (b i) (a i)).card =
      ((Finset.univ.erase i).filter fun j =>
        z (a j, b i) ∈ e42 (f84 (X j)) (f84 (Y i))).card := by
    symm
    refine Finset.card_bij (fun j _ => a j) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
      obtain ⟨hz1, hz2, hz3⟩ := hj2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact (Set.mem_singleton_iff.mp hz1)
      · rw [hycmp]
        have := hz3
        simp only [Set.mem_Iio] at this
        rwa [f2 (hy (b i) (a i))] at this
    · intro j₁ _ j₂ _ h
      exact Sum.inl_injective (f.symm.injective h)
    · intro v hv
      obtain ⟨_, hA, hr⟩ := Finset.mem_filter.mp hv
      have hvmatched : ∃ j, v = a j := by
        by_contra hcon
        push_neg at hcon
        refine hM.2 v (b i) ⟨hA, fun w' hw' => (hpl' v hcon w' hw').elim, ?_⟩
        intro m' hm'
        rw [hpr i m' hm']
        exact hr
      obtain ⟨j, rfl⟩ := hvmatched
      have hji : j ≠ i := by
        rintro rfl
        exact lt_irrefl _ hr
      have hylt : (z (a j, b i)).2.2 < Y i := (hycmp _ _ _).mp hr
      have hxlt : ¬ (z (a j, b i)).2.1 < X j := by
        intro hxl
        refine hM.2 (a j) (b i) ⟨hA, ?_, ?_⟩
        · intro w' hw'
          rw [hpl j w' hw']
          exact (hxcmp _ _ _).mpr hxl
        · intro m' hm'
          rw [hpr i m' hm']
          exact hr
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, ?_⟩, rfl⟩
      refine ⟨hA, ?_, ?_⟩
      · show ((f84 (X j) : unitInterval) : ℝ) ≤ (z (a j, b i)).2.1
        rw [f2 (hx (a j) (b j))]; exact not_lt.mp hxlt
      · show (z (a j, b i)).2.2 < ((f84 (Y i) : unitInterval) : ℝ)
        rw [f2 (hy (b i) (a i))]; exact hylt
  have hW : (totalHusbandRank P A M : ℝ) = ∑ i : Fin m, (1 + ((Finset.univ.filter fun v =>
      A (v, b i) = true ∧ P.womanRank (b i) v < P.womanRank (b i) (a i)).card : ℝ)) := by
    unfold totalHusbandRank
    rw [he, Finset.sum_map, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [husbandRank, Nat.cast_add, Nat.cast_one]
    rfl
  have hC : f37 (u := u) (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
        (fun e => z (f.symm e.val.1, g.symm e.val.2)) =
      ∑ i : Fin m, (((Finset.univ.erase i).filter fun j =>
        z (a j, b i) ∈ e42 (f84 (X j)) (f84 (Y i))).card : ℝ) := by
    unfold f37
    have hk : ∀ k : g7 m, e91
        (e42 ((f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1) k.1.2)
          ((f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) k.1.1))
        ((fun e : d97 m u => z (f.symm e.val.1, g.symm e.val.2))
          (g11 k.1.2 k.1.1 k.2.symm)) =
        (fun i j : Fin m => if h : i ≠ j then e91
          (e42 (f84 (X j)) (f84 (Y i))) (z (a j, b i)) else 0)
          k.1.1 k.1.2 := fun k => by
      simp only [dif_pos k.2]; rfl
    rw [Finset.sum_congr rfl (fun k _ => hk k)]
    refine (d57 (fun i j : Fin m => if h : i ≠ j then e91
          (e42 (f84 (X j)) (f84 (Y i))) (z (a j, b i)) else 0)).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [dif_pos (Finset.ne_of_mem_erase hj).symm]
    simp only [e91, Set.indicator_apply]
  rw [hW, hC, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact_mod_cast hcount i
lemma e41 {ι κ : Type*} [Fintype ι] [Fintype κ] (φ : κ → ι)
    (hφ : Function.Injective φ)
    (ν : ι → Measure (Bool × ℝ × ℝ)) [∀ i, IsProbabilityMeasure (ν i)]
    (E : ι → Set (Bool × ℝ × ℝ)) (hE : ∀ i, MeasurableSet (E i))
    (R : κ → Set (Bool × ℝ × ℝ)) (hR : ∀ k, MeasurableSet (R k)) {v : ℝ} (hv : 0 < v) :
    (Measure.pi ν) (Set.univ.pi E ∩ {w | v ≤ |(∑ k, e91 (R k) (w (φ k))) -
        ∑ k, (ProbabilityTheory.cond (ν (φ k)) (E (φ k))).real (R k)|}) ≤
      ENNReal.ofReal (2 * Real.exp (-v^2/(4*((∑ k, (ProbabilityTheory.cond (ν (φ k)) (E (φ k))).real (R k)) + v)))) *
        (Measure.pi ν) (Set.univ.pi E) := by
  classical
  set S := Set.univ.pi E with hSdef
  have hS : MeasurableSet S := MeasurableSet.univ_pi hE
  by_cases h0 : (Measure.pi ν) S = 0
  · have : (Measure.pi ν) (S ∩ {w | v ≤ |(∑ k, e91 (R k) (w (φ k))) -
        ∑ k, (ProbabilityTheory.cond (ν (φ k)) (E (φ k))).real (R k)|}) = 0 :=
      measure_mono_null Set.inter_subset_left h0
    rw [this]; exact bot_le
  have hνE : ∀ i, ν i (E i) ≠ 0 := by
    intro i hi
    apply h0
    rw [hSdef, Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  have hprob : ∀ i, IsProbabilityMeasure (ProbabilityTheory.cond (ν i) (E i)) :=
    fun i => ProbabilityTheory.cond_isProbabilityMeasure (hνE i)
  have hcond : ProbabilityTheory.cond (Measure.pi ν) S =
      Measure.pi (fun i => ProbabilityTheory.cond (ν i) (E i)) := d82 ν E hE
  set μ' := Measure.pi (fun i => ProbabilityTheory.cond (ν i) (E i)) with hμ'
  let R'' : ι → Set (Bool × ℝ × ℝ) := fun i => if h : ∃ k, φ k = i then R h.choose else ∅
  have hR'' (k : κ) : R'' (φ k) = R k := by
    have h : ∃ k', φ k' = φ k := ⟨k, rfl⟩
    simp only [R'', dif_pos h]
    rw [hφ h.choose_spec]
  have hmeas'' (i : ι) : MeasurableSet (R'' i) := by
    by_cases h : ∃ k, φ k = i
    · simp only [R'', dif_pos h]; exact hR _
    · simp only [R'', dif_neg h]; exact MeasurableSet.empty
  have hind0 := ProbabilityTheory.iIndepFun_pi (μ := fun i => ProbabilityTheory.cond (ν i) (E i))
    (X := fun i (t : Bool × ℝ × ℝ) => e91 (R'' i) t)
    (fun i => (measurable_const.indicator (hmeas'' i)).aemeasurable)
  have hind1 := hind0.precomp hφ
  let E' (k : κ) : Set (ι → Bool × ℝ × ℝ) := (fun w => w (φ k)) ⁻¹' R k
  have hE' (k : κ) : MeasurableSet (E' k) := (measurable_pi_apply (φ k)) (hR k)
  have hbv (k : κ) (w : ι → Bool × ℝ × ℝ) : e91 (E' k) w = e91 (R k) (w (φ k)) := by
    simp only [e91, E', Set.indicator_apply, Set.mem_preimage]
  have hind : ProbabilityTheory.iIndepFun (fun k w => e91 (E' k) w) μ' := by
    refine hind1.congr (fun k => Filter.Eventually.of_forall fun w => ?_)
    show e91 (R'' (φ k)) (w (φ k)) = e91 (E' k) w
    rw [hbv, hR'']
  have hreal (k : κ) : μ'.real (E' k) = (ProbabilityTheory.cond (ν (φ k)) (E (φ k))).real (R k) := by
    simp only [Measure.real, E']
    rw [(measurePreserving_eval (fun i => ProbabilityTheory.cond (ν i) (E i)) (φ k)).measure_preimage
      (hR k).nullMeasurableSet]
  have htail := e78 μ' Finset.univ E' hE' hind hv
  simp only [hreal, hbv] at htail
  calc
    _ = (ProbabilityTheory.cond (Measure.pi ν) S) {w | v ≤ |(∑ k, e91 (R k) (w (φ k))) -
        ∑ k, (ProbabilityTheory.cond (ν (φ k)) (E (φ k))).real (R k)|} * (Measure.pi ν) S := by
      rw [ProbabilityTheory.cond_mul_eq_inter' hS (measure_ne_top _ _)]
    _ ≤ _ := by
      rw [hcond]
      exact mul_le_mul' htail le_rfl
lemma b65 (p x y : unitInterval)
    (h : 0 < 1 - (p : ℝ) * (x : ℝ) * (y : ℝ)) :
    ProbabilityTheory.cond (g10 p) (e49 (some x) (some y))
      (e42 x y) =
      ENNReal.ofReal ((p : ℝ) * (1-x) * y / (1-(p : ℝ)*x*y)) := by
  have := c33
  have : IsProbabilityMeasure (g10 p) := by unfold g10; infer_instance
  let E := e49 (some x) (some y)
  let R := e42 x y
  have hE : MeasurableSet E := ((measurableSet_singleton _).prod
    (measurableSet_Iio.prod measurableSet_Iio)).compl
  have hsub : R ⊆ E := by
    intro z hz hbad
    exact (not_lt_of_ge (show (x : ℝ) ≤ z.2.1 from hz.2.1)) (show z.2.1 < (x : ℝ) from hbad.2.1)
  have hmass := c78 p (some x) (some y)
  change ProbabilityTheory.cond (g10 p) E R = _
  rw [ProbabilityTheory.cond_apply hE, Set.inter_eq_right.mpr hsub, hmass]
  have hy : f89 (Set.Iio (y : ℝ)) = ENNReal.ofReal (y : ℝ) :=
    c6 (some y)
  have hx : f89 (Set.Ici (x : ℝ)) = ENNReal.ofReal (1-(x : ℝ)) := by
    rw [f89, Measure.restrict_apply measurableSet_Ici,
      show Set.Ici (x : ℝ) ∩ Set.Icc 0 1 = Set.Icc (x : ℝ) 1 by
        ext t
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, x.2.1.trans h.1, h.2⟩⟩,
      Real.volume_Icc]
  have hp : (ProbabilityTheory.bernoulliMeasure true false p) {true} = ENNReal.ofReal (p : ℝ) := by
    simp [unitInterval.toNNReal, ENNReal.ofReal, Real.toNNReal_of_nonneg p.2.1]; rfl
  change _ * g10 p (e42 x y) = _
  rw [e42, g10, Measure.prod_prod, Measure.prod_prod, hx, hy, hp]
  change (ENNReal.ofReal (1-(p : ℝ)*x*y))⁻¹ *
    (ENNReal.ofReal (p : ℝ) * (ENNReal.ofReal (1-(x : ℝ)) * ENNReal.ofReal (y : ℝ))) = _
  rw [← mul_assoc (ENNReal.ofReal (p : ℝ)), ← ENNReal.ofReal_mul p.2.1,
    ← ENNReal.ofReal_mul (mul_nonneg p.2.1 (sub_nonneg.mpr x.2.2)), mul_comm, ← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos h]
lemma a72 (a b : Option unitInterval) :
    MeasurableSet (e49 a b) :=
  ((measurableSet_singleton _).prod
    ((a69 a).prod (a69 b))).compl
lemma a89 {m u : ℕ} (x y : Fin m → unitInterval)
    (e : e59 m u) : MeasurableSet (e80 x y e) := by
  rcases e with ⟨i|i, j|j⟩
  · by_cases h : i = j
    · simp [e80, h]
    · simp only [e80, h, if_false]; exact a72 _ _
  · exact a72 _ _
  · exact a72 _ _
  · exact a72 _ _
noncomputable def g5 {m : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i,
    (p : ℝ) * (x i : ℝ) * (1 - (y j : ℝ)) / (1 - (p : ℝ) * (x i : ℝ) * (y j : ℝ))
noncomputable def f64 {m : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i,
    (p : ℝ) * (1 - (x j : ℝ)) * (y i : ℝ) / (1 - (p : ℝ) * (x j : ℝ) * (y i : ℝ))
lemma f69 {m u : ℕ} (p : unitInterval) (x y : Fin m → unitInterval)
    (hpos : (Measure.pi fun _ : d97 m u => g10 p)
      (Set.univ.pi (fun e => e80 x y e.val)) ≠ 0) :
    ∀ i j : Fin m, i ≠ j → 0 < 1 - (p : ℝ) * (x i : ℝ) * (y j : ℝ) := by
  have := c33
  have : IsProbabilityMeasure (g10 p) := by unfold g10; infer_instance
  intro i j hij
  by_contra hle
  push_neg at hle
  apply hpos
  rw [Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ (g11 (u := u) i j hij)) ?_
  simp only [g11, e80, hij, if_false, c78,
    e55]
  exact ENNReal.ofReal_of_nonpos hle
lemma e92 {m u : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) {v : ℝ}
    (hv : 0 < v) :
    (Measure.pi fun _ : d97 m u => g10 p)
      (Set.univ.pi (fun e => e80 x y e.val) ∩
        {off | v ≤ |f94 x y off - g5 p x y|}) ≤
      ENNReal.ofReal (2*Real.exp (-v^2/(4*(g5 p x y + v)))) *
        (Measure.pi fun _ : d97 m u => g10 p)
          (Set.univ.pi (fun e => e80 x y e.val)) := by
  classical
  have := c33
  have : IsProbabilityMeasure (g10 p) := by unfold g10; infer_instance
  by_cases hpos : (Measure.pi fun _ : d97 m u => g10 p)
      (Set.univ.pi (fun e => e80 x y e.val)) = 0
  · rw [measure_mono_null Set.inter_subset_left hpos]; exact bot_le
  have hone := f69 p x y hpos
  have hinj : Function.Injective (fun k : g7 m => (g11 (u := u) k.1.1 k.1.2 k.2)) := by
    intro k l h
    have := congrArg (fun e : d97 m u => e.val) h
    simp only [g11, Prod.mk.injEq, Sum.inl.injEq] at this
    exact Subtype.ext (Prod.ext this.1 this.2)
  have hmean : ∑ k : g7 m, (ProbabilityTheory.cond (g10 p)
      (e80 x y (g11 (u := u) k.1.1 k.1.2 k.2).val)).real
        (f43 (x k.1.1) (y k.1.2)) = g5 p x y := by
    unfold g5
    rw [← d57 (fun i j => (p : ℝ) * (x i : ℝ) * (1 - (y j : ℝ)) /
      (1 - (p : ℝ) * (x i : ℝ) * (y j : ℝ)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := k.2
    have h1 : e80 (m := m) (u := u) x y (g11 (u := u) k.1.1 k.1.2 k.2).val =
        e49 (some (x k.1.1)) (some (y k.1.2)) := by
      simp [g11, e80, hk]
    rw [h1, Measure.real, c65 p _ _ (hone _ _ hk)]
    exact ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (mul_nonneg p.2.1 (x _).2.1)
      (sub_nonneg.mpr (y _).2.2)) (hone _ _ hk).le)
  have hR (k : g7 m) : MeasurableSet (f43 (x k.1.1) (y k.1.2)) :=
    (measurableSet_singleton _).prod (measurableSet_Iio.prod measurableSet_Ici)
  have h := e41 (φ := fun k : g7 m => g11 (u := u) k.1.1 k.1.2 k.2)
    hinj (fun _ : d97 m u => g10 p)
    (fun e => e80 x y e.val) (fun e => a89 x y e.val)
    (fun k => f43 (x k.1.1) (y k.1.2)) hR hv
  simp only [hmean] at h
  exact h
lemma d53 {m u : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) {v : ℝ}
    (hv : 0 < v) :
    (Measure.pi fun _ : d97 m u => g10 p)
      (Set.univ.pi (fun e => e80 x y e.val) ∩
        {off | v ≤ |f37 x y off - f64 p x y|}) ≤
      ENNReal.ofReal (2*Real.exp (-v^2/(4*(f64 p x y + v)))) *
        (Measure.pi fun _ : d97 m u => g10 p)
          (Set.univ.pi (fun e => e80 x y e.val)) := by
  classical
  have := c33
  have : IsProbabilityMeasure (g10 p) := by unfold g10; infer_instance
  by_cases hpos : (Measure.pi fun _ : d97 m u => g10 p)
      (Set.univ.pi (fun e => e80 x y e.val)) = 0
  · rw [measure_mono_null Set.inter_subset_left hpos]; exact bot_le
  have hone := f69 p x y hpos
  have hinj : Function.Injective
      (fun k : g7 m => (g11 (u := u) k.1.2 k.1.1 k.2.symm)) := by
    intro k l h
    have := congrArg (fun e : d97 m u => e.val) h
    simp only [g11, Prod.mk.injEq, Sum.inl.injEq] at this
    exact Subtype.ext (Prod.ext this.2 this.1)
  have hmean : ∑ k : g7 m, (ProbabilityTheory.cond (g10 p)
      (e80 x y (g11 (u := u) k.1.2 k.1.1 k.2.symm).val)).real
        (e42 (x k.1.2) (y k.1.1)) = f64 p x y := by
    unfold f64
    rw [← d57 (fun i j => (p : ℝ) * (1 - (x j : ℝ)) * (y i : ℝ) /
      (1 - (p : ℝ) * (x j : ℝ) * (y i : ℝ)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := k.2
    have h1 : e80 (m := m) (u := u) x y
        (g11 (u := u) k.1.2 k.1.1 k.2.symm).val =
        e49 (some (x k.1.2)) (some (y k.1.1)) := by
      simp [g11, e80, hk.symm]
    rw [h1, Measure.real, b65 p _ _ (hone _ _ hk.symm)]
    exact ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (mul_nonneg p.2.1 (sub_nonneg.mpr (x _).2.2))
      (y _).2.1) (hone _ _ hk.symm).le)
  have hR (k : g7 m) : MeasurableSet (e42 (x k.1.2) (y k.1.1)) :=
    (measurableSet_singleton _).prod (measurableSet_Ici.prod measurableSet_Iio)
  have h := e41
    (φ := fun k : g7 m => g11 (u := u) k.1.2 k.1.1 k.2.symm)
    hinj (fun _ : d97 m u => g10 p)
    (fun e => e80 x y e.val) (fun e => a89 x y e.val)
    (fun k => e42 (x k.1.2) (y k.1.1)) hR hv
  simp only [hmean] at h
  exact h
lemma c47 {m u : ℕ} (p : unitInterval) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B)
    (D : Set (c8 m u)) (hD : MeasurableSet D) (δ : ENNReal) (hδtop : δ ≠ ⊤)
    (hδ : ∀ xy : (Fin m → ℝ) × (Fin m → ℝ), (∑ i, xy.1 i, ∑ i, xy.2 i) ∈ B →
      (Measure.pi fun _ : d97 m u => g10 p)
        ({off | (xy, ((fun _ : Fin m => true), off)) ∈ D} ∩
          Set.univ.pi (fun e => e80 (f84 ∘ xy.1) (f84 ∘ xy.2) e.val)) ≤
      δ * (Measure.pi fun _ : d97 m u => g10 p)
        (Set.univ.pi (fun e => e80 (f84 ∘ xy.1) (f84 ∘ xy.2) e.val))) :
    d34 m u p (c49 B ∩ D) ≤
      δ * d34 m u p (c49 B) := by
  classical
  have := c33
  have : IsProbabilityMeasure (g10 p) := by unfold g10; infer_instance
  let A := g12 p (ι := Fin m)
  let C := Measure.pi fun _ : d97 m u => g10 p
  let μ := Measure.pi (fun _ : Fin m => f89)
  let S := c49 (m := m) (u := u) B
  have hS : MeasurableSet S := a12 (m := m) (u := u) hB
  change ((μ.prod μ).prod (A.prod C)) (S ∩ D) ≤ δ * ((μ.prod μ).prod (A.prod C)) S
  rw [Measure.prod_apply (hS.inter hD), Measure.prod_apply hS,
    ← lintegral_const_mul' δ _ hδtop]
  apply lintegral_mono
  intro xy
  beta_reduce
  by_cases hxy : (∑ i, xy.1 i, ∑ i, xy.2 i) ∈ B
  · have e1 : Prod.mk xy ⁻¹' S =
        e26 Finset.univ ×ˢ
          Set.univ.pi (fun e => e80 (f84 ∘ xy.1) (f84 ∘ xy.2) e.val) := by
      ext z
      simp [S, c49, hxy, e26]
    have e2 : Prod.mk xy ⁻¹' (S ∩ D) =
        e26 Finset.univ ×ˢ ({off | (xy, ((fun _ : Fin m => true), off)) ∈ D} ∩
          Set.univ.pi (fun e => e80 (f84 ∘ xy.1) (f84 ∘ xy.2) e.val)) := by
      ext ⟨adm, off⟩
      simp only [Set.mem_preimage, Set.mem_inter_iff, S, c49, Set.mem_setOf_eq,
        hxy, true_and, Set.mem_prod, e26, Finset.mem_univ, forall_true_left,
        Set.mem_pi, Set.mem_univ, forall_const]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have : adm = fun _ => true := funext h1
        subst this
        exact ⟨h1, h3, h2⟩
      · rintro ⟨h1, h3, h2⟩
        have : adm = fun _ => true := funext h1
        subst this
        exact ⟨⟨h1, h2⟩, h3⟩
    rw [e1, e2, Measure.prod_prod, Measure.prod_prod]
    calc _ ≤ A (e26 Finset.univ) * (δ * C (Set.univ.pi (fun e =>
          e80 (f84 ∘ xy.1) (f84 ∘ xy.2) e.val))) :=
          mul_le_mul' le_rfl (hδ xy hxy)
      _ = _ := by ring
  · have e1 : Prod.mk xy ⁻¹' S = ∅ := by ext z; simp [S, c49, hxy]
    have e2 : Prod.mk xy ⁻¹' (S ∩ D) = ∅ := by
      rw [Set.preimage_inter, e1]; simp
    rw [e2]; simp
lemma e51 (p x y : unitInterval) :
    (p : ℝ)*x*(1-y) ≤ (p : ℝ)*x*(1-y)/(1-(p : ℝ)*x*y) ∧
     (p : ℝ)*x*(1-y)/(1-(p : ℝ)*x*y) ≤ (p : ℝ)*x := by
  have ha : 0 ≤ (p : ℝ)*x := mul_nonneg p.2.1 x.2.1
  have ha₁ : (p : ℝ)*x ≤ 1 := (mul_le_of_le_one_right p.2.1 x.2.2).trans p.2.2
  have hd : 0 ≤ 1-(p : ℝ)*x*y := by nlinarith [mul_nonneg ha y.2.1, y.2.2]
  rcases hd.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    have hy1 : (y : ℝ) = 1 := by
      by_contra hne
      have hlt : (y : ℝ) < 1 := lt_of_le_of_ne y.2.2 hne
      nlinarith [mul_le_mul_of_nonneg_right ha₁ y.2.1]
    rw [hy1]; simp only [sub_self, mul_zero]
    exact ⟨le_rfl, ha⟩
  · exact c61 p x y hpos
lemma e20 {m : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) :
    let X := ∑ i, (x i : ℝ)
    let Y := ∑ j, (y j : ℝ)
    let μ := ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
      (p : ℝ) * (x i : ℝ) * (1 - (y j : ℝ)) / (1 - (p : ℝ) * (x i : ℝ) * (y j : ℝ))
    (p : ℝ)*m*X-(p : ℝ)*X-(p : ℝ)*X*Y ≤ μ ∧ μ ≤ (p : ℝ)*m*X := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have he (i : Fin m) :
        (∑ j ∈ Finset.univ.erase i, (p : ℝ)*(x i : ℝ)*(1-(y j : ℝ))) =
          (p : ℝ)*(x i : ℝ)*((m : ℝ) - ∑ j : Fin m, (y j : ℝ)) -
            (p : ℝ)*(x i : ℝ)*(1-(y i : ℝ)) := by
      have hsum : (∑ _ : Fin m, (1 : ℝ)) = m := by simp
      rw [← hsum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ i))
    have hlow (i : Fin m) : (p : ℝ)*(x i : ℝ)*
        ((m : ℝ) - ∑ j : Fin m, (y j : ℝ) - 1) ≤
        ∑ j ∈ Finset.univ.erase i, (p : ℝ)*(x i : ℝ)*(1-(y j : ℝ)) := by
      rw [he]
      nlinarith [mul_nonneg (mul_nonneg p.2.1 (x i).2.1) (y i).2.1]
    calc
      _ = ∑ i : Fin m, (p : ℝ)*(x i : ℝ)*((m : ℝ) - ∑ j : Fin m, (y j : ℝ) - 1) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => (hlow i).trans <|
        Finset.sum_le_sum fun j hj => (e51 p (x i) (y j)).1
  · calc
      _ ≤ ∑ i : Fin m, ∑ _ ∈ Finset.univ.erase i, (p : ℝ)*(x i : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
          (e51 p (x i) (y j)).2
      _ ≤ ∑ i : Fin m, ∑ _ : Fin m, (p : ℝ)*(x i : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => mul_nonneg p.2.1 (x i).2.1)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
lemma e74 {m : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) :
    f64 p x y = g5 p y x := by
  unfold f64 g5
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show (p : ℝ) * (1 - (x j : ℝ)) * (y i : ℝ) = (p : ℝ) * (y i : ℝ) * (1 - (x j : ℝ)) by ring,
    show (p : ℝ) * (x j : ℝ) * (y i : ℝ) = (p : ℝ) * (y i : ℝ) * (x j : ℝ) by ring]
lemma e22 {m : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) :
    0 ≤ g5 p x y := by
  unfold g5
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact (mul_nonneg (mul_nonneg p.2.1 (x i).2.1) (sub_nonneg.mpr (y j).2.2)).trans
    (e51 p (x i) (y j)).1
lemma f62 {m : ℕ} (p : unitInterval) (x y : Fin m → unitInterval) :
    g5 p x y ≤ (p : ℝ) * (m : ℝ)^2 := by
  have h := (e20 p x y).2
  refine h.trans ?_
  have hX : ∑ i, (x i : ℝ) ≤ m := by
    calc ∑ i, (x i : ℝ) ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => (x i).2.2
      _ = m := by simp
  have := mul_le_mul_of_nonneg_left hX (mul_nonneg p.2.1 (Nat.cast_nonneg m))
  nlinarith
def f68 (m u : ℕ) (p : unitInterval) (v : ℝ) : Set (c8 m u) :=
  {ζ | v ≤ |f94 (f84 ∘ ζ.1.1) (f84 ∘ ζ.1.2) ζ.2.2 -
      g5 p (f84 ∘ ζ.1.1) (f84 ∘ ζ.1.2)|}
def f8 (m u : ℕ) (p : unitInterval) (v : ℝ) : Set (c8 m u) :=
  {ζ | v ≤ |f37 (f84 ∘ ζ.1.1) (f84 ∘ ζ.1.2) ζ.2.2 -
      f64 p (f84 ∘ ζ.1.1) (f84 ∘ ζ.1.2)|}
lemma d74 (m u : ℕ) (p : unitInterval) (v : ℝ) :
    MeasurableSet (f68 m u p v) ∧ MeasurableSet (f8 m u p v) := by
  classical
  have hc1 (i : Fin m) : Measurable (fun ζ : c8 m u =>
      ((f84 (ζ.1.1 i) : unitInterval) : ℝ)) :=
    c5.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
  have hc2 (i : Fin m) : Measurable (fun ζ : c8 m u =>
      ((f84 (ζ.1.2 i) : unitInterval) : ℝ)) :=
    c5.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
  have hw (e : d97 m u) : Measurable (fun ζ : c8 m u => ζ.2.2 e) :=
    (measurable_pi_apply e).comp (measurable_snd.comp measurable_snd)
  have hwm (e : d97 m u) : MeasurableSet {ζ : c8 m u |
      (ζ.2.2 e).1 = true} := (measurable_fst.comp (hw e)) (measurableSet_singleton true)
  have hwx (e : d97 m u) : Measurable (fun ζ : c8 m u =>
      (ζ.2.2 e).2.1) := measurable_fst.comp (measurable_snd.comp (hw e))
  have hwy (e : d97 m u) : Measurable (fun ζ : c8 m u =>
      (ζ.2.2 e).2.2) := measurable_snd.comp (measurable_snd.comp (hw e))
  have hcountW : Measurable (fun ζ : c8 m u =>
      f94 (f84 ∘ ζ.1.1) (f84 ∘ ζ.1.2) ζ.2.2) := by
    unfold f94
    refine Finset.measurable_sum _ fun k _ => ?_
    have : (fun ζ : c8 m u => e91
        (f43 ((f84 ∘ ζ.1.1) k.1.1) ((f84 ∘ ζ.1.2) k.1.2))
        (ζ.2.2 (g11 k.1.1 k.1.2 k.2))) = fun ζ => if ((ζ.2.2 (g11 k.1.1 k.1.2 k.2)).1 = true ∧
          (ζ.2.2 (g11 k.1.1 k.1.2 k.2)).2.1 < ((f84 (ζ.1.1 k.1.1) : unitInterval) : ℝ) ∧
          ((f84 (ζ.1.2 k.1.2) : unitInterval) : ℝ) ≤ (ζ.2.2 (g11 k.1.1 k.1.2 k.2)).2.2)
          then (1 : ℝ) else 0 := by
      ext ζ
      simp only [e91, Set.indicator_apply, f43, Set.mem_prod,
        Set.mem_singleton_iff, Set.mem_Iio, Set.mem_Ici, Function.comp_apply]
    rw [this]
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (hwm _).inter ((measurableSet_lt (hwx _) (hc1 _)).inter (measurableSet_le (hc2 _) (hwy _)))
  have hcountH : Measurable (fun ζ : c8 m u =>
      f37 (f84 ∘ ζ.1.1) (f84 ∘ ζ.1.2) ζ.2.2) := by
    unfold f37
    refine Finset.measurable_sum _ fun k _ => ?_
    have : (fun ζ : c8 m u => e91
        (e42 ((f84 ∘ ζ.1.1) k.1.2) ((f84 ∘ ζ.1.2) k.1.1))
        (ζ.2.2 (g11 k.1.2 k.1.1 k.2.symm))) = fun ζ => if ((ζ.2.2 (g11 k.1.2 k.1.1 k.2.symm)).1 = true ∧
          ((f84 (ζ.1.1 k.1.2) : unitInterval) : ℝ) ≤ (ζ.2.2 (g11 k.1.2 k.1.1 k.2.symm)).2.1 ∧
          (ζ.2.2 (g11 k.1.2 k.1.1 k.2.symm)).2.2 < ((f84 (ζ.1.2 k.1.1) : unitInterval) : ℝ))
          then (1 : ℝ) else 0 := by
      ext ζ
      simp only [e91, Set.indicator_apply, e42, Set.mem_prod,
        Set.mem_singleton_iff, Set.mem_Iio, Set.mem_Ici, Function.comp_apply]
    rw [this]
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (hwm _).inter ((measurableSet_le (hc1 _) (hwx _)).inter (measurableSet_lt (hwy _) (hc2 _)))
  have hmeanW : Measurable (fun ζ : c8 m u =>
      g5 p (f84 ∘ ζ.1.1) (f84 ∘ ζ.1.2)) := by
    unfold g5
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    exact ((measurable_const.mul (hc1 i)).mul (measurable_const.sub (hc2 j))).div
      (measurable_const.sub ((measurable_const.mul (hc1 i)).mul (hc2 j)))
  have hmeanH : Measurable (fun ζ : c8 m u =>
      f64 p (f84 ∘ ζ.1.1) (f84 ∘ ζ.1.2)) := by
    unfold f64
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    exact ((measurable_const.mul (measurable_const.sub (hc1 j))).mul (hc2 i)).div
      (measurable_const.sub ((measurable_const.mul (hc1 j)).mul (hc2 i)))
  exact ⟨measurableSet_le measurable_const (continuous_abs.measurable.comp (hcountW.sub hmeanW)),
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hcountH.sub hmeanH))⟩
lemma d55 {a b v : ℝ} (hv : 0 < v) (ha : 0 ≤ a) (hab : a ≤ b) :
    2*Real.exp (-v^2/(4*(a+v))) ≤ 2*Real.exp (-v^2/(4*(b+v))) := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg v) (by positivity) (by linarith)
lemma f41 (m u : ℕ) (p : unitInterval) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B)
    {v : ℝ} (hv : 0 < v) :
    d34 m u p (c49 B ∩ f68 m u p v) ≤
      ENNReal.ofReal (2*Real.exp (-v^2/(4*((p : ℝ)*(m : ℝ)^2+v)))) *
        d34 m u p (c49 B) := by
  refine c47 p B hB _ (d74 m u p v).1 _
    ENNReal.ofReal_ne_top fun xy _ => ?_
  rw [Set.inter_comm]
  refine (e92 p (f84 ∘ xy.1) (f84 ∘ xy.2) hv).trans ?_
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (d55 hv
    (e22 _ _ _) (f62 _ _ _))) le_rfl
lemma e23 (m u : ℕ) (p : unitInterval) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B)
    {v : ℝ} (hv : 0 < v) :
    d34 m u p (c49 B ∩ f8 m u p v) ≤
      ENNReal.ofReal (2*Real.exp (-v^2/(4*((p : ℝ)*(m : ℝ)^2+v)))) *
        d34 m u p (c49 B) := by
  refine c47 p B hB _ (d74 m u p v).2 _
    ENNReal.ofReal_ne_top fun xy _ => ?_
  rw [Set.inter_comm]
  refine (d53 p (f84 ∘ xy.1) (f84 ∘ xy.2) hv).trans ?_
  rw [e74]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (d55 hv
    (e22 _ _ _) (f62 _ _ _))) le_rfl
lemma f61 (n : ℕ) (p : unitInterval) (M : PartialMatching n) :
    ∃ f g : Fin n ≃ Fin M.pairs.card ⊕ Fin (n - M.pairs.card),
      (∀ a b, (a,b) ∈ M.pairs ↔ ∃ i, f a = .inl i ∧ g b = .inl i) ∧
      MeasurePreserving
        (fun z : (Fin n × Fin n → Bool × ℝ × ℝ) =>
          b37 (fun e => z (f.symm e.1, g.symm e.2)))
        (Measure.pi fun _ : Fin n × Fin n => g10 p)
        (d34 M.pairs.card (n - M.pairs.card) p) := by
  have := c33
  have : IsProbabilityMeasure (g10 p) := by unfold g10; infer_instance
  let m := M.pairs.card
  let u := n-m
  obtain ⟨f,g,hlabels⟩ := c88 M
  refine ⟨f, g, hlabels, ?_⟩
  let e : (Fin n × Fin n) ≃ e59 m u := f.prodCongr g
  let G (z : (Fin n × Fin n) → Bool × ℝ × ℝ) (i : e59 m u) :=
    z (f.symm i.1, g.symm i.2)
  have hG : MeasurePreserving G
      (Measure.pi fun _ : Fin n × Fin n => g10 p)
      (Measure.pi fun _ : e59 m u => g10 p) := by
    convert measurePreserving_piCongrLeft (α := fun _ : e59 m u => Bool × ℝ × ℝ)
      (fun _ => g10 p) e using 1
    funext z i
    have hh := (MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ => Bool × ℝ × ℝ) e z (e.symm i)).symm
    rw [e.apply_symm_apply] at hh
    rcases i with ⟨i,j⟩
    simpa [G, e] using hh
  exact (a29 m u p).comp hG
lemma f36 {n m u : ℕ} (M : PartialMatching n) (f g : Fin n ≃ Fin m ⊕ Fin u)
    (hlabel : ∀ a b, (a,b) ∈ M.pairs ↔ ∃ i, f a = .inl i ∧ g b = .inl i)
    (h : Fin n × Fin n → ℝ) :
    ∑ e ∈ M.pairs, h e = ∑ i : Fin m, h (f.symm (.inl i), g.symm (.inl i)) := by
  classical
  let em : Fin m ↪ Fin n × Fin n :=
    ⟨fun i => (f.symm (.inl i), g.symm (.inl i)),
      fun i j he => Sum.inl_injective (f.symm.injective (congrArg Prod.fst he))⟩
  have he : M.pairs = Finset.univ.map em := by
    ext ⟨a',b'⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro hh
      obtain ⟨i,hf,hg⟩ := (hlabel a' b').mp hh
      exact ⟨i, Prod.ext (f.symm_apply_eq.mpr hf.symm) (g.symm_apply_eq.mpr hg.symm)⟩
    · rintro ⟨i,hi⟩
      rw [← hi]
      exact (hlabel _ _).mpr ⟨i, f.apply_symm_apply _, g.apply_symm_apply _⟩
  rw [he, Finset.sum_map]
  rfl
lemma c28 {n : ℕ} (p : unitInterval) (M : PartialMatching n)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (hBreg : ∀ xy ∈ B, (p : ℝ) * xy.1 * xy.2 ≤ 2*n)
    {w : ℝ} (hw : 4*(n : ℝ) < w) :
    (Measure.pi fun _ : Fin n × Fin n => g10 p)
      (e93 M B ∩ {z | w ≤ |(totalWifeRank (c79 z).1
        (c79 z).2 M : ℝ) - (p : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.1|}) ≤
      d34 M.pairs.card (n - M.pairs.card) p
        (c49 B ∩ f68 M.pairs.card (n - M.pairs.card) p (w - 4*n)) := by
  classical
  obtain ⟨f, g, hlabels, hF⟩ := f61 n p M
  have h := (a12 (m := M.pairs.card) (u := n - M.pairs.card) hB).inter
    (d74 M.pairs.card (n - M.pairs.card) p (w - 4*n)).1
  rw [← hF.measure_preimage h.nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [c17 n p] with z hZ hz
  refine ⟨a96 M f g hlabels B z hZ.1.1 hZ.2.1 hZ.1.2 hZ.2.2 hz.1, ?_⟩
  have hM := hz.1.1
  have hWf := d76 M f g hlabels z hZ.1.1 hZ.2.1 hZ.1.2 hZ.2.2 hM
  have hXs := f36 M f g hlabels (fun e => (z e).2.1)
  have hYs := f36 M f g hlabels (fun e => (z e).2.2)
  change w - 4*n ≤ |f94 (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
        (fun e => z (f.symm e.val.1, g.symm e.val.2)) -
      g5 p (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)|
  have hbnd := e20 p (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
    (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
  have hcx : ∑ i : Fin M.pairs.card, (((f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1) i : unitInterval) : ℝ) =
      ∑ e ∈ M.pairs, (z e).2.1 := by
    rw [hXs]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact f2 (hZ.1.2 _ _)
  have hcy : ∑ i : Fin M.pairs.card, (((f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) i : unitInterval) : ℝ) =
      ∑ e ∈ M.pairs, (z e).2.2 := by
    rw [hYs]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact f2 (hZ.2.2 _ _)
  dsimp only at hbnd
  rw [hcx, hcy] at hbnd
  have hbnd' : (p : ℝ) * M.pairs.card * (∑ e ∈ M.pairs, (z e).2.1) - (p : ℝ) * (∑ e ∈ M.pairs, (z e).2.1) -
      (p : ℝ) * (∑ e ∈ M.pairs, (z e).2.1) * (∑ e ∈ M.pairs, (z e).2.2) ≤
      g5 p (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) ∧
      g5 p (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) ≤
        (p : ℝ) * M.pairs.card * (∑ e ∈ M.pairs, (z e).2.1) := hbnd
  set cnt := f94 (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
        (fun e => z (f.symm e.val.1, g.symm e.val.2)) with hcnt
  set μ := g5 p (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) with hμ
  set Xs := ∑ e ∈ M.pairs, (z e).2.1 with hXsd
  set Ys := ∑ e ∈ M.pairs, (z e).2.2 with hYsd
  have hXsm : Xs ≤ M.pairs.card := by
    rw [hXs]
    calc _ ≤ ∑ _i : Fin M.pairs.card, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hZ.1.2 _ _).2
      _ = _ := by simp
  have hXs0 : 0 ≤ Xs := by rw [hXsd]; exact Finset.sum_nonneg fun e _ => (hZ.1.2 e.1 e.2).1
  have hmn : (M.pairs.card : ℝ) ≤ n := by exact_mod_cast e5 M
  have hreg : (p : ℝ) * Xs * Ys ≤ 2*n := hBreg _ hz.1.2
  have hp0 := p.2.1
  have hp1 := p.2.2
  have hpX : (p : ℝ) * Xs ≤ n := (mul_le_of_le_one_left hXs0 hp1).trans (hXsm.trans hmn)
  have hW : w ≤ |(totalWifeRank (c79 z).1 (c79 z).2 M : ℝ) -
      (p : ℝ) * M.pairs.card * Xs| := hz.2
  rw [hWf] at hW
  by_contra hcon
  push_neg at hcon
  have ht : |(M.pairs.card : ℝ) + cnt - (p : ℝ) * M.pairs.card * Xs| < w := by
    rw [abs_lt] at hcon ⊢
    constructor <;> nlinarith [hbnd'.1, hbnd'.2, hcon.1, hcon.2, hreg, hpX, hXsm, hmn, Nat.cast_nonneg (α := ℝ) M.pairs.card]
  exact absurd hW (not_le.mpr ht)
lemma a38 {n : ℕ} (p : unitInterval) (M : PartialMatching n)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (hBreg : ∀ xy ∈ B, (p : ℝ) * xy.1 * xy.2 ≤ 2*n)
    {w : ℝ} (hw : 4*(n : ℝ) < w) :
    (Measure.pi fun _ : Fin n × Fin n => g10 p)
      (e93 M B ∩ {z | w ≤ |(totalHusbandRank (c79 z).1
        (c79 z).2 M : ℝ) - (p : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.2|}) ≤
      d34 M.pairs.card (n - M.pairs.card) p
        (c49 B ∩ f8 M.pairs.card (n - M.pairs.card) p (w - 4*n)) := by
  classical
  obtain ⟨f, g, hlabels, hF⟩ := f61 n p M
  have h := (a12 (m := M.pairs.card) (u := n - M.pairs.card) hB).inter
    (d74 M.pairs.card (n - M.pairs.card) p (w - 4*n)).2
  rw [← hF.measure_preimage h.nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [c17 n p] with z hZ hz
  refine ⟨a96 M f g hlabels B z hZ.1.1 hZ.2.1 hZ.1.2 hZ.2.2 hz.1, ?_⟩
  have hM := hz.1.1
  have hWf := c83 M f g hlabels z hZ.1.1 hZ.2.1 hZ.1.2 hZ.2.2 hM
  have hXs := f36 M f g hlabels (fun e => (z e).2.1)
  have hYs := f36 M f g hlabels (fun e => (z e).2.2)
  change w - 4*n ≤ |f37 (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
        (fun e => z (f.symm e.val.1, g.symm e.val.2)) -
      f64 p (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)|
  have hbnd := e20 p (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
    (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
  have hcx : ∑ i : Fin M.pairs.card, (((f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1) i : unitInterval) : ℝ) =
      ∑ e ∈ M.pairs, (z e).2.1 := by
    rw [hXs]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact f2 (hZ.1.2 _ _)
  have hcy : ∑ i : Fin M.pairs.card, (((f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) i : unitInterval) : ℝ) =
      ∑ e ∈ M.pairs, (z e).2.2 := by
    rw [hYs]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact f2 (hZ.2.2 _ _)
  dsimp only at hbnd
  rw [hcx, hcy] at hbnd
  have hbnd' : (p : ℝ) * M.pairs.card * (∑ e ∈ M.pairs, (z e).2.2) - (p : ℝ) * (∑ e ∈ M.pairs, (z e).2.2) -
      (p : ℝ) * (∑ e ∈ M.pairs, (z e).2.2) * (∑ e ∈ M.pairs, (z e).2.1) ≤
      f64 p (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) ∧
      f64 p (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) ≤
        (p : ℝ) * M.pairs.card * (∑ e ∈ M.pairs, (z e).2.2) := by
    rw [e74]; exact hbnd
  set cnt := f37 (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2)
        (fun e => z (f.symm e.val.1, g.symm e.val.2)) with hcnt
  set μ := f64 p (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.1)
        (f84 ∘ fun i => (z (f.symm (.inl i), g.symm (.inl i))).2.2) with hμ
  set Xs := ∑ e ∈ M.pairs, (z e).2.1 with hXsd
  set Ys := ∑ e ∈ M.pairs, (z e).2.2 with hYsd
  have hXsm : Xs ≤ M.pairs.card := by
    rw [hXs]
    calc _ ≤ ∑ _i : Fin M.pairs.card, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hZ.1.2 _ _).2
      _ = _ := by simp
  have hXs0 : 0 ≤ Xs := by rw [hXsd]; exact Finset.sum_nonneg fun e _ => (hZ.1.2 e.1 e.2).1
  have hYsm : Ys ≤ M.pairs.card := by
    rw [hYs]
    calc _ ≤ ∑ _i : Fin M.pairs.card, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hZ.2.2 _ _).2
      _ = _ := by simp
  have hYs0 : 0 ≤ Ys := by rw [hYsd]; exact Finset.sum_nonneg fun e _ => (hZ.2.2 e.2 e.1).1
  have hmn : (M.pairs.card : ℝ) ≤ n := by exact_mod_cast e5 M
  have hreg : (p : ℝ) * Xs * Ys ≤ 2*n := hBreg _ hz.1.2
  have hp0 := p.2.1
  have hp1 := p.2.2
  have hpX : (p : ℝ) * Ys ≤ n := (mul_le_of_le_one_left hYs0 hp1).trans (hYsm.trans hmn)
  have hW : w ≤ |(totalHusbandRank (c79 z).1 (c79 z).2 M : ℝ) -
      (p : ℝ) * M.pairs.card * Ys| := hz.2
  rw [hWf] at hW
  by_contra hcon
  push_neg at hcon
  have ht : |(M.pairs.card : ℝ) + cnt - (p : ℝ) * M.pairs.card * Ys| < w := by
    rw [abs_lt] at hcon ⊢
    constructor <;> nlinarith [hbnd'.1, hbnd'.2, hcon.1, hcon.2, hreg, hpX, hYsm, hmn, Nat.cast_nonneg (α := ℝ) M.pairs.card]
  exact absurd hW (not_le.mpr ht)
lemma e99 (p : unitInterval) (d u : ℕ) {B B' : Set (ℝ × ℝ)} (h : B ⊆ B') :
    d79 d u p B ≤ d79 d u p B' := by
  unfold d79
  apply lintegral_mono; intro a
  apply lintegral_mono; intro b
  apply mul_le_mul' (mul_le_mul' (mul_le_mul' _ le_rfl) le_rfl) le_rfl
  exact Set.indicator_le_indicator_of_subset h (fun _ => zero_le') _
lemma f70 (p : unitInterval) (hp : 0 < (p : ℝ)) (n d : ℕ) (hn : d+1 ≤ n)
    [Fintype (PartialMatching n)]
    [DecidablePred (fun M : PartialMatching n => M.pairs.card = d+1)]
    (E : Set ℝ) (hE : MeasurableSet E) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B)
    (hBE : B ⊆ {xy | (p : ℝ)*(xy.1+((n-(d+1) : ℕ) : ℝ))*(xy.2+((n-(d+1) : ℕ) : ℝ)) ∈ E})
    (Ev : {M : PartialMatching n // M.pairs.card = d+1} → Set (Fin n × Fin n → Bool × ℝ × ℝ))
    (δ : ENNReal)
    (hEv : ∀ M : {M : PartialMatching n // M.pairs.card = d+1},
      (Measure.pi fun _ : Fin n × Fin n => g10 p) (Ev M) ≤
        δ * d34 M.val.pairs.card (n - M.val.pairs.card) p (c49 B)) :
    (∑ M : {M : PartialMatching n // M.pairs.card = d+1},
      (Measure.pi fun _ : Fin n × Fin n => g10 p) (Ev M)) ≤
      δ * (((n.choose (n-(d+1)) : ENNReal)^2 * ((d+1 : ℕ) : ENNReal)) *
        ∫⁻ z in E ∩ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2), e89 (p := (p : ℝ)) (d+1) n z) := by
  classical
  let u := n-(d+1)
  have hu : d+1+u = n := Nat.add_sub_of_le hn
  let BE : Set (ℝ × ℝ) := {xy | (p : ℝ)*(xy.1+u)*(xy.2+u) ∈ E}
  have hfac : ((d+1).factorial : ENNReal)*ENNReal.ofReal ((d.factorial : ℝ)⁻¹) =
      ((d+1 : ℕ) : ENNReal) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have h1 := a37 p hp d u n hu E hE
  have h2 := e99 p d u hBE
  calc
    _ ≤ ∑ _M : {M : PartialMatching n // M.pairs.card = d+1},
        δ * (ENNReal.ofReal (p : ℝ)^(d+1) * d79 d u p B) := by
      apply Finset.sum_le_sum
      intro M _
      have h := hEv M
      rw [M.2] at h
      exact h.trans (mul_le_mul' le_rfl (a24 p d u B hB))
    _ = δ * (((n.choose u : ENNReal)^2 * ((d+1).factorial : ENNReal)) *
          (ENNReal.ofReal (p : ℝ)^(d+1) * d79 d u p B)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, e71,
        Nat.choose_symm hn, pow_two, Nat.cast_mul, Nat.cast_mul]
      ring
    _ ≤ δ * (((n.choose u : ENNReal)^2 * ((d+1).factorial : ENNReal)) *
          (ENNReal.ofReal ((d.factorial : ℝ)⁻¹) * e18 d u n p E)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl ((mul_le_mul' le_rfl h2).trans h1))
    _ ≤ δ * (((n.choose u : ENNReal)^2 * ((d+1).factorial : ENNReal)) *
          (ENNReal.ofReal ((d.factorial : ℝ)⁻¹) * ∫⁻ z in E ∩ Set.Ioc 0 ((p : ℝ)*(n : ℝ)^2),
            e89 (p := (p : ℝ)) (d+1) n z)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (a61 d u n p E)))
    _ = _ := by
      rw [← hfac]; ring
lemma f81 (x : ℝ) (hx : 0 ≤ x) :
    ENNReal.ofReal (2*x) + ENNReal.ofReal (2*x) = ENNReal.ofReal (2*(2*x)) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring
def f87 (p : unitInterval) (n m : ℕ) : Set (ℝ × ℝ) :=
  {xy | 0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧
    (p : ℝ)*(xy.1+((n-m : ℕ) : ℝ))*(xy.2+((n-m : ℕ) : ℝ)) ≤ (1+1/2)*(m : ℝ)}
lemma c4 (p : unitInterval) (n m : ℕ) :
    MeasurableSet (f87 p n m) := by
  have h1 : Measurable (fun xy : ℝ × ℝ => (p : ℝ)*(xy.1+((n-m : ℕ) : ℝ))*(xy.2+((n-m : ℕ) : ℝ))) := by
    fun_prop
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le h1 measurable_const))
lemma f14 (p : unitInterval) (hp : 0 < (p : ℝ)) {n d : ℕ} (hn : d+1 ≤ n)
    (hn2 : n ≤ 2*(d+1)) (hd : 3 ≤ d)
    [Fintype (PartialMatching n)]
    [DecidablePred (fun M : PartialMatching n => M.pairs.card = d+1)]
    {w : ℝ} (hw : 4*(n : ℝ) < w) :
    (∑ M : {M : PartialMatching n // M.pairs.card = d+1},
      (Measure.pi fun _ : Fin n × Fin n => g10 p)
        ((e93 M.val (f87 p n (d+1)) ∩
          {z | w ≤ |(totalWifeRank (c79 z).1 (c79 z).2 M.val : ℝ) -
            (p : ℝ) * M.val.pairs.card * ∑ e ∈ M.val.pairs, (z e).2.1|}) ∪
         (e93 M.val (f87 p n (d+1)) ∩
          {z | w ≤ |(totalHusbandRank (c79 z).1 (c79 z).2 M.val : ℝ) -
            (p : ℝ) * M.val.pairs.card * ∑ e ∈ M.val.pairs, (z e).2.2|}))) ≤
      ENNReal.ofReal (2*(2*Real.exp (-(w-4*n)^2/(4*((p : ℝ)*((d+1 : ℕ) : ℝ)^2+(w-4*n)))))) *
        (((n.choose (n-(d+1)) : ENNReal)^2 * ((d+1 : ℕ) : ENNReal)) *
          ENNReal.ofReal (c40 * Real.log (n : ℝ))) := by
  classical
  have hv : 0 < w - 4*n := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hBreg : ∀ xy ∈ f87 p n (d+1), (p : ℝ) * xy.1 * xy.2 ≤ 2*n := by
    rintro ⟨x, y⟩ ⟨hx, hy, hz⟩
    have hu : (0 : ℝ) ≤ ((n-(d+1) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmle : ((d+1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    have hp0 := hp.le
    show (p : ℝ) * x * y ≤ 2*n
    nlinarith [mul_nonneg (mul_nonneg hp0 hx) hu, mul_nonneg (mul_nonneg hp0 hu) hy,
      mul_nonneg (mul_nonneg hp0 hu) hu]
  have hmeas := c4 p n (d+1)
  refine (f70 p hp n d hn (Set.Iic ((1+1/2)*((d+1 : ℕ) : ℝ))) measurableSet_Iic
    (f87 p n (d+1)) hmeas (fun xy hxy => hxy.2.2) _
    (ENNReal.ofReal (2*(2*Real.exp (-(w-4*n)^2/(4*((p : ℝ)*((d+1 : ℕ) : ℝ)^2+(w-4*n))))))) ?_).trans ?_
  · intro M
    have h1 := c28 p M.val _ hmeas hBreg hw
    have h2 := a38 p M.val _ hmeas hBreg hw
    have hmc : M.val.pairs.card = d+1 := M.2
    refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have hW := f41 M.val.pairs.card (n - M.val.pairs.card) p (f87 p n (d+1)) hmeas hv
    have hH := e23 M.val.pairs.card (n - M.val.pairs.card) p (f87 p n (d+1)) hmeas hv
    rw [hmc] at hW hH ⊢
    refine (add_le_add hW hH).trans_eq ?_
    rw [← add_mul, f81 _ (Real.exp_nonneg _)]
  · refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ((lintegral_mono_set Set.inter_subset_right).trans ?_))
    exact c39 (m := d+1) (n := n) (by omega) (by omega) ⟨hp, p.2.2⟩
lemma e14 {n : ℕ} (hn : 0 < n) (p : unitInterval) (w : ℝ)
    (hh : ∀ M : PartialMatching n,
      ((n-M.pairs.card : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)) →
        n ≤ 2*M.pairs.card)
    (z : e21 n)
    (hZ : (∀ i j, (z (i,j)).2.1 ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ j i, (z (i,j)).2.2 ∈ Set.Icc (0 : ℝ) 1))
    (hz : ∃ M : PartialMatching n,
      IsPartialStable (c79 z).1 (c79 z).2 M ∧
      (w ≤ |(totalWifeRank (c79 z).1 (c79 z).2 M : ℝ) -
          (p : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.1| ∨
       w ≤ |(totalHusbandRank (c79 z).1 (c79 z).2 M : ℝ) -
          (p : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.2|)) :
    z ∈ (d80 n p ∪ c69 n p (1/2)) ∪
      ⋃ m ∈ f6 n p, ⋃ M : {M : PartialMatching n // M.pairs.card = m},
        ((e93 M.val (f87 p n m) ∩
          {z | w ≤ |(totalWifeRank (c79 z).1 (c79 z).2 M.val : ℝ) -
            (p : ℝ) * M.val.pairs.card * ∑ e ∈ M.val.pairs, (z e).2.1|}) ∪
         (e93 M.val (f87 p n m) ∩
          {z | w ≤ |(totalHusbandRank (c79 z).1 (c79 z).2 M.val : ℝ) -
            (p : ℝ) * M.val.pairs.card * ∑ e ∈ M.val.pairs, (z e).2.2|})) := by
  obtain ⟨M, hM, hdev⟩ := hz
  by_cases h : z ∈ d80 n p
  · exact Or.inl (Or.inl h)
  have hu : ((n-M.pairs.card : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)) := by
    by_contra! ha
    exact h ⟨M, hM, ha⟩
  have hm := hh M hu
  have hm_le := e5 M
  have hwin : M.pairs.card ∈ f6 n p := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by omega, hm, hu⟩
  by_cases hzr : (p : ℝ)*(∑ e ∈ M.pairs, (z e).2.1+(n-M.pairs.card : ℕ))*
      (∑ e ∈ M.pairs, (z e).2.2+(n-M.pairs.card : ℕ)) ≤ (1+1/2)*(M.pairs.card : ℝ)
  · have hX : 0 ≤ ∑ e ∈ M.pairs, (z e).2.1 := Finset.sum_nonneg fun e _ => (hZ.1 e.1 e.2).1
    have hY : 0 ≤ ∑ e ∈ M.pairs, (z e).2.2 := Finset.sum_nonneg fun e _ => (hZ.2 e.2 e.1).1
    refine Or.inr (Set.mem_iUnion.mpr ⟨M.pairs.card, Set.mem_iUnion.mpr ⟨hwin,
      Set.mem_iUnion.mpr ⟨⟨M, rfl⟩, ?_⟩⟩⟩)
    rcases hdev with hd | hd
    · exact Or.inl ⟨⟨hM, hX, hY, hzr⟩, hd⟩
    · exact Or.inr ⟨⟨hM, hX, hY, hzr⟩, hd⟩
  · refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨M.pairs.card, Set.mem_iUnion.mpr ⟨⟨M, rfl⟩, ?_⟩⟩))
    exact ⟨hM, Or.inl (not_le.mp hzr)⟩
lemma d66 {a n s K : ℝ} (ha : 0 < a) (hn : 0 < n) (hs : a/2 ≤ s)
    (hs2 : 4 ≤ (a/2)*s) (hK : K ≤ n*s^2) (hK0 : 0 ≤ K) :
    (a^2/32)*n ≤ (a*n*s-4*n)^2/(4*(K+(a*n*s-4*n))) := by
  set v := a*n*s-4*n with hv
  have hv0 : (a/2)*n*s ≤ v := by
    rw [hv]; nlinarith [mul_le_mul_of_nonneg_left hs2 hn.le]
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hvpos : 0 < v := lt_of_lt_of_le (by positivity) hv0
  rw [le_div_iff₀ (by positivity)]
  have h1 : 0 ≤ (v - (a/2)*n*s) * (v + (a/2)*n*s - (a^2/8)*n) := by
    apply mul_nonneg (by linarith)
    nlinarith [mul_pos ha hn, mul_le_mul_of_nonneg_left hs ha.le]
  have h2 : 0 ≤ a^2*n^2*s*(2*s-a) := by
    apply mul_nonneg (by positivity); linarith
  nlinarith [mul_le_mul_of_nonneg_left hK (show 0 ≤ (a^2/8)*n by positivity)]
lemma e31 (n : ℕ) (hn : 8 ≤ n) (p : unitInterval) (hp : 0 < (p : ℝ)) {a : ℝ}
    (ha : 0 < a) (hs : a/2 ≤ Real.sqrt ((p : ℝ)*n))
    (hs2 : 4 ≤ (a/2)*Real.sqrt ((p : ℝ)*n))
    (hhalf : ∀ M : PartialMatching n,
      ((n-M.pairs.card : ℕ) : ℝ) ≤ (n : ℝ)*((p : ℝ)*n)^(-(1/4 : ℝ)) → n ≤ 2*M.pairs.card)
    (hchoose : ∀ m ∈ f6 n p,
      ((n.choose (n-m) : ℕ) : ℝ)^2 ≤ Real.exp ((a^2/64)*n)) :
    f32 n p {z : e21 n | ∃ M : PartialMatching n,
      IsPartialStable (c79 z).1 (c79 z).2 M ∧
      (a*((n : ℝ)*Real.sqrt ((p : ℝ)*n)) ≤
          |(totalWifeRank (c79 z).1 (c79 z).2 M : ℝ) -
            (p : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.1| ∨
       a*((n : ℝ)*Real.sqrt ((p : ℝ)*n)) ≤
          |(totalHusbandRank (c79 z).1 (c79 z).2 M : ℝ) -
            (p : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.2|)} ≤
      (f32 n p (d80 n p) +
        f32 n p (c69 n p (1/2))) +
      ENNReal.ofReal (8*c40*(n : ℝ)^3*Real.exp (-(a^2/64)*n)) := by
  classical
  have : Finite (PartialMatching n) := (f48 n p 0).2.1
  letI : Fintype (PartialMatching n) := Fintype.ofFinite _
  set w := a*((n : ℝ)*Real.sqrt ((p : ℝ)*n)) with hw
  set s := Real.sqrt ((p : ℝ)*n) with hsdef
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hA : 0 ≤ c40 := by unfold c40; positivity
  have hL : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hsq : s^2 = (p : ℝ)*n := Real.sq_sqrt (by positivity)
  have hw4 : 4*(n : ℝ) < w := by
    rw [hw]; nlinarith [mul_le_mul_of_nonneg_left hs2 hnR.le]
  set S := f6 n p with hS
  have hterm (m : ℕ) (hm : m ∈ S) :
      (∑ M : {M : PartialMatching n // M.pairs.card = m},
        f32 n p ((e93 M.val (f87 p n m) ∩
          {z | w ≤ |(totalWifeRank (c79 z).1 (c79 z).2 M.val : ℝ) -
            (p : ℝ) * M.val.pairs.card * ∑ e ∈ M.val.pairs, (z e).2.1|}) ∪
         (e93 M.val (f87 p n m) ∩
          {z | w ≤ |(totalHusbandRank (c79 z).1 (c79 z).2 M.val : ℝ) -
            (p : ℝ) * M.val.pairs.card * ∑ e ∈ M.val.pairs, (z e).2.2|}))) ≤
      ENNReal.ofReal (4*(n : ℝ)*(c40*Real.log (n : ℝ))*Real.exp (-(a^2/64)*n)) := by
    obtain ⟨hmr, hm0, hmhalf, hmu⟩ := Finset.mem_filter.mp hm
    have hmn : m ≤ n := by have := Finset.mem_range.mp hmr; omega
    obtain ⟨d, rfl⟩ : ∃ d, m = d+1 := ⟨m-1, by omega⟩
    have h1 := f14 p hp (n := n) (d := d) hmn hmhalf (by omega) hw4
    refine h1.trans ?_
    set v := w - 4*(n : ℝ) with hv
    have hmR : ((d+1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hmn
    have hK : (p : ℝ)*((d+1 : ℕ) : ℝ)^2 ≤ (n : ℝ)*s^2 := by
      rw [hsq]
      have : ((d+1 : ℕ) : ℝ)^2 ≤ (n : ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hmR 2
      nlinarith [mul_le_mul_of_nonneg_left this hp.le]
    have hexp := d66 (a := a) (n := (n : ℝ)) (s := s) (K := (p : ℝ)*((d+1 : ℕ) : ℝ)^2)
      ha hnR hs hs2 hK (by positivity)
    have hvdef : a*(n : ℝ)*s - 4*n = v := by rw [hv, hw]; ring
    rw [hvdef] at hexp
    have hdelta : ENNReal.ofReal (2*(2*Real.exp (-v^2/(4*((p : ℝ)*((d+1 : ℕ) : ℝ)^2+v))))) ≤
        ENNReal.ofReal (2*(2*Real.exp (-((a^2/32)*n)))) := by
      apply ENNReal.ofReal_le_ofReal
      have : -v^2/(4*((p : ℝ)*((d+1 : ℕ) : ℝ)^2+v)) ≤ -((a^2/32)*n) := by
        rw [neg_div]; exact neg_le_neg hexp
      nlinarith [Real.exp_le_exp.mpr this]
    have hC : ((n.choose (n-(d+1)) : ℕ) : ENNReal)^2 ≤ ENNReal.ofReal (Real.exp ((a^2/64)*n)) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hchoose _ hm)
    have hmE : ((d+1 : ℕ) : ENNReal) ≤ ENNReal.ofReal (n : ℝ) := by
      rw [ENNReal.ofReal_natCast]; exact_mod_cast hmn
    calc
      _ ≤ ENNReal.ofReal (2*(2*Real.exp (-((a^2/32)*n)))) *
          ((ENNReal.ofReal (Real.exp ((a^2/64)*n)) * ENNReal.ofReal (n : ℝ)) *
            ENNReal.ofReal (c40 * Real.log (n : ℝ))) :=
        mul_le_mul' hdelta (mul_le_mul' (mul_le_mul' hC hmE) le_rfl)
      _ = ENNReal.ofReal (2*(2*Real.exp (-((a^2/32)*n))) * ((Real.exp ((a^2/64)*n) * n) *
            (c40 * Real.log (n : ℝ)))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
      _ = _ := by
        congr 1
        have : Real.exp (-((a^2/32)*n)) * Real.exp ((a^2/64)*n) = Real.exp (-(a^2/64)*n) := by
          rw [← Real.exp_add]; congr 1; ring
        calc _ = 4*(n : ℝ)*(c40*Real.log (n : ℝ)) *
              (Real.exp (-((a^2/32)*n)) * Real.exp ((a^2/64)*n)) := by ring
          _ = _ := by rw [this]
  set U : Set (e21 n) := ((d80 n p ∪ c69 n p (1/2)) ∪
      ⋃ m ∈ S, ⋃ M : {M : PartialMatching n // M.pairs.card = m},
        ((e93 M.val (f87 p n m) ∩
          {z | w ≤ |(totalWifeRank (c79 z).1 (c79 z).2 M.val : ℝ) -
            (p : ℝ) * M.val.pairs.card * ∑ e ∈ M.val.pairs, (z e).2.1|}) ∪
         (e93 M.val (f87 p n m) ∩
          {z | w ≤ |(totalHusbandRank (c79 z).1 (c79 z).2 M.val : ℝ) -
            (p : ℝ) * M.val.pairs.card * ∑ e ∈ M.val.pairs, (z e).2.2|}))) with hU
  have hsub : {z : e21 n | ∃ M : PartialMatching n,
      IsPartialStable (c79 z).1 (c79 z).2 M ∧
      (w ≤ |(totalWifeRank (c79 z).1 (c79 z).2 M : ℝ) -
            (p : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.1| ∨
       w ≤ |(totalHusbandRank (c79 z).1 (c79 z).2 M : ℝ) -
            (p : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.2|)} ≤ᵐ[f32 n p] U := by
    filter_upwards [c17 n p] with z hZ hzs
    exact e14 (by omega) p w hhalf z ⟨hZ.1.2, hZ.2.2⟩ hzs
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) ?_))
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ m ∈ S, ENNReal.ofReal (4*(n : ℝ)*(c40*Real.log (n : ℝ))*
        Real.exp (-(a^2/64)*n)) := Finset.sum_le_sum fun m hm =>
      (measure_iUnion_fintype_le _ _).trans (hterm m hm)
    _ = (S.card : ENNReal) * ENNReal.ofReal (4*(n : ℝ)*(c40*Real.log (n : ℝ))*
        Real.exp (-(a^2/64)*n)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n+1 : ℕ) : ENNReal) * ENNReal.ofReal (4*(n : ℝ)*(c40*Real.log (n : ℝ))*
        Real.exp (-(a^2/64)*n)) := by
      apply mul_le_mul' _ le_rfl
      exact_mod_cast (show S.card ≤ n+1 by
        rw [hS]; unfold f6
        exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
    _ = ENNReal.ofReal (((n : ℝ)+1) * (4*(n : ℝ)*(c40*Real.log (n : ℝ))*
        Real.exp (-(a^2/64)*n))) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), Nat.cast_add, Nat.cast_one]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hlog : Real.log (n : ℝ) ≤ n := (Real.log_le_sub_one_of_pos hnR).trans (by linarith)
      have hn1 : (n : ℝ)+1 ≤ 2*n := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        linarith
      have he := Real.exp_nonneg (-(a^2/64)*n)
      calc _ ≤ (2*(n : ℝ)) * (4*(n : ℝ)*(c40*(n : ℝ))*Real.exp (-(a^2/64)*n)) := by
            apply mul_le_mul hn1 _ (by positivity) (by positivity)
            apply mul_le_mul_of_nonneg_right _ he
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hA) (by positivity)
        _ = _ := by ring
lemma f4 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) (p : ∀ i, unitInterval)
    (hc : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop atTop) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i => f32 (ns i) (p i) {z : e21 (ns i) |
      ∃ M : PartialMatching (ns i),
        IsPartialStable (c79 z).1 (c79 z).2 M ∧
        (a*((ns i : ℝ)*Real.sqrt ((p i : ℝ)*(ns i : ℝ))) ≤
            |(totalWifeRank (c79 z).1 (c79 z).2 M : ℝ) -
              (p i : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.1| ∨
         a*((ns i : ℝ)*Real.sqrt ((p i : ℝ)*(ns i : ℝ))) ≤
            |(totalHusbandRank (c79 z).1 (c79 z).2 M : ℝ) -
              (p i : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.2|)}) atTop (𝓝 0) := by
  have h₀ := d4 hns p hc
  have h₁ := c23 hns p hc (θ := 1/2) (by norm_num) (by norm_num)
  have ha2 : 0 < a^2/64 := by positivity
  have hA : 0 ≤ c40 := by unfold c40; positivity
  have hlim := ((a52 (a^2/64) ha2 3).comp hns).const_mul
    (8*c40)
  have hG : Tendsto (fun i => ENNReal.ofReal (8*c40*(ns i : ℝ)^3*
      Real.exp (-(a^2/64)*(ns i : ℝ)))) atTop (𝓝 0) := by
    simpa [mul_assoc] using ENNReal.tendsto_ofReal hlim
  have hsum := (h₀.add h₁).add hG
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hns.eventually_ge_atTop 8,
    hc.eventually_ge_atTop ((a/2)^2 + (8/a)^2 + 1), b6 p hc,
    a19 hns p hc (a^2/64) ha2] with i hni hci hhalf hch
  have hcpos : 0 < (p i : ℝ)*(ns i : ℝ) := by
    have : (0 : ℝ) < (a/2)^2 + (8/a)^2 + 1 := by positivity
    linarith
  have hp : 0 < (p i : ℝ) := pos_of_mul_pos_left hcpos (Nat.cast_nonneg _)
  have hs : a/2 ≤ Real.sqrt ((p i : ℝ)*(ns i : ℝ)) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (8/a)])
  have hs2 : 4 ≤ (a/2)*Real.sqrt ((p i : ℝ)*(ns i : ℝ)) := by
    have h8 : 8/a ≤ Real.sqrt ((p i : ℝ)*(ns i : ℝ)) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a/2)])
    have : 8 ≤ a * Real.sqrt ((p i : ℝ)*(ns i : ℝ)) := by
      rwa [div_le_iff₀ ha, mul_comm] at h8
    linarith
  exact e31 (ns i) hni (p i) hp ha hs hs2 hhalf hch
lemma f95 (p n : ℝ) (hn : 0 ≤ n) (hp : 0 ≤ p) :
    Real.sqrt (p * n^3) = n * Real.sqrt (p * n) := by
  rw [show p * n^3 = n^2 * (p * n) by ring, Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq hn]
lemma e58 {C : ℝ} (hC : 0 < C) (hC' : C < 9/4) :
    ∃ a : ℝ, 0 < a ∧ ∀ {ns : ℕ → ℕ}, Tendsto ns atTop atTop → ∀ (p : ∀ i, unitInterval),
      Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop atTop →
      (∀ᶠ i in atTop, (p i : ℝ)*(ns i : ℝ) ≤ C*(Real.log (ns i))^2) →
      Tendsto (fun i => marketLaw (ns i) (p i)
        {ω | ∃ M : PartialMatching (ns i), IsPartialStable ω.1 ω.2 M ∧
          max |(totalWifeRank ω.1 ω.2 M : ℝ) / Real.sqrt ((p i : ℝ) * (ns i : ℝ)^3) - 3/2|
            |(totalHusbandRank ω.1 ω.2 M : ℝ) / Real.sqrt ((p i : ℝ) * (ns i : ℝ)^3) - (3/2 : ℝ)⁻¹| ≤ a})
        atTop (𝓝 0) := by
  obtain ⟨h, v, hh, hv, hh', hαβ, hαC⟩ := e33 hC hC'
  refine ⟨h/2, half_pos hh, ?_⟩
  intro ns hns p hc hcC
  have h₀ := d4 hns p hc
  have h₁ := f4 hns p hc (a := h/2) (half_pos hh)
  have h₂ := d44 hns p hc hC hcC hh hh' hv hαβ hαC
  have hsum := (h₀.add h₁).add h₂
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [hns.eventually_ge_atTop 1, hc.eventually_ge_atTop 1,
    b6 p hc] with i hni hci hhalf
  have hcpos : (0 : ℝ) < (p i : ℝ)*(ns i : ℝ) := by linarith
  have hp : 0 < (p i : ℝ) := pos_of_mul_pos_left hcpos (Nat.cast_nonneg _)
  have hnR : (0 : ℝ) < ns i := by exact_mod_cast (show 0 < ns i by omega)
  rw [← (a64 (ns i) (p i)).measure_preimage
    MeasurableSet.of_discrete.nullMeasurableSet]
  set A := d80 (ns i) (p i) with hA
  set Bk := {z : e21 (ns i) | ∃ M : PartialMatching (ns i),
      IsPartialStable (c79 z).1 (c79 z).2 M ∧
      (h/2*((ns i : ℝ)*Real.sqrt ((p i : ℝ)*(ns i : ℝ))) ≤
          |(totalWifeRank (c79 z).1 (c79 z).2 M : ℝ) -
            (p i : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.1| ∨
       h/2*((ns i : ℝ)*Real.sqrt ((p i : ℝ)*(ns i : ℝ))) ≤
          |(totalHusbandRank (c79 z).1 (c79 z).2 M : ℝ) -
            (p i : ℝ) * M.pairs.card * ∑ e ∈ M.pairs, (z e).2.2|)} with hBk
  set Cb := {z : e21 (ns i) | ∃ M : PartialMatching (ns i),
      IsPartialStable (c79 z).1 (c79 z).2 M ∧
        ns i ≤ 2*M.pairs.card ∧
        (3/2-h)*(ns i : ℝ)/Real.sqrt ((p i : ℝ)*(ns i)) ≤ ∑ e ∈ M.pairs, (z e).2.1 ∧
        ((3/2 : ℝ)⁻¹-h)*(ns i : ℝ)/Real.sqrt ((p i : ℝ)*(ns i)) ≤ ∑ e ∈ M.pairs, (z e).2.2} with hCb
  have hsub : (c79 ⁻¹' {ω : Profile (ns i) × Admissibility (ns i) |
      ∃ M : PartialMatching (ns i), IsPartialStable ω.1 ω.2 M ∧
        max |(totalWifeRank ω.1 ω.2 M : ℝ) / Real.sqrt ((p i : ℝ) * (ns i : ℝ)^3) - 3/2|
          |(totalHusbandRank ω.1 ω.2 M : ℝ) / Real.sqrt ((p i : ℝ) * (ns i : ℝ)^3) - (3/2 : ℝ)⁻¹| ≤
            h/2}) ≤ᵐ[f32 (ns i) (p i)] ((A ∪ Bk) ∪ Cb : Set _) := by
    filter_upwards [c17 (ns i) (p i)] with z hZ hzs
    obtain ⟨M, hM, hend⟩ := hzs
    by_cases hlarge : z ∈ A
    · exact Or.inl (Or.inl hlarge)
    have hu : ((ns i - M.pairs.card : ℕ) : ℝ) ≤ (ns i : ℝ)*((p i : ℝ)*(ns i))^(-(1/4 : ℝ)) := by
      by_contra! ha
      exact hlarge ⟨M, hM, ha⟩
    have hm := hhalf M hu
    by_cases hrank : z ∈ Bk
    · exact Or.inl (Or.inr hrank)
    refine Or.inr ⟨M, hM, hm, ?_⟩
    simp only [hBk, Set.mem_setOf_eq, not_exists, not_and, not_or, not_le] at hrank
    obtain ⟨hW, hH⟩ := hrank M hM
    have hX : 0 ≤ ∑ e ∈ M.pairs, (z e).2.1 := Finset.sum_nonneg fun e _ => (hZ.1.2 e.1 e.2).1
    have hY : 0 ≤ ∑ e ∈ M.pairs, (z e).2.2 := Finset.sum_nonneg fun e _ => (hZ.2.2 e.2 e.1).1
    have hsq := f95 (p i : ℝ) (ns i : ℝ) hnR.le hp.le
    rw [hsq] at hend
    exact d47 (p := (p i : ℝ)) (n := (ns i : ℝ)) (m := (M.pairs.card : ℝ))
      (X := ∑ e ∈ M.pairs, (z e).2.1) (Y := ∑ e ∈ M.pairs, (z e).2.2)
      (W := (totalWifeRank (c79 z).1 (c79 z).2 M : ℝ))
      (H := (totalHusbandRank (c79 z).1 (c79 z).2 M : ℝ))
      (h := h) hp hnR (Nat.cast_nonneg _) (by exact_mod_cast e5 M) hX hY
      hW.le hH.le hend
  exact (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
def c95 : Prop :=
  ∀ {ns : ℕ → ℕ}, Tendsto ns atTop atTop → ∀ (p : ∀ i, unitInterval) {c₀ : ℝ}, 0 < c₀ →
    Tendsto (fun i => (p i : ℝ) * (ns i : ℝ)) atTop (𝓝 c₀) →
    ∀ v > 0, Tendsto (fun i => marketLaw (ns i) (p i) {ω | v ≤ d50 (p i) ω})
      atTop (𝓝 0)
lemma e86 {ns : ℕ → ℕ} {p : ∀ i, unitInterval}
    (hc : Tendsto (fun i => (p i : ℝ) * (ns i : ℝ)) atTop (𝓝 0)) {a : ℝ} (ha : a < 3 / 2) :
    Tendsto (fun i => marketLaw (ns i) (p i) (hyperbolaEvent (ns i) (p i) a)) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hc).div_const (3 / 2 - a)
  have h' : Tendsto (fun i => ENNReal.ofReal (Real.sqrt ((p i : ℝ) * (ns i : ℝ)) / (3 / 2 - a)))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun _ => bot_le) (fun i => d62 (ns i) (p i) ha)
lemma d31 {ns : ℕ → ℕ} {p : ∀ i, unitInterval} {a : ℝ} (ha : a < 5 / 12)
    (hlim : ∀ v > 0, Tendsto (fun i => marketLaw (ns i) (p i)
      {ω | v ≤ d50 (p i) ω}) atTop (𝓝 0)) :
    Tendsto (fun i => marketLaw (ns i) (p i) (hyperbolaEvent (ns i) (p i) a)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hlim (5 / 6 - 2*a) (by linarith)) (fun _ => bot_le) fun i => measure_mono ?_
  intro ω hω
  obtain ⟨M, N, hM, hN, hx⟩ := b1 hω
  refine hx.trans ?_
  change _ ≤ (d89 ω.1 ω.2).toReal / Real.sqrt ((p i : ℝ) * ((ns i : ℕ) : ℝ)^3)
  exact div_le_div_of_nonneg_right (a16 hM hN) (Real.sqrt_nonneg _)
lemma d20 {n : ℕ} {p : unitInterval} {ε : ℝ}
    {ω : Profile n × Admissibility n} (h : ω ∈ hyperbolaEvent n p ε) :
    ∃ M : PartialMatching n, IsPartialStable ω.1 ω.2 M ∧
      max |(totalWifeRank ω.1 ω.2 M : ℝ) / Real.sqrt ((p : ℝ) * (n : ℝ)^3) - 3/2|
        |(totalHusbandRank ω.1 ω.2 M : ℝ) / Real.sqrt ((p : ℝ) * (n : ℝ)^3) - (3/2 : ℝ)⁻¹| ≤ ε := by
  obtain ⟨_, _, _, he⟩ := h
  obtain ⟨M, hM, hm⟩ := he (3 / 2) ⟨by norm_num, le_rfl⟩
  exact ⟨M, hM, hm⟩
lemma d61 (hsp : c95) {C : ℝ} (hC : 0 < C) (hC' : C < 9/4) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {ns : ℕ → ℕ}, Tendsto ns atTop atTop → ∀ (p : ∀ i, unitInterval),
      (∀ᶠ i in atTop, (p i : ℝ)*(ns i : ℝ) ≤ C*(Real.log (ns i))^2) →
      Tendsto (fun i => marketLaw (ns i) (p i) (hyperbolaEvent (ns i) (p i) ε)) atTop (𝓝 0) := by
  obtain ⟨a, ha, hend⟩ := e58 hC hC'
  refine ⟨min a (1/12), lt_min ha (by norm_num), fun {ns} hns p hcC => ?_⟩
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  set c : ℕ → ℝ := fun k => (p (φ k) : ℝ) * (ns (φ k) : ℝ) with hc
  by_cases hcinf : Tendsto c atTop atTop
  · refine ⟨id, ?_⟩
    have := hend (hns.comp hφ) (fun k => p (φ k)) hcinf (hφ.eventually hcC)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => bot_le) fun k => ?_
    apply measure_mono
    intro ω hω
    obtain ⟨M, hM, hmax⟩ := d20 hω
    exact ⟨M, hM, hmax.trans (min_le_left _ _)⟩
  ·
    have hfreq : ∃ B : ℝ, ∃ᶠ k in atTop, c k ≤ B := by
      by_contra hcon
      push_neg at hcon
      apply hcinf
      refine tendsto_atTop.mpr fun B => ?_
      filter_upwards [hcon B] with k hk
      exact hk.le
    obtain ⟨B, hB⟩ := hfreq
    obtain ⟨ψ, hψ, hψB⟩ := Filter.extraction_of_frequently_atTop hB
    refine ⟨ψ, ?_⟩
    have hε : min a (1/12) < 5/12 := (min_le_right _ _).trans_lt (by norm_num)
    have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
    refine e76 (c := fun k => c (ψ k))
      (prob := fun k => marketLaw (ns (φ (ψ k))) (p (φ (ψ k)))
        (hyperbolaEvent (ns (φ (ψ k))) (p (φ (ψ k))) (min a (1/12)))) B
      (fun k => ⟨mul_nonneg (p _).2.1 (Nat.cast_nonneg _), hψB k⟩) ?_ ?_
    · intro s hs hs0
      exact e86 (ns := fun k => ns (φ (ψ (s k)))) (p := fun k => p (φ (ψ (s k))))
        hs0 (by linarith [hε])
    · intro s hs d hd hsd
      have hns' : Tendsto (fun k => ns (φ (ψ (s k)))) atTop atTop :=
        hns.comp (hφ.comp (hψt.comp hs.tendsto_atTop))
      exact d31 (ns := fun k => ns (φ (ψ (s k)))) (p := fun k => p (φ (ψ (s k)))) hε
        (hsp hns' (fun k => p (φ (ψ (s k)))) hd hsd)
noncomputable def c97 (c : NNReal) :
    Measure (Bool × List ℕ → ℝ × ℝ × ℕ) :=
  Measure.infinitePi fun _ => e83 c
lemma b16 (c : NNReal) :
    MeasurePreserving (MeasurableEquiv.curry Bool (List ℕ) (ℝ × ℝ × ℕ))
      (c97 c) (Measure.pi fun _ : Bool => d72 c) := by
  have := c33
  have : IsProbabilityMeasure (e83 c) := by unfold e83; infer_instance
  refine ⟨(MeasurableEquiv.curry _ _ _).measurable, ?_⟩
  simpa only [c97, d72, Measure.infinitePi_eq_pi (ι := Bool)]
    using Measure.infinitePi_map_curry (fun (_ : Bool) (_ : List ℕ) => e83 c)
lemma a9 {Ω τ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (T : Finset τ) (H : τ → Set Ω) (Q : Set Ω)
    (hQ : MeasurableSet Q) (hH : ∀ j ∈ T, MeasurableSet (H j))
    (hd : (↑T : Set τ).PairwiseDisjoint H) :
    |μ.real Q - ∑ j ∈ T, μ.real (H j ∩ Q)| ≤ μ.real (⋃ j ∈ T, H j)ᶜ := by
  let U := ⋃ j ∈ T, H j
  have hdis : (↑T : Set τ).PairwiseDisjoint (fun j => H j ∩ Q) :=
    fun j hj l hl hne => (hd hj hl hne).mono Set.inter_subset_left Set.inter_subset_left
  have hs : (⋃ j ∈ T, H j ∩ Q) = U ∩ Q := by
    ext z
    simp only [U, Set.mem_inter_iff, Set.mem_iUnion]
    exact ⟨fun ⟨j,hj,hjz,hz⟩ => ⟨⟨j,hj,hjz⟩,hz⟩, fun ⟨⟨j,hj,hjz⟩,hz⟩ => ⟨j,hj,hjz,hz⟩⟩
  rw [← measureReal_biUnion_finset hdis (fun j hj => (hH j hj).inter hQ), hs,
    abs_of_nonneg (sub_nonneg.mpr (measureReal_mono Set.inter_subset_right))]
  have hsub : Q ⊆ (U ∩ Q) ∪ Uᶜ := fun z hz => by
    by_cases h : z ∈ U
    · exact Or.inl ⟨h,hz⟩
    · exact Or.inr h
  have hle := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  linarith
lemma a43 (u : ℕ → ℝ) (v : ℝ)
    (h : ∀ η > 0, ∃ u' : ℕ → ℝ, ∃ v' : ℝ, Tendsto u' atTop (𝓝 v') ∧
      (∀ᶠ i in atTop, |u i-u' i| ≤ η) ∧ |v'-v| ≤ η) :
    Tendsto u atTop (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u',v',ht,hu,hv⟩ := h (ε/4) (by positivity)
  have h₂ := (Metric.tendsto_nhds.mp ht) (ε/4) (by positivity)
  filter_upwards [hu,h₂] with i hi hi'
  rw [Real.dist_eq] at hi' ⊢
  calc
    _ ≤ |u i-u' i| + |u' i-v'| + |v'-v| := by
      calc
        _ = |(u i-u' i) + (u' i-v') + (v'-v)| := by ring_nf
        _ ≤ |(u i-u' i)+(u' i-v')| + |v'-v| := abs_add_le _ _
        _ ≤ _ := add_le_add (abs_add_le (u i-u' i) (u' i-v')) le_rfl
    _ < ε := by linarith
noncomputable def c66 {n : ℕ} (k : ℕ)
    (ω : Profile n × Admissibility n) (e : Fin n × Fin n) (b : Bool) : Bool × Bool :=
  e61 (c31 ω.1 ω.2) k
    (fun b => if b then Sum.inl e else Sum.inr e) b
noncomputable def f13 {n : ℕ} (p : unitInterval) (e : Fin n × Fin n) :
    Measure (Profile n × Admissibility n) :=
  ProbabilityTheory.cond (marketLaw n p) {ω | ω.2 e = true}
def d6 : Prop :=
  ∀ {ns : ℕ → ℕ}, Tendsto ns atTop atTop → ∀ (p : ℕ → unitInterval) (c : NNReal),
    0 < c → Tendsto (fun i => (p i : ℝ) * (ns i : ℝ)) atTop (𝓝 (c : ℝ)) →
    ∀ (e : ∀ i, Fin (ns i) × Fin (ns i)) (k : ℕ) (b : Bool) (val : Bool × Bool),
      Tendsto (fun i => f13 (p i) (e i)
        {ω | c66 k ω (e i) b = val}) atTop
        (𝓝 (d72 c {X | (d49 X k false,
          d49 X k true) = val}))
lemma b79 {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {μ : Measure Ω} {ν : Measure Z} {f : Ω → Z} (hf : MeasurePreserving f μ ν)
    {C : Set Z} (hC : MeasurableSet C) :
    MeasurePreserving f (ProbabilityTheory.cond μ (f ⁻¹' C)) (ProbabilityTheory.cond ν C) := by
  refine ⟨hf.measurable,?_⟩
  ext S hS
  rw [Measure.map_apply hf.measurable hS, ProbabilityTheory.cond_apply (hf.measurable hC),
    ProbabilityTheory.cond_apply hC, ← Set.preimage_inter,
    hf.measure_preimage hC.nullMeasurableSet, hf.measure_preimage (hC.inter hS).nullMeasurableSet]
lemma a80 {n : ℕ} (p : unitInterval) (e : Fin n × Fin n) :
    MeasurePreserving (fun z : ((Bool × (Fin n × Fin n) → ℝ) × Admissibility n) =>
        (f47 (d98 z.1), z.2))
      (ProbabilityTheory.cond
        ((Measure.infinitePi fun _ : Bool × (Fin n × Fin n) => f89).prod
          (Admissibility.law n p))
        (Set.univ ×ˢ e26 {e})) (f13 p e) := by
  have hm := c34 n p
  have hE : MeasurableSet {ω : Profile n × Admissibility n | ω.2 e = true} := MeasurableSet.of_discrete
  convert b79 hm hE using 2
  · ext z
    simp [e26]
  · rfl
lemma a4 {Ω : ℕ → Type*} {Z : Type*} {J : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Z]
    (μ : ∀ n, Measure (Ω n)) (ν : Measure Z) [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    (Q : ∀ n, Set (Ω n)) (R : Set Z)
    (hQ : ∀ n, MeasurableSet (Q n)) (hR : MeasurableSet R)
    (hpart : ∀ η > 0, ∃ T : Finset J, ∃ A : (n : ℕ) → J → Set (Ω n), ∃ B : J → Set Z,
      (∀ n j, j ∈ T → MeasurableSet (A n j)) ∧ (∀ j ∈ T, MeasurableSet (B j)) ∧
      (∀ n, (↑T : Set J).PairwiseDisjoint (A n)) ∧ (↑T : Set J).PairwiseDisjoint B ∧
      (∀ᶠ n in atTop, (μ n).real (⋃ j ∈ T, A n j)ᶜ ≤ η) ∧
      ν.real (⋃ j ∈ T, B j)ᶜ ≤ η ∧
      ∀ j ∈ T, Tendsto (fun n => (μ n).real (A n j ∩ Q n)) atTop (𝓝 (ν.real (B j ∩ R)))) :
    Tendsto (fun n => (μ n).real (Q n)) atTop (𝓝 (ν.real R)) := by
  apply a43
  intro η hη
  obtain ⟨T,A,B,hA,hB,hAd,hBd,herrA,herrB,ht⟩ := hpart η hη
  refine ⟨fun n => ∑ j ∈ T, (μ n).real (A n j ∩ Q n),
    ∑ j ∈ T, ν.real (B j ∩ R), tendsto_finsetSum _ ht, ?_, ?_⟩
  · filter_upwards [herrA] with n hn
    exact (a9 (μ n) T (A n) (Q n) (hQ n) (hA n) (hAd n)).trans hn
  · rw [abs_sub_comm]
    exact (a9 ν T B R hR hB hBd).trans herrB
def b42 {n : ℕ} (k : ℕ) (e : Fin n × Fin n) (b : Bool) :
    Set (Profile n × Admissibility n) :=
  {ω | (c66 k ω e b).1 ≠ (c66 k ω e b).2}
def b11 (k : ℕ) : Set (List ℕ → ℝ × ℝ × ℕ) :=
  {X | d49 X k false ≠ d49 X k true}
lemma a30 {n : ℕ} (k : ℕ) (ω : Profile n × Admissibility n)
    (e : Fin n × Fin n) (b : Bool) :
    ω ∈ b42 k e b ↔
      let edge := if b then Sum.inl e else Sum.inr e
      let B := f17 (c31 ω.1 ω.2) k
      ¬ (B.1 edge ↔ B.2 edge) := by
  simp only [b42, Set.mem_ofPred_eq,
    c66, e61, ne_eq, decide_eq_decide]
lemma b9 {n : ℕ} (k : ℕ) (e : Fin n × Fin n) :
    {ω : Profile n × Admissibility n | e ∈ c43 ω.1 ω.2 k} =
      {ω | ω.2 e = true} ∩ (b42 k e true ∪ b42 k e false) := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, c43,
    Finset.mem_filter, Finset.mem_univ, true_and, a30,
    if_true, Bool.false_eq_true, if_false]
lemma c32 {n : ℕ} (p : unitInterval) (k : ℕ) :
    (∫⁻ ω : Profile n × Admissibility n, ((c43 ω.1 ω.2 k).card : ENNReal)
      ∂marketLaw n p) =
      ∑ e : Fin n × Fin n, ENNReal.ofReal (p : ℝ) * f13 p e
        (b42 k e true ∪ b42 k e false) := by
  classical
  have : IsProbabilityMeasure (marketLaw n p) := by unfold marketLaw; infer_instance
  let E (e : Fin n × Fin n) := {ω : Profile n × Admissibility n | e ∈ c43 ω.1 ω.2 k}
  have heq (ω : Profile n × Admissibility n) : ((c43 ω.1 ω.2 k).card : ENNReal) =
      ∑ e : Fin n × Fin n, (E e).indicator (1 : (Profile n × Admissibility n) → ENNReal) ω := by
    simp [E, Set.indicator_apply]
  simp_rw [heq]
  rw [(d37 (marketLaw n p) Finset.univ E (fun _ _ => MeasurableSet.of_discrete)).1]
  apply Finset.sum_congr rfl
  intro e _
  dsimp only [E]
  rw [b9, ← ProbabilityTheory.cond_mul_eq_inter MeasurableSet.of_discrete
    _ (marketLaw n p), c84 n p e.1 e.2, mul_comm]
  rfl
lemma b73 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → Bool × Bool) (hf : Measurable f) :
    μ {ω | (f ω).1 ≠ (f ω).2} =
      μ {ω | f ω = (false,true)} + μ {ω | f ω = (true,false)} := by
  let A := f ⁻¹' {(false,true)}
  let B := f ⁻¹' {(true,false)}
  have hset : {ω | (f ω).1 ≠ (f ω).2} = A ∪ B := by
    ext ω
    simp only [A, B, Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff]
    generalize f ω = v
    obtain ⟨a,b⟩ := v
    cases a <;> cases b <;> decide
  have hd : Disjoint A B := (Set.disjoint_singleton.mpr
    (show (false,true) ≠ (true,false) by decide)).preimage f
  rw [hset, measure_union hd (hf (measurableSet_singleton _))]
  rfl
lemma a58 (hFD : d6)
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) (p : ℕ → unitInterval)
    (c : NNReal) (hc : 0 < c) (hp : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop (𝓝 (c : ℝ)))
    (e : ∀ i, Fin (ns i) × Fin (ns i)) (k : ℕ) (b : Bool) :
    Tendsto (fun i => f13 (p i) (e i) (b42 k (e i) b)) atTop
      (𝓝 (d72 c (b11 k))) := by
  have hA := hFD hns p c hc hp e k b (false,true)
  have hB := hFD hns p c hc hp e k b (true,false)
  have hf := (a26 k false).prodMk
    (a26 k true)
  rw [b11, b73 (d72 c)
    (fun X => (d49 X k false, d49 X k true)) hf]
  simp only [b42]
  simp_rw [b73 _ (fun ω => c66 k ω _ b) Measurable.of_discrete]
  exact hA.add hB
noncomputable def c1 {n : ℕ} (p : unitInterval) (k : ℕ) : ENNReal :=
  (∫⁻ ω : Profile n × Admissibility n, ((c43 ω.1 ω.2 k).card : ENNReal)
      ∂marketLaw n p) / n
noncomputable def b83 {n : ℕ} (p : unitInterval) (k : ℕ) (b : Bool) : ENNReal :=
  ⨆ e : Fin n × Fin n, f13 p e (b42 k e b)
lemma a70 {n : ℕ} (hn : 0 < n) (p : unitInterval) (k : ℕ) :
    c1 (n := n) p k ≤ ENNReal.ofReal ((p : ℝ)*(n : ℝ)) *
      (b83 (n := n) p k true + b83 (n := n) p k false) := by
  let U := b83 (n := n) p k true + b83 (n := n) p k false
  rw [c1, c32]
  have hb (e : Fin n × Fin n) :
      f13 p e (b42 k e true ∪ b42 k e false) ≤ U :=
    (measure_union_le _ _).trans (add_le_add (le_iSup (fun j =>
      f13 p j (b42 k j true)) e)
      (le_iSup (fun j => f13 p j (b42 k j false)) e))
  calc
    _ ≤ (∑ _e : Fin n × Fin n, ENNReal.ofReal (p : ℝ) * U) / n := by
      apply ENNReal.div_le_div_right
      exact Finset.sum_le_sum fun e _ => mul_le_mul' le_rfl (hb e)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, ENNReal.ofReal_mul p.2.1, ENNReal.ofReal_natCast]
      have hN : (n : ENNReal) ≠ 0 := by exact_mod_cast hn.ne'
      rw [show (n : ENNReal)*n*(ENNReal.ofReal (p : ℝ)*U) =
          (ENNReal.ofReal (p : ℝ)*n*U)*n by ring, ENNReal.mul_div_cancel_right hN (ENNReal.natCast_ne_top _)]
lemma a11 (hFD : d6)
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) (hns₀ : ∀ i, 0 < ns i) (p : ℕ → unitInterval)
    (c : NNReal) (hc : 0 < c) (hp : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop (𝓝 (c : ℝ)))
    (k : ℕ) (b : Bool) :
    Tendsto (fun i => b83 (n := ns i) (p i) k b) atTop
      (𝓝 (d72 c (b11 k))) := by
  classical
  let f i (e : Fin (ns i) × Fin (ns i)) := f13 (p i) e (b42 k e b)
  have h (i : ℕ) : ∃ e, ∀ j, f i j ≤ f i e := by
    obtain ⟨e,_,he⟩ := Finset.exists_max_image Finset.univ (f i)
      ⟨(⟨0,hns₀ i⟩,⟨0,hns₀ i⟩),Finset.mem_univ _⟩
    exact ⟨e, fun j => he j (Finset.mem_univ _)⟩
  choose e he using h
  refine (a58 hFD hns p c hc hp e k b).congr fun i => ?_
  exact le_antisymm (le_iSup (f i) (e i)) (iSup_le (he i))
def b4 : Prop :=
  ∀ {ns : ℕ → ℕ}, Tendsto ns atTop atTop → (∀ i, 0 < ns i) →
    ∀ (p : ℕ → unitInterval) (c : NNReal), 0 < c →
      Tendsto (fun i => (p i : ℝ) * (ns i : ℝ)) atTop (𝓝 (c : ℝ)) →
      ∀ (k : ℕ) (η : ℝ), 0 < η →
      ∀ᶠ i in atTop, c1 (n := ns i) (p i) k ≤
        ENNReal.ofReal (2 * (c : ℝ) *
          ((d19 c k true : ℝ) - (d19 c k false : ℝ)) + η)
lemma b44 (hFD : d6) :
    b4 := by
  intro ns hns hns₀ p c hc hp k η hη
  have := c33
  have : IsProbabilityMeasure (e83 c) := by unfold e83; infer_instance
  have : IsProbabilityMeasure (d72 c) := by unfold d72; infer_instance
  let D := d72 c (b11 k)
  have hD : D ≠ ⊤ := measure_ne_top _ _
  have hsum := (a11 hFD hns hns₀ p c hc hp k true).add
    (a11 hFD hns hns₀ p c hc hp k false)
  have hprod : Tendsto (fun i => ENNReal.ofReal ((p i : ℝ)*(ns i : ℝ)) *
      (b83 (n := ns i) (p i) k true +
       b83 (n := ns i) (p i) k false)) atTop
      (𝓝 (ENNReal.ofReal (c : ℝ) * (D + D))) :=
    ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal hp) (Or.inr (ENNReal.add_ne_top.mpr ⟨hD,hD⟩)) hsum
      (Or.inr ENNReal.ofReal_ne_top)
  have he : ENNReal.ofReal (c : ℝ) * (D + D) =
      ENNReal.ofReal (2 * (c : ℝ) * ((d19 c k true : ℝ) -
        (d19 c k false : ℝ))) := by
    rw [← a41]
    change _ = ENNReal.ofReal (2*(c : ℝ)*D.toReal)
    calc
      _ = ENNReal.ofReal (c : ℝ) * (ENNReal.ofReal D.toReal + ENNReal.ofReal D.toReal) := by
        rw [ENNReal.ofReal_toReal hD]
      _ = ENNReal.ofReal ((c : ℝ)*(D.toReal+D.toReal)) := by
        calc
          _ = ENNReal.ofReal (c : ℝ) * ENNReal.ofReal (D.toReal+D.toReal) :=
            congrArg _ (ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg).symm
          _ = _ := (ENNReal.ofReal_mul (p := (c : ℝ)) (by positivity)).symm
      _ = _ := by congr 1; ring
  have hlt : ENNReal.ofReal (c : ℝ) * (D + D) <
      ENNReal.ofReal (2 * (c : ℝ) * ((d19 c k true : ℝ) -
        (d19 c k false : ℝ)) + η) := by
    rw [he, ← a41]
    apply (ENNReal.ofReal_lt_ofReal_iff' ).2
    exact ⟨lt_add_of_pos_right _ hη, add_pos_of_nonneg_of_pos (by positivity) hη⟩
  filter_upwards [(tendsto_order.mp hprod).2 _ hlt] with i hi
  exact (a70 (hns₀ i) (p i) k).trans hi.le
noncomputable def c12 {n : ℕ} (p : unitInterval) : ENNReal :=
  (∫⁻ ω : Profile n × Admissibility n, d89 ω.1 ω.2 ∂marketLaw n p) / n
lemma a35 {n : ℕ} (hn : 0 < n) (p : unitInterval) (k D : ℕ)
    (hD : 0 < D) (C : ENNReal) (hC : (n : ENNReal)*ENNReal.ofReal (p : ℝ) ≤ C) :
    c12 (n := n) p ≤
      (D : ENNReal) * c1 (n := n) p k + (C+C^2)/D := by
  refine (ENNReal.div_le_div_right (a75 p k D hD C hC)
    _).trans_eq ?_
  have hN : (n : ENNReal) ≠ 0 := by exact_mod_cast hn.ne'
  rw [ENNReal.add_div, c1, div_eq_mul_inv]
  congr 1
  · rw [div_eq_mul_inv, mul_assoc]
  · have he : (n : ENNReal) * (C+C^2) / D = ((C+C^2)/D) * (n : ENNReal) := by
      simp only [div_eq_mul_inv]; ac_rfl
    rw [he, ENNReal.mul_div_cancel_right hN (ENNReal.natCast_ne_top n)]
lemma a3 {n : ℕ} (p : unitInterval) (hn : 0 < n)
    (hp : 0 < (p : ℝ)) {v : ℝ} (hv : 0 < v) :
    marketLaw n p {ω | v ≤ d50 p ω} ≤
      c12 (n := n) p / ENNReal.ofReal (v * Real.sqrt ((p : ℝ)*(n : ℝ))) := by
  refine (a50 p hn hp hv).trans_eq ?_
  have hN : (n : ENNReal) ≠ 0 := by exact_mod_cast hn.ne'
  have hscale : ENNReal.ofReal (v * Real.sqrt ((p : ℝ)*(n : ℝ)^3)) =
      (n : ENNReal) * ENNReal.ofReal (v * Real.sqrt ((p : ℝ)*(n : ℝ))) := by
    rw [c77 p, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ n)]
    congr 1
    ring
  rw [c12, hscale, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hN) (Or.inl (ENNReal.natCast_ne_top _))]
  ac_rfl
lemma b64 (hA : b4)
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) (hn : ∀ i, 0 < ns i)
    (p : ℕ → unitInterval) (c : NNReal) (hc : 0 < c)
    (h : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop (𝓝 (c : ℝ))) (u : ℝ) (hu : 0 < u) :
    ∃ k, ∀ᶠ i in atTop, c1 (n := ns i) (p i) k ≤ ENNReal.ofReal u := by
  have hzero : Tendsto (fun k => (2 * (c : ℝ)) *
      ((d19 c k true : ℝ) - (d19 c k false : ℝ)))
      atTop (𝓝 0) := by
    simpa using (a22 c (by exact_mod_cast hc)).const_mul (2*(c : ℝ))
  obtain ⟨k,hk⟩ := ((tendsto_order.mp hzero).2 (u/2) (by positivity)).exists
  refine ⟨k,?_⟩
  filter_upwards [hA hns hn p c hc h k (u/2) (by positivity)] with i hi
  exact hi.trans (ENNReal.ofReal_le_ofReal (by linarith))
lemma c58 (C : ENNReal) (hC : C ≠ ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ D : ℕ, 0 < D ∧ (C+C^2)/D ≤ ENNReal.ofReal η := by
  let A := C+C^2
  have hA : A ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hC, ENNReal.pow_ne_top hC⟩
  obtain ⟨D,hD⟩ := exists_nat_gt (A.toReal / η)
  have hD' : (0 : ℝ) < D := (div_nonneg ENNReal.toReal_nonneg hη.le).trans_lt hD
  refine ⟨D, by exact_mod_cast hD', ?_⟩
  change A / D ≤ _
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_div_of_pos hD']
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ hD').mpr
  exact (mul_comm η (D : ℝ)) ▸ ((div_lt_iff₀ hη).mp hD).le
lemma a5 (hA : b4)
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) (hn : ∀ i, 0 < ns i)
    (p : ℕ → unitInterval) (c : NNReal) (hc : 0 < c)
    (h : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop (𝓝 (c : ℝ))) :
    Tendsto (fun i => c12 (n := ns i) (p i)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  by_cases ht : ε = ⊤
  · simp [ht]
  let η := ε.toReal
  have hη : 0 < η := ENNReal.toReal_pos hε.ne' ht
  let C : ENNReal := ENNReal.ofReal ((c : ℝ) + 1)
  have hC : ∀ᶠ i in atTop, ((ns i : ℕ) : ENNReal) * ENNReal.ofReal (p i : ℝ) ≤ C := by
    filter_upwards [(tendsto_order.mp h).2 ((c : ℝ)+1) (by linarith)] with i hi
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm]
    exact ENNReal.ofReal_le_ofReal hi.le
  obtain ⟨D,hD,hDt⟩ := c58 C ENNReal.ofReal_ne_top (η := η/2) (by positivity)
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨k,hk⟩ := b64 hA hns hn p c hc h (η/(2*D)) (by positivity)
  filter_upwards [hC,hk] with i hi hki
  refine (a35 (hn i) (p i) k D hD C hi).trans ?_
  refine (add_le_add (mul_le_mul' le_rfl hki) hDt).trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have he : (D : ℝ) * (η / (2 * (D : ℝ))) + η / 2 = η := by field_simp; ring
  rw [he, ENNReal.ofReal_toReal ht]
lemma a1 {ns : ℕ → ℕ} (hn : ∀ i, 0 < ns i)
    (p : ℕ → unitInterval) {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop (𝓝 c))
    (hm : Tendsto (fun i => c12 (n := ns i) (p i)) atTop (𝓝 0))
    {v : ℝ} (hv : 0 < v) :
    Tendsto (fun i => marketLaw (ns i) (p i) {ω | v ≤ d50 (p i) ω}) atTop (𝓝 0) := by
  let scaleLo := ENNReal.ofReal (v * Real.sqrt (c/2))
  have hscaleLo : scaleLo ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hv (Real.sqrt_pos.mpr (half_pos hc)))).ne'
  have hlim : Tendsto (fun i => c12 (n := ns i) (p i) / scaleLo) atTop (𝓝 0) := by
    have hm' := ENNReal.Tendsto.mul_const (b := scaleLo⁻¹) hm (Or.inr (ENNReal.inv_ne_top.mpr hscaleLo))
    simpa only [div_eq_mul_inv, zero_mul] using hm'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [(tendsto_order.mp h).1 (c/2) (half_lt_self hc)] with i hi
  have hpi : 0 < (p i : ℝ) := (mul_pos_iff_of_pos_right (Nat.cast_pos.mpr (hn i))).mp
    ((half_pos hc).trans hi)
  refine (a3 (p i) (hn i) hpi hv).trans ?_
  apply ENNReal.div_le_div_left _ _
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hi.le) hv.le)
lemma b48 (hA : b4) : c95 := by
  intro ns hns p c₀ hc₀ hp v hv
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hns.eventually_ge_atTop 1)
  let ns' i := ns (i+N)
  let p' i := p (i+N)
  let c : NNReal := ⟨c₀,hc₀.le⟩
  have hn (i : ℕ) : 0 < ns' i := hN _ (Nat.le_add_left _ _)
  have hns' : Tendsto ns' atTop atTop := (tendsto_add_atTop_iff_nat N).mpr hns
  have hp' : Tendsto (fun i => (p' i : ℝ)*(ns' i : ℝ)) atTop (𝓝 (c : ℝ)) :=
    (tendsto_add_atTop_iff_nat N).mpr hp
  have hm := a5 hA hns' hn p' c (by exact_mod_cast hc₀) hp'
  apply (tendsto_add_atTop_iff_nat N).mp
  exact a1 hn p' hc₀ hp' hm hv
abbrev f67 := Bool × List ℕ
def e25 (v : f67) : Bool × ℕ :=
  (f74 v.1 v.2.length, v.2.length)
def e19 (v : f67) (i : ℕ) : f67 :=
  (v.1, v.2 ++ [i])
def d38 (v : f67) (j : ℕ) : List f67 :=
  (List.range j).map (e19 v)
lemma b72 (v : f67) (i : ℕ) :
    e25 (e19 v i) =
      (!(e25 v).1, (e25 v).2+1) := by
  have h := b91 (!v.1) v.2.length
  simp only [Bool.not_not] at h
  simp only [e25, e19, List.length_append, List.length_singleton]
  rw [h]
  by_cases hp : v.2.length % 2 = 0 <;> simp [f74,hp]
lemma a56 (v : f67) (j : ℕ) :
    (d38 v j).map e25 =
      List.replicate j (!(e25 v).1, (e25 v).2+1) := by
  simp only [d38, List.map_map, Function.comp_def, b72]
  simp
def d84 : List ℕ → List f67 →
    Option (List f67 × List f67)
  | [], q => some ([],q)
  | _ :: _, [] => none
  | j :: g, v :: q => (d84 g (q ++ d38 v j)).map
    (fun state => (v :: state.1, state.2))
lemma b18 {k K : ℕ} {g : List ℕ} {s t : f24}
    {q : List f67} (hq : q.map e25 = s.queue)
    (h : f88 k K g s = some t) :
    ∃ a b, d84 g q = some (a,b) ∧ b.map e25 = t.queue ∧
      a.length = g.length := by
  induction g generalizing q s with
  | nil =>
    simp only [f88] at h
    split at h
    · cases h
      exact ⟨[],q,rfl,hq,rfl⟩
    · contradiction
  | cons j g ih =>
    cases q with
    | nil => simp [f88, ← hq] at h
    | cons v q =>
      simp only [List.map_cons] at hq
      by_cases hc : s.seen true + s.seen false ≤ K
      · simp only [f88, hc, ↓reduceIte, ← hq] at h
        split at h
        · obtain ⟨a,b,hab,hb,ha⟩ := ih (q := q ++ d38 v j)
            (s := e52 s (e25 v) (q.map e25) j)
            (by simp [e52, a56]) h
          exact ⟨v::a,b, by simp [d84,hab], hb, by simp [ha]⟩
        · contradiction
      · simp [f88,hc] at h
def e98 (processed queue : List f67) : Prop :=
  (processed ++ queue).Nodup ∧
    ∀ v ∈ processed ++ queue, v.2 ≠ [] → (v.1,v.2.dropLast) ∈ processed
lemma b34 : e98 [] [(true,[]),(false,[])] := by
  simp [e98]
lemma a88 {processed queue : List f67} {v : f67}
    (h : e98 processed (v::queue)) (j : ℕ) :
    List.Disjoint (processed ++ v::queue) (d38 v j) := by
  intro w hw hchild
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hchild
  have hprev : v ∈ processed := by
    simpa [e19] using h.2 _ hw (by simp [e19])
  exact (h.1.disjoint hprev (List.mem_cons_self))
lemma b45 {processed queue : List f67} {v : f67}
    (h : e98 processed (v::queue)) (j : ℕ) :
    e98 (processed ++ [v]) (queue ++ d38 v j) := by
  have heq : (processed ++ [v]) ++ (queue ++ d38 v j) =
      (processed ++ v :: queue) ++ d38 v j := by simp [List.append_assoc]
  unfold e98
  rw [heq]
  refine ⟨h.1.append ?_ (a88 h j), ?_⟩
  · exact (List.nodup_range (n := j)).map (fun _ _ he => by
      have hh := (List.append_right_inj v.2).mp (congrArg Prod.snd he)
      simpa using hh)
  · intro u hu hne
    rcases List.mem_append.mp hu with hu | hu
    · exact List.mem_append_left _ (h.2 _ hu hne)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
      simp [e19]
lemma c51 {n : ℕ} (s : f51 n) (v : f96 n)
    (C : Finset (Fin n)) (hC : C ⊆ f31 s v) (e : Fin n × Fin n) :
    (e,true) ∈ f66 s v C ↔ ∃ j ∈ C, g6 v j = e := by
  unfold f66
  simp only [List.mem_map, Finset.mem_sort, Prod.mk.injEq, decide_eq_true_eq]
  exact ⟨fun ⟨j,_,he,hj⟩ => ⟨j,hj,he⟩, fun ⟨j,hj,he⟩ => ⟨j,hC hj,he,hj⟩⟩
lemma b55 {n k K fuel : ℕ} {r : Fin n × Fin n} {t : f51 n}
    {x : (Fin n × Fin n) → Bool} (hr : x r = true)
    (ht : f78 k K x fuel (f71 r) = some t)
    (hn : x ∉ f34 r k K fuel) {e : Fin n × Fin n}
    (h1 : e.1 ∈ t.seen true) (h2 : e.2 ∈ t.seen false) (he : x e = true) :
    (e,true) ∈ t.history := by
  classical
  have hf : e ∈ t.history.map Prod.fst := by
    by_contra hb
    exact hn ⟨hr,t,ht,e,Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1,h2⟩,hb⟩,he⟩
  obtain ⟨⟨e',a⟩,hea,hEq⟩ := List.mem_map.mp hf
  change e' = e at hEq
  subst e'
  have hvalid := b13 ht ((b5 r x).mpr hr)
  have ha : x e = a := hvalid _ hea
  simpa [← ha,he] using hea
structure f98 (n : ℕ) where
  vertex : f96 n
  children : List (Fin n)
inductive f76 {n : ℕ} (x : (Fin n × Fin n) → Bool) (k : ℕ) :
    f51 n → List (f98 n) → f51 n → Prop
  | nil (s) : f76 x k s [] s
  | step {s t v tail records}
      (hq : s.queue = v :: tail) (hv : v.depth < k)
      (hrest : f76 x k (f75 s v tail (f55 s v x)) records t) :
      f76 x k s (⟨v, (f55 s v x).sort (· ≤ ·)⟩ :: records) t
lemma d0 {n k K : ℕ} (g : List ℕ) {s t : f51 n}
    {x : (Fin n × Fin n) → Bool} (h : f78 k K x g.length s = some t)
    (hg : t.count = s.count ++ g) :
    ∃ recs : List (f98 n), f76 x k s recs t ∧
      recs.map (fun v => v.children.length) = g := by
  induction g generalizing s with
  | nil =>
    simp only [List.length_nil, f78] at h
    split at h
    · cases h
      exact ⟨[],.nil _,rfl⟩
    · contradiction
  | cons a g ih =>
    simp only [List.length_cons, f78] at h
    split at h
    · split at h
      · cases h
        have hp := congrArg List.length hg
        simp at hp
      · next v tail hq =>
        split at h
        · next hk =>
          have ht := b35 h
          change s.count ++ [(f55 s v x).card] <+: t.count at ht
          rw [hg, List.prefix_append_right_inj, List.singleton_prefix_cons_iff] at ht
          have hcount :
              t.count = (f75 s v tail (f55 s v x)).count ++ g := by
            simp [f75, hg, List.append_assoc, ht]
          obtain ⟨recs,hrecs,hmap⟩ := ih h hcount
          exact ⟨_, .step hq hk hrecs, by simp [ht,hmap]⟩
        · cases h
          have hp := congrArg List.length hg
          simp at hp
    · contradiction
lemma e8 {n k : ℕ} {x : (Fin n × Fin n) → Bool}
    {s t : f51 n} {recs : List (f98 n)}
    (h : f76 x k s recs t) (b : Bool) (i : Fin n) :
    i ∈ t.seen b ↔ i ∈ s.seen b ∨
      ∃ v ∈ recs, b = !v.vertex.side ∧ i ∈ v.children := by
  induction h with
  | nil => simp
  | @step s t v tail recs hq hv hr ih =>
    rw [ih]
    have he : i ∈ (f75 s v tail (f55 s v x)).seen b ↔
        i ∈ s.seen b ∨ b = !v.side ∧ i ∈ f55 s v x := by
      cases b <;> cases hvs : v.side <;> simp [f75,hvs]
    rw [he]
    simp [or_assoc, exists_or, or_and_right, Finset.mem_sort]
structure g1 (n : ℕ) where
  address : f67
  vertex : f96 n
  previous : f96 n
def e6 {n : ℕ} (v : g1 n) (labels : List (Fin n)) :
    List (g1 n) :=
  labels.zipIdx.map fun (i,j) =>
    ⟨e19 v.address j, ⟨!v.vertex.side, i, v.vertex.depth+1⟩, v.vertex⟩
lemma a48 {n : ℕ} (v : g1 n) (labels : List (Fin n)) :
    (e6 v labels).map g1.vertex =
      labels.map (fun i => ⟨!v.vertex.side, i, v.vertex.depth+1⟩) := by
  simp only [e6, List.map_map, Function.comp_def]
  change labels.zipIdx.map ((fun i => (⟨!v.vertex.side,i,v.vertex.depth+1⟩ : f96 n)) ∘ Prod.fst) = _
  rw [← List.map_map, List.zipIdx_map_fst]
lemma a47 {n : ℕ} (v : g1 n) (labels : List (Fin n)) :
    (e6 v labels).map g1.address =
      d38 v.address labels.length := by
  simp only [e6, d38, List.map_map, Function.comp_def]
  change labels.zipIdx.map (e19 v.address ∘ Prod.snd) = _
  rw [← List.map_map, List.zipIdx_map_snd, List.range_eq_range']
def d94 {n : ℕ} (v : g1 n) : Prop :=
  (v.vertex.side,v.vertex.depth) = e25 v.address ∧
    v.previous.side = !v.vertex.side
lemma d18 {n : ℕ} {v : g1 n} (hv : d94 v)
    {labels : List (Fin n)} {w : g1 n} (hw : w ∈ e6 v labels) :
    d94 w := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp hw
  simp [d94, b72, ← hv.1]
def e35 {n : ℕ} (r : Fin n × Fin n) : List (g1 n) :=
  [⟨(true,[]),⟨true,r.1,0⟩,⟨false,r.2,0⟩⟩,
   ⟨(false,[]),⟨false,r.2,0⟩,⟨true,r.1,0⟩⟩]
lemma a86 {n : ℕ} (r : Fin n × Fin n) :
    (e35 r).map g1.vertex = (f71 r).queue := rfl
structure e75 (n : ℕ) where
  parent : g1 n
  labels : List (Fin n)
def d16 {n : ℕ} (r : e75 n) : f98 n :=
  ⟨r.parent.vertex,r.labels⟩
def e72 {n : ℕ} : List (f98 n) → List (g1 n) →
    Option (List (e75 n) × List (g1 n))
  | [], q => some ([],q)
  | _ :: _, [] => none
  | r :: recs, v :: q => (e72 recs (q ++ e6 v r.children)).map
    (fun state => (⟨v,r.children⟩ :: state.1,state.2))
lemma b61 {n k : ℕ} {x : (Fin n × Fin n) → Bool}
    {s t : f51 n} {recs : List (f98 n)}
    (h : f76 x k s recs t) {q : List (g1 n)}
    (hq : q.map g1.vertex = s.queue) :
    ∃ a b, e72 recs q = some (a,b) ∧
      a.map d16 = recs ∧ b.map g1.vertex = t.queue := by
  induction h generalizing q with
  | nil => exact ⟨[],q,rfl,rfl,hq⟩
  | @step s t v tail recs hev hk hrest ih =>
    rw [hev] at hq
    obtain ⟨u,qs,rfl,hu,hqs⟩ := List.map_eq_cons_iff.mp hq
    have hnew : (qs ++ e6 u ((f55 s v x).sort (· ≤ ·))).map
        g1.vertex =
        (f75 s v tail (f55 s v x)).queue := by
      rw [List.map_append, a48, hqs, hu]
      rfl
    obtain ⟨a,b,hr,ha,hb⟩ := ih hnew
    exact ⟨⟨u,(f55 s v x).sort (· ≤ ·)⟩::a,b,
      by simp [e72, hr], by simp [d16,hu,ha],hb⟩
lemma a84 {n : ℕ} {recs : List (f98 n)}
    {q b : List (g1 n)} {a : List (e75 n)}
    (h : e72 recs q = some (a,b)) :
    d84 (recs.map (fun v => v.children.length)) (q.map g1.address) =
      some (a.map (fun v => v.parent.address),b.map g1.address) := by
  induction recs generalizing q a b with
  | nil =>
    simp only [e72, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    rfl
  | cons r rs ih =>
    cases q with
    | nil => simp [e72] at h
    | cons v qs =>
      cases he : e72 rs (qs ++ e6 v r.children) with
      | none => simp [e72,he] at h
      | some t =>
        rcases t with ⟨aa,bb⟩
        simp only [e72, he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        have hi := ih he
        rw [List.map_append, a47] at hi
        simp [d84,hi]
lemma a39 {n : ℕ} {recs : List (f98 n)}
    {q b : List (g1 n)} {a : List (e75 n)}
    (h : e72 recs q = some (a,b)) :
    (∀ v ∈ q, v ∈ a.map e75.parent ++ b) ∧
      ∀ r ∈ a, ∀ v ∈ e6 r.parent r.labels, v ∈ a.map e75.parent ++ b := by
  induction recs generalizing q a b with
  | nil =>
    simp only [e72, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simp
  | cons r rs ih =>
    cases q with
    | nil => simp [e72] at h
    | cons v qs =>
      cases he : e72 rs (qs ++ e6 v r.children) with
      | none => simp [e72,he] at h
      | some t =>
        rcases t with ⟨aa,bb⟩
        simp only [e72, he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        obtain ⟨hprev,hchild⟩ := ih he
        constructor
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hprev u (List.mem_append_left _ hu))
        · intro w hw u hu
          rcases List.mem_cons.mp hw with rfl | hw
          · exact List.mem_cons_of_mem _ (hprev u (List.mem_append_right _ hu))
          · exact List.mem_cons_of_mem _ (hchild w hw u hu)
lemma b70 {n : ℕ} {recs : List (f98 n)}
    {q b : List (g1 n)} {a : List (e75 n)}
    (h : e72 recs q = some (a,b)) :
    ∀ v ∈ a.map e75.parent ++ b, v ∈ q ∨
      ∃ r ∈ a, v ∈ e6 r.parent r.labels := by
  induction recs generalizing q a b with
  | nil =>
    simp only [e72, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simp
  | cons r rs ih =>
    cases q with
    | nil => simp [e72] at h
    | cons v q =>
      cases he : e72 rs (q ++ e6 v r.children) with
      | none => simp [e72,he] at h
      | some t =>
        rcases t with ⟨aa,bb⟩
        simp only [e72, he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact Or.inl List.mem_cons_self
        · rcases ih he w hw with hq | ⟨u,hu,hw⟩
          · rcases List.mem_append.mp hq with hq | hq
            · exact Or.inl (List.mem_cons_of_mem _ hq)
            · exact Or.inr ⟨_,List.mem_cons_self,hq⟩
          · exact Or.inr ⟨u,List.mem_cons_of_mem _ hu,hw⟩
lemma c0 {n : ℕ} {recs : List (f98 n)}
    {q b : List (g1 n)} {a : List (e75 n)}
    (h : e72 recs q = some (a,b))
    (hq : ∀ v ∈ q, d94 v) :
    ∀ v ∈ a.map e75.parent ++ b, d94 v := by
  induction recs generalizing q a b with
  | nil =>
    simp only [e72, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simpa using hq
  | cons r rs ih =>
    cases q with
    | nil => simp [e72] at h
    | cons v q =>
      cases he : e72 rs (q ++ e6 v r.children) with
      | none => simp [e72,he] at h
      | some t =>
        rcases t with ⟨aa,bb⟩
        simp only [e72, he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        have hv := hq v List.mem_cons_self
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hv
        · refine ih he (fun u hu => ?_) w hw
          exact (List.mem_append.mp hu).elim
            (fun hu => hq u (List.mem_cons_of_mem _ hu)) (d18 hv)
lemma a83 {n k : ℕ} {x : (Fin n × Fin n) → Bool}
    {s t : f51 n} {recs : List (f98 n)}
    (h : f76 x k s recs t) (r : f98 n) (hr : r ∈ recs)
    (j : Fin n) (hj : x (g6 r.vertex j) = true) :
    j ∈ t.seen (!r.vertex.side) := by
  induction h with
  | nil => simp at hr
  | @step s t v tail recs hq hk hrec ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · apply (e8 hrec _ _).mpr
      apply Or.inl
      by_cases hs : j ∈ s.seen (!v.side)
      · exact d99 _ _ _ _ _ hs
      · have hc : j ∈ f55 s v x := by
          simp [f55, f31, hs, hj]
        have hne : (!v.side) ≠ v.side := by cases v.side <;> decide
        simp [f75, hne, hc]
    · exact ih hr
def f52 {n : ℕ} (v : g1 n) : Bool × Fin n :=
  (v.vertex.side,v.vertex.label)
def f38 {n : ℕ} (v : g1 n) : Fin n × Fin n :=
  g6 v.vertex v.previous.label
def f22 {n : ℕ} (s : f51 n) (known : List (g1 n)) : Prop :=
  (known.map f52).Nodup ∧
  (∀ b i, i ∈ s.seen b ↔ (b,i) ∈ known.map f52) ∧
  (∀ e, (e,true) ∈ s.history ↔ e ∈ known.map f38)
lemma b54 {n : ℕ} (r : Fin n × Fin n) :
    f22 (f71 r) (e35 r) := by
  simp only [f22,f71,e35,f52,
    f38,g6,List.map_cons,List.map_nil,Bool.false_eq_true,if_false,if_true]
  refine ⟨by simp, ?_,by simp⟩
  intro b i
  cases b <;> simp [eq_comm]
lemma b51 {n : ℕ} (v : g1 n) (ls : List (Fin n)) :
    (e6 v ls).map f52 = ls.map (fun i => (!v.vertex.side,i)) := by
  change (e6 v ls).map
    ((fun u : f96 n => (u.side,u.label)) ∘ g1.vertex) = _
  rw [← List.map_map, a48, List.map_map]
  rfl
lemma b40 {n : ℕ} (v : g1 n) (ls : List (Fin n)) :
    (e6 v ls).map f38 = ls.map (g6 v.vertex) := by
  have he (i : Fin n) (j : ℕ) :
      f38 (⟨e19 v.address j,
        ⟨!v.vertex.side,i,v.vertex.depth+1⟩,v.vertex⟩ : g1 n) = g6 v.vertex i := by
    cases h : v.vertex.side <;> simp [f38,g6,h]
  simp only [e6, List.map_map, Function.comp_def]
  conv_rhs => rw [← List.zipIdx_map_fst 0 ls, List.map_map]
  apply List.map_congr_left
  rintro ⟨i,j⟩ _
  exact he i j
lemma b66 {n : ℕ} {s : f51 n}
    {known : List (g1 n)} (h : f22 s known)
    (v : g1 n) (tail : List (f96 n)) (C : Finset (Fin n))
    (hC : C ⊆ f31 s v.vertex) :
    f22 (f75 s v.vertex tail C)
      (known ++ e6 v (C.sort (· ≤ ·))) := by
  rw [f22]
  simp only [List.map_append, b51, b40]
  refine ⟨h.1.append ?_ ?_, ?_, ?_⟩
  · exact (Finset.sort_nodup _ _).map (fun _ _ he => (Prod.mk.inj he).2)
  · intro m hm hx
    obtain ⟨i,hi,hr⟩ := List.mem_map.mp hx
    have hs : (!v.vertex.side,i) ∈ known.map f52 := hr.symm ▸ hm
    have hc : i ∈ C := by simpa using hi
    exact (Finset.mem_sdiff.mp (hC hc)).2 ((h.2.1 _ _).mpr hs)
  · intro b i
    have he : (b,i) ∈ (C.sort (· ≤ ·)).map (fun j => (!v.vertex.side,j)) ↔
        b = !v.vertex.side ∧ i ∈ C := by
      simp [List.mem_map, Finset.mem_sort, eq_comm, and_comm]
    rw [List.mem_append, he, ← h.2.1]
    cases b <;> cases hv : v.vertex.side <;> simp [f75,hv]
  · intro e
    simp only [f75, List.mem_append]
    rw [h.2.2, c51 s v.vertex C hC]
    simp only [List.mem_map, Finset.mem_sort]
lemma b90 {n k : ℕ} {x : (Fin n × Fin n) → Bool}
    {s t : f51 n} {recs : List (f98 n)}
    (h : f76 x k s recs t)
    {q prior b : List (g1 n)} {a : List (e75 n)}
    (hq : q.map g1.vertex = s.queue)
    (hk : f22 s (prior ++ q))
    (ha : e72 recs q = some (a,b)) :
    f22 t (prior ++ a.map e75.parent ++ b) := by
  induction h generalizing q prior a b with
  | nil =>
    simp only [e72, Option.some.injEq, Prod.mk.injEq] at ha
    rcases ha with ⟨rfl,rfl⟩
    simpa using hk
  | @step s t v tail recs he hv hr ih =>
    cases q with
    | nil => simp [he] at hq
    | cons w q =>
      have ⟨hw,hq⟩ : w.vertex = v ∧ q.map g1.vertex = tail := by simpa [he] using hq
      subst v
      let C := f55 s w.vertex x
      let q' := q ++ e6 w (C.sort (· ≤ ·))
      have hq' : q'.map g1.vertex = (f75 s w.vertex tail C).queue := by
        rw [show q' = _ from rfl, List.map_append, a48, hq]
        rfl
      have hk' : f22 (f75 s w.vertex tail C) ((prior ++ [w]) ++ q') := by
        simpa [q',List.append_assoc] using
          b66 hk w tail C (Finset.filter_subset _ _)
      change (e72 recs q').map (fun o => (⟨w,C.sort (· ≤ ·)⟩::o.1,o.2)) =
        some (a,b) at ha
      cases hx : e72 recs q' with
      | none => simp [hx] at ha
      | some result =>
        rcases result with ⟨aa,bb⟩
        have hp : (⟨w,C.sort (· ≤ ·)⟩ :: aa,bb) = (a,b) := by
          simpa [hx] using ha
        rcases Prod.mk.inj hp with ⟨rfl,rfl⟩
        simpa [List.append_assoc] using ih hq' hk' hx
abbrev f58 (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n)
def f82 {n : ℕ} (v : f96 n) (j : Fin n) : f58 n :=
  if v.side then .inl (g6 v j) else .inr (g6 v j)
def f91 {n : ℕ} (v : f96 n) (j : Fin n) : f58 n :=
  if v.side then .inr (g6 v j) else .inl (g6 v j)
lemma a87 {n : ℕ} (x : Bool × (Fin n × Fin n) → ℝ)
    (A : Admissibility n) (v : f96 n) (p : Fin n) (e : f58 n) :
    b75 (d98 x).1 (d98 x).2 A
      (f82 v p) e ↔
      ∃ j, f91 v j = e ∧ A (g6 v j) ∧
        x (v.side, g6 v j) < x (v.side, g6 v p) := by
  rcases e with ⟨u,w⟩ | ⟨u,w⟩ <;> cases hs : v.side <;>
    simp [f82, f91, g6, hs, d98,
      b75, and_assoc]
lemma c92 {n : ℕ} (r : Fin n × Fin n) (u : g1 n)
    (hu : u ∈ e35 r) :
    ∃ v ∈ e35 r, v.vertex = u.previous ∧ v.previous = u.vertex := by
  simp only [e35, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact ⟨⟨(false,[]),⟨false,r.2,0⟩,⟨true,r.1,0⟩⟩,by simp [e35],rfl,rfl⟩
  · exact ⟨⟨(true,[]),⟨true,r.1,0⟩,⟨false,r.2,0⟩⟩,by simp [e35],rfl,rfl⟩
lemma c60 {n : ℕ} (u : g1 n) (v : f96 n) (j : Fin n)
    (hu : d94 u) (he : f38 u = g6 v j) :
    (f52 u = (v.side,v.label) ∧ u.previous.label = j) ∨
      ((u.previous.side,u.previous.label) = (v.side,v.label) ∧ u.vertex.label = j) := by
  cases h₁ : u.vertex.side <;> cases h₂ : v.side <;>
    simp [f38,f52,g6,h₁,h₂,hu.2] at he ⊢ <;>
    tauto
lemma d2 {n k K : ℕ} {root : Fin n × Fin n} {t : f51 n}
    {x : (Fin n × Fin n) → Bool} {g : List ℕ}
    (hr : x root = true) (ht : f78 k K x g.length (f71 root) = some t)
    (hclean : x ∉ f34 root k K g.length)
    {recs : List (f98 n)} {a : List (e75 n)} {b : List (g1 n)}
    (hrecords : f76 x k (f71 root) recs t)
    (hexact : a.map d16 = recs)
    (hname : e72 recs (e35 root) = some (a,b))
    (hknown : f22 t (a.map e75.parent ++ b))
    (r : e75 n) (hrec : r ∈ a) (j : Fin n) :
    x (g6 r.parent.vertex j) = true ↔ j = r.parent.previous.label ∨ j ∈ r.labels := by
  let known := a.map e75.parent ++ b
  let v := r.parent
  have hv : v ∈ known := List.mem_append_left _ (List.mem_map_of_mem hrec)
  have hk (u : g1 n) (hu : u ∈ known) :
      u.vertex.label ∈ t.seen u.vertex.side :=
    (hknown.2.1 _ _).mpr (List.mem_map_of_mem hu)
  have hinit (u : g1 n) (hu : u ∈ e35 root) : d94 u := by
    simp only [e35,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl <;> simp [d94,e25,f74]
  have hvalid := c0 hname hinit
  have hmem := a39 hname
  have hnd : (a.map (f52 ∘ e75.parent)).Nodup := by
    have h := (List.nodup_append'.mp (by simpa only [List.map_append] using hknown.1)).1
    rwa [List.map_map] at h
  constructor
  · intro h
    have hseen : j ∈ t.seen (!v.vertex.side) :=
      a83 hrecords (d16 r)
        (hexact ▸ List.mem_map_of_mem hrec) j h
    let e := g6 v.vertex j
    have hm : e.1 ∈ t.seen true ∧ e.2 ∈ t.seen false := by
      have hv' := hk v hv
      cases hside : v.vertex.side
      · exact ⟨by simpa [e,g6,hside] using hseen,by simpa [e,g6,hside] using hv'⟩
      · exact ⟨by simpa [e,g6,hside] using hv',by simpa [e,g6,hside] using hseen⟩
    have ht' := b55 hr ht hclean hm.1 hm.2 h
    obtain ⟨u,hu,he⟩ := List.mem_map.mp ((hknown.2.2 e).mp ht')
    rcases c60 u v.vertex j (hvalid u hu) he with ⟨hkey,hl⟩ | ⟨hkey,hl⟩
    · have heq : u = v := List.inj_on_of_nodup_map hknown.1 hu hv hkey
      exact Or.inl (by simpa only [heq,v] using hl.symm)
    · rcases b70 hname u hu with hi | ⟨s,hs,hchild⟩
      · obtain ⟨w,hw,hvp,huv⟩ := c92 root u hi
        have hkey' : f52 w = f52 v := by
          dsimp [f52]
          rw [hvp]
          exact hkey
        have heq : w = v := List.inj_on_of_nodup_map hknown.1 (hmem.1 w hw) hv hkey'
        apply Or.inl
        change j = v.previous.label
        rw [← heq,huv,hl]
      · obtain ⟨⟨u',i⟩,hi,rfl⟩ := List.mem_map.mp hchild
        have heq : s = r := List.inj_on_of_nodup_map hnd hs hrec hkey
        subst s
        exact Or.inr (hl ▸ List.fst_mem_of_mem_zipIdx hi)
  · intro h
    have hhistory := b13 ht ((b5 root x).mpr hr)
    apply hhistory (g6 v.vertex j,true)
    apply (hknown.2.2 _).mpr
    rcases h with rfl | hj
    · exact List.mem_map_of_mem hv
    · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hj
      let u : g1 n := ⟨e19 v.address i,
        ⟨!v.vertex.side,j,v.vertex.depth+1⟩,v.vertex⟩
      have hu : u ∈ e6 v r.labels :=
        List.mem_map.mpr ⟨(j,i),List.mk_mem_zipIdx_iff_getElem?.mpr hi,rfl⟩
      have he : f38 u = g6 v.vertex j := by
        cases hside : v.vertex.side <;> simp [u,f38,g6,hside]
      exact List.mem_map.mpr ⟨u,hmem.2 r hrec u hu,he⟩
lemma b74 {n : ℕ} {root : Fin n × Fin n} {recs : List (f98 n)}
    {a : List (e75 n)} {b : List (g1 n)}
    (h : e72 recs (e35 root) = some (a,b)) :
    ∀ u ∈ a.map e75.parent ++ b,
      ∃ v ∈ a.map e75.parent ++ b, v.vertex = u.previous ∧
        (v.vertex.depth < u.vertex.depth ∨ v.address.1 ≠ u.address.1) := by
  intro u hu
  rcases b70 h u hu with hi | ⟨r,hr,hd⟩
  · simp only [e35, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · refine ⟨⟨(false,[]),⟨false,root.2,0⟩,⟨true,root.1,0⟩⟩,?_,rfl,Or.inr (by simp)⟩
      exact (a39 h).1 _ (by simp [e35])
    · refine ⟨⟨(true,[]),⟨true,root.1,0⟩,⟨false,root.2,0⟩⟩,?_,rfl,Or.inr (by simp)⟩
      exact (a39 h).1 _ (by simp [e35])
  · obtain ⟨⟨j,i⟩,_,rfl⟩ := List.mem_map.mp hd
    exact ⟨r.parent,List.mem_append_left _ (List.mem_map_of_mem hr),rfl,Or.inl (Nat.lt_succ_self _)⟩
lemma a8 {n : ℕ} {known : List (g1 n)}
    (hnd : (known.map f52).Nodup)
    (hvalid : ∀ w ∈ known, d94 w)
    (hpar : ∀ u ∈ known, ∃ v ∈ known, v.vertex = u.previous ∧
        (v.vertex.depth < u.vertex.depth ∨ v.address.1 ≠ u.address.1))
    {u v : g1 n} (hu : u ∈ known) (hv : v ∈ known)
    (hR : u.address.1 = v.address.1) (he : f38 u = f38 v) :
    u = v := by
  rcases c60 u v.vertex v.previous.label (hvalid u hu) he with h | ⟨hp,hl⟩
  · exact List.inj_on_of_nodup_map hnd hu hv h.1
  · obtain ⟨u',hu',hup,ha⟩ := hpar u hu
    obtain ⟨v',hv',hvp,hb⟩ := hpar v hv
    have he₁ : u' = v := List.inj_on_of_nodup_map hnd hu' hv (by simpa [f52,hup] using hp)
    have he₂ : v' = u := by
      apply List.inj_on_of_nodup_map hnd hv' hu
      have hs : u.previous.side = v.vertex.side := congrArg Prod.fst hp
      have hs' : v.previous.side = u.vertex.side := by
        rw [(hvalid v hv).2, ← hs, (hvalid u hu).2, Bool.not_not]
      exact Prod.ext (by simpa [f52,hvp] using hs') (by simpa [hvp,f52] using hl.symm)
    have hlt : v.vertex.depth < u.vertex.depth := (he₁ ▸ ha).resolve_right (fun h => h hR.symm)
    have hgt : u.vertex.depth < v.vertex.depth := (he₂ ▸ hb).resolve_right (fun h => h hR)
    exact (Nat.lt_asymm hlt hgt).elim
def f46 {n : ℕ} (x : Bool × (Fin n × Fin n) → ℝ) (v : g1 n) :
    ℝ × ℝ :=
  (x (!v.vertex.side,f38 v), x (v.vertex.side,f38 v))
def d93 {n : ℕ} (v : g1 n) : f58 n :=
  f82 v.vertex v.previous.label
lemma e28 {n : ℕ} (x : Bool × (Fin n × Fin n) → ℝ)
    (v w : g1 n) (hside : w.vertex.side = !v.vertex.side)
    (hprevious : w.previous = v.vertex) :
    (f46 x w).1 = x (v.vertex.side,g6 v.vertex w.vertex.label) ∧
    d93 w = f91 v.vertex w.vertex.label := by
  cases h : v.vertex.side <;>
    simp [f46,f38,g6,d93,
      f82,f91,hprevious,hside,h]
lemma b56 {n : ℕ} (x : Bool × (Fin n × Fin n) → ℝ)
    (A : Admissibility n) (v : g1 n) (q : ℕ) (child : Fin q → g1 n)
    (hchild : ∀ i, (child i).vertex.side = !v.vertex.side ∧ (child i).previous = v.vertex)
    (hneigh : ∀ j, A (g6 v.vertex j) ↔ j = v.previous.label ∨
      ∃ i, (child i).vertex.label = j) (e : f58 n) :
    b75 (d98 x).1 (d98 x).2 A
      (d93 v) e ↔
      ∃ i, d93 (child i) = e ∧
        (f46 x (child i)).1 < (f46 x v).2 := by
  rw [d93, a87]
  constructor
  · rintro ⟨j,he,hj,hx⟩
    rcases (hneigh j).mp hj with rfl | ⟨i,rfl⟩
    · exact (lt_irrefl _ hx).elim
    · obtain ⟨hm,hd⟩ := e28 x v (child i) (hchild i).1 (hchild i).2
      exact ⟨i,hd.trans he,hm.symm ▸ hx⟩
  · rintro ⟨i,he,hx⟩
    obtain ⟨hm,hd⟩ := e28 x v (child i) (hchild i).1 (hchild i).2
    exact ⟨(child i).vertex.label, hd.symm.trans he, (hneigh _).mpr (Or.inr ⟨i,rfl⟩),hm ▸ hx⟩
lemma b97 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    {p : ℕ → unitInterval} {c : ℝ}
    (hc : Tendsto (fun i => (ns i : ℝ)*(p i : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun i => (p i : ℝ)) atTop (𝓝 0) := by
  have invlim := (tendsto_natCast_atTop_atTop.comp hns : Tendsto (fun i => (ns i : ℝ)) atTop atTop).inv_tendsto_atTop
  have h := hc.mul invlim
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [hns.eventually_ge_atTop 1] with i hi
  have hn : (ns i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  change ((ns i : ℝ)*(p i : ℝ))*(ns i : ℝ)⁻¹ = (p i : ℝ)
  field_simp
lemma a6 {p : ℕ → unitInterval} {c : ℝ} {N ns : ℕ → ℕ}
    (hns : Tendsto ns atTop atTop) (K : ℕ) (hp : Tendsto (fun n : ℕ => (ns n : ℝ) * (p n : ℝ)) atTop (𝓝 c))
    (hN : ∀ᶠ n in atTop, ns n - K ≤ N n ∧ N n ≤ ns n) :
    Tendsto (fun n => (N n : ℝ) * (p n : ℝ)) atTop (𝓝 c) := by
  have hp' := b97 hns hp
  have hgap : Tendsto (fun n : ℕ => ((ns n : ℝ) - (N n : ℝ)) * (p n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n : ℕ => (K : ℝ) * (p n : ℝ)) atTop (𝓝 0) by simpa using hp'.const_mul (K : ℝ)) ?_ ?_
    · filter_upwards [hN] with n hn
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hn.2)) (p n).2.1
    · filter_upwards [hN] with n hn
      have h : ns n ≤ N n + K := by omega
      have h' : (ns n : ℝ) ≤ (N n : ℝ) + (K : ℝ) := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_right (by linarith) (p n).2.1
  convert hp.sub hgap using 1
  · funext n
    ring
  · rw [sub_zero]
open Asymptotics in
lemma a27 {p : ℕ → unitInterval} {c : ℝ} {N ns : ℕ → ℕ}
    (hns : Tendsto ns atTop atTop) (K j : ℕ) (hp : Tendsto (fun n : ℕ => (ns n : ℝ) * (p n : ℝ)) atTop (𝓝 c))
    (hN : ∀ᶠ n in atTop, ns n - K ≤ N n ∧ N n ≤ ns n) :
    Tendsto (fun n => (N n).choose j * (p n : ℝ)^j * (1 - (p n : ℝ))^(N n - j))
      atTop (𝓝 (Real.exp (-c) * c^j / j.factorial)) := by
  have hp' := b97 hns hp
  have hNp := a6 hns K hp hN
  have hNtop : Tendsto N atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [hN, hns.eventually_ge_atTop (a + K)] with n hn ha
    omega
  have hchoose : Tendsto (fun n => (N n).choose j * (p n : ℝ)^j) atTop
      (𝓝 (c^j / j.factorial)) := by
    have he : (fun n => (N n).choose j * (p n : ℝ)^j) ~[atTop]
        (fun n => ((N n : ℝ) * (p n : ℝ))^j / j.factorial) := calc
      _ ~[atTop] (fun n => ((N n : ℝ)^j / j.factorial) * (p n : ℝ)^j) :=
        ((isEquivalent_choose j).comp_tendsto hNtop).mul IsEquivalent.refl
      _ ~[atTop] _ := EventuallyEq.isEquivalent (.of_eq (by ext n; rw [mul_pow]; ring))
    exact he.tendsto_nhds_iff.mpr ((hNp.pow j).div_const _)
  have hNj : Tendsto (fun n => ((N n - j : ℕ) : ℝ) * (p n : ℝ)) atTop (𝓝 c) :=
    a6 hns (K + j) hp (by
      filter_upwards [hN] with n hn
      omega)
  have hbase : Tendsto (fun n => 1 - (p n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp'
  have hlog : Tendsto (fun n => ((N n - j : ℕ) : ℝ) * Real.log (1 - (p n : ℝ))) atTop
      (𝓝 (-c)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [div_one, neg_div] using hNj.neg.div hbase one_ne_zero) hNj.neg ?_ ?_
    · filter_upwards [hp'.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n hn
      have ha : 0 < 1 - (p n : ℝ) := sub_pos.mpr hn
      have hl := Real.one_sub_inv_le_log_of_pos ha
      have he : 1 - (1 - (p n : ℝ))⁻¹ = -(p n : ℝ) / (1 - (p n : ℝ)) := by
        field_simp
        ring
      rw [he] at hl
      change -((N n - j : ℕ) * (p n : ℝ)) / (1 - (p n : ℝ)) ≤ _
      rw [← mul_neg, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    · filter_upwards [hp'.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n hn
      have hl := Real.log_le_sub_one_of_pos (sub_pos.mpr hn)
      change _ ≤ -((N n - j : ℕ) * (p n : ℝ))
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hpow : Tendsto (fun n => (1 - (p n : ℝ))^(N n - j)) atTop (𝓝 (Real.exp (-c))) := by
    refine (Real.continuous_exp.continuousAt.tendsto.comp hlog).congr' ?_
    filter_upwards [hp'.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n hn
    exact (Real.exp_nat_mul _ _).trans (congrArg (fun x : ℝ => x^(N n-j))
      (Real.exp_log (sub_pos.mpr hn)))
  rw [mul_div_assoc, mul_comm]
  exact hchoose.mul hpow
lemma c18 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (k K : ℕ) (g : List ℕ) {t : f24}
    (hshape : f88 k K g e46 = some t) (hK : 2 ≤ K)
    (p : ℕ → unitInterval) (r : ∀ n : ℕ, Fin (ns n) × Fin (ns n)) (c : NNReal) (hc : 0 < c)
    (hp : Tendsto (fun n : ℕ => (ns n : ℝ) * (p n : ℝ)) atTop (𝓝 (c : ℝ))) :
    Tendsto (fun n => f72 (p n) (r n)
      (f10 (r n) k K g \ f34 (r n) k K g.length)) atTop
      (𝓝 (f30 c (e40 k K g))) := by
  have hp0 := b97 hns hp
  have hppos : ∀ᶠ n in atTop, 0 < (p n : ℝ) := by
    filter_upwards [(tendsto_order.1 hp).1 0 (show (0 : ℝ) < (c : ℝ) from hc)] with n hn
    exact pos_of_mul_pos_right hn (Nat.cast_nonneg _)
  have hbin : Tendsto (fun n => ∏ i ∈ Finset.range g.length,
      ProbabilityTheory.binomial (e88 k K g i (ns n)) (p n) {g[i]?.getD 0})
      atTop (𝓝 (∏ i ∈ Finset.range g.length, ProbabilityTheory.poissonMeasure c {g[i]?.getD 0})) := by
    refine ENNReal.tendsto_finsetProd_of_ne_top _ (fun i hi => ?_) (fun _ _ => measure_ne_top _ _)
    have hlim := a27 hns K (g[i]?.getD 0) hp
      (Eventually.of_forall fun n => b53 hshape (Finset.mem_range.mp hi) (ns n))
    simpa only [Function.comp_def, ProbabilityTheory.binomial_singleton, ProbabilityTheory.poissonMeasure_singleton]
      using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  have hraw : Tendsto (fun n => f72 (p n) (r n) (f10 (r n) k K g))
      atTop (𝓝 (f30 c (e40 k K g))) := by
    rw [b88]
    refine hbin.congr' ?_
    filter_upwards [hppos] with n hn
    exact (d71 (p n) hn (r n) k K g hshape hK).symm
  have hz : Tendsto (fun n => (K : ENNReal)^2 * ENNReal.ofReal (p n : ℝ)) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hp0
    simpa [Function.comp_def] using ENNReal.Tendsto.const_mul
      (show Tendsto (fun n => ENNReal.ofReal (p n : ℝ)) atTop (𝓝 0) by simpa [Function.comp_def] using h)
      (Or.inr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top K)))
  apply c26 _ _ _ _ _ (fun _ => MeasurableSet.of_discrete) _ hz hraw
  filter_upwards [hppos] with n hn
  exact b3 (p n) hn (r n) k K g.length
lemma a23 {E : Type*} (R : E → E → Prop)
    (F : List ℕ → E) (X : List ℕ → ℝ × ℝ × ℕ)
    (Q : List ℕ → Prop)
    (hchildren : ∀ a i, Q a → i < (X a).2.2 → Q (a ++ [i]))
    (k : ℕ) (a : List ℕ) (ha : Q a)
    (hlocal : ∀ s, Q s → s.length < a.length+k → ∀ e, R (F s) e ↔
      ∃ i, i < (X s).2.2 ∧ F (s ++ [i]) = e ∧ (X (s ++ [i])).1 < (X s).2.1) :
    ((f17 R k).1 (F a) ↔
      d49 (fun s => X (a++s)) k false = true) ∧
    ((f17 R k).2 (F a) ↔
      d49 (fun s => X (a++s)) k true = true) := by
  classical
  induction k generalizing a with
  | zero => simp [f17,d49]
  | succ k ih =>
    have hc (i : ℕ) (hi : i < (X a).2.2) := ih (a ++ [i]) (hchildren a i ha hi)
      (fun s hs hl => hlocal s hs (by simpa [List.length_append, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hl))
    have hr := hlocal a ha (by omega)
    simp only [f17, f29, d49,
      Bool.not_false, Bool.not_true]
    have he (i : ℕ) : (fun s : List ℕ => X (a ++ i :: s)) =
        fun s => X ((a ++ [i]) ++ s) := by
      funext s
      simp [List.append_assoc]
    simp only [List.append_nil, decide_eq_true_eq]
    simp_rw [he]
    constructor
    · constructor
      · intro h i hi ⟨hs,hx⟩
        exact h (F (a++[i])) ((hr _).mpr ⟨i,hi,rfl,hs⟩) ((hc i hi).2.mpr hx)
      · intro h e he' hx
        obtain ⟨i,hi,rfl,hs⟩ := (hr _).mp he'
        exact h i hi ⟨hs,(hc i hi).2.mp hx⟩
    · constructor
      · intro h i hi ⟨hs,hx⟩
        exact h (F (a++[i])) ((hr _).mpr ⟨i,hi,rfl,hs⟩) ((hc i hi).1.mpr hx)
      · intro h e he' hx
        obtain ⟨i,hi,rfl,hs⟩ := (hr _).mp he'
        exact h i hi ⟨hs,(hc i hi).1.mp hx⟩
def e15 (q : List ℕ) : Prop :=
  q.Pairwise (fun a b => a ≤ b ∧ b ≤ a+1)
lemma a93 {d : ℕ} {q : List ℕ} (h : e15 (d::q))
    (j : ℕ) : e15 (q ++ List.replicate j (d+1)) := by
  unfold e15 at h ⊢
  obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp h
  refine List.pairwise_append.mpr ⟨h₂, ?_, ?_⟩
  · induction j with
    | zero => simp
    | succ j ih => simp [List.replicate_succ, ih]
  · intro a ha b hb
    have he : b = d+1 := List.eq_of_mem_replicate hb
    subst b
    exact ⟨(h₁ a ha).2, Nat.add_le_add_right (h₁ a ha).1 1⟩
lemma b86 {d k : ℕ} {q : List ℕ} (h : e15 (d::q))
    (hd : k ≤ d) :
    ∀ j ∈ d::q, k ≤ j := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hj
  · exact hd
  · exact hd.trans ((List.pairwise_cons.mp h).1 j hj).1
lemma a21 {N : List ℕ → ℕ} {a : List ℕ} {i : ℕ} :
    a ++ [i] ∈ d58 N (a.length+1) ↔
      a ∈ d58 N a.length ∧ i < N a := by
  induction a generalizing N with
  | nil => simp [d58]; exact ⟨fun ⟨a, ha, h⟩ => by cases h; exact ha, fun hi => ⟨i, hi, rfl⟩⟩
  | cons j a ih =>
    simp only [List.cons_append, List.length_cons, b99, ih]
    tauto
lemma a82 {X Y : List ℕ → ℝ × ℝ × ℕ} {k : ℕ}
    (h : ∀ a ∈ f60 (fun a => (X a).2.2) k,
      (X a).1 = (Y a).1 ∧ (X a).2.1 = (Y a).2.1 ∧
        (a.length < k → (X a).2.2 = (Y a).2.2)) (b : Bool) :
    d49 X k b = d49 Y k b := by
  classical
  induction k generalizing X Y b with
  | zero => rfl
  | succ k ih =>
    have hr : [] ∈ f60 (fun a => (X a).2.2) (k+1) :=
      d96.mpr ⟨by simp, by simp [d58]⟩
    have hN := (h [] hr).2.2 (by simp)
    have hs (i : ℕ) (hi : i < (X []).2.2) (s : List ℕ)
        (hm : s ∈ f60 (fun a => (X (i::a)).2.2) k) :
        i::s ∈ f60 (fun a => (X a).2.2) (k+1) := by
      obtain ⟨hd,hg⟩ := d96.mp hm
      exact d96.mpr ⟨Nat.succ_le_succ hd,b99.mpr ⟨hi,hg⟩⟩
    simp only [d49]
    apply decide_eq_decide.mpr
    rw [← hN, (h [] hr).2.1]
    refine forall_congr' fun i => imp_congr_right fun hi => ?_
    have he := ih (X := fun s => X (i::s)) (Y := fun s => Y (i::s))
      (fun s hm => ⟨(h (i::s) (hs i hi s hm)).1, (h (i::s) (hs i hi s hm)).2.1,
        fun hs' => (h (i::s) (hs i hi s hm)).2.2 (by simpa using Nat.succ_lt_succ hs')⟩) (!b)
    rw [he, (h [i] (hs i hi [] (d96.mpr ⟨by simp,by simp [d58]⟩))).1]
lemma c19 {g : List ℕ} {done q a b : List f67}
    (hq : e98 done q) (h : d84 g q = some (a,b)) :
    e98 (done ++ a) b := by
  induction g generalizing done q a b with
  | nil =>
    simp only [d84, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simpa using hq
  | cons j g ih =>
    cases q with
    | nil => simp [d84] at h
    | cons v q =>
      cases he : d84 g (q ++ d38 v j) with
      | none => simp [d84,he] at h
      | some out =>
        rcases out with ⟨a',b'⟩
        simp only [d84, he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        simpa [List.append_assoc] using ih (b45 hq j) he
lemma a25 {N : f67 → ℕ}
    {g : List ℕ} {q a b : List f67}
    (h : d84 g q = some (a,b)) (hN : a.map N = g) :
    (∀ v ∈ q, v ∈ a ++ b) ∧
      ∀ v ∈ a, ∀ w ∈ d38 v (N v), w ∈ a ++ b := by
  induction g generalizing q a b with
  | nil =>
    simp only [d84, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simp
  | cons j g ih =>
    cases q with
    | nil => simp [d84] at h
    | cons v q =>
      cases he : d84 g (q ++ d38 v j) with
      | none => simp [d84,he] at h
      | some out =>
        rcases out with ⟨a',b'⟩
        simp only [d84, he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        simp only [List.map_cons,List.cons.injEq] at hN
        obtain ⟨hj,hNtail⟩ := hN
        subst j
        obtain ⟨hold,hnew⟩ := ih he hNtail
        constructor
        · intro v' hv'
          rcases List.mem_cons.mp hv' with rfl | hv'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hold v' (List.mem_append_left _ hv'))
        · intro v' hv' w hw
          rcases List.mem_cons.mp hv' with rfl | hv'
          · exact List.mem_cons_of_mem _ (hold w (List.mem_append_right _ hw))
          · exact List.mem_cons_of_mem _ (hnew v' hv' w hw)
lemma a15 {N : f67 → ℕ} {k : ℕ}
    {g₁ g₂ : List ℕ} {q a₁ a₂ b₁ b₂ : List f67}
    (h₁ : d84 g₁ q = some (a₁,b₁)) (h₂ : d84 g₂ q = some (a₂,b₂))
    (hN₁ : a₁.map N = g₁) (hN₂ : a₂.map N = g₂)
    (ha₁ : ∀ v ∈ a₁, v.2.length < k) (ha₂ : ∀ v ∈ a₂, v.2.length < k)
    (hb₁ : ∀ v ∈ b₁, k ≤ v.2.length) (hb₂ : ∀ v ∈ b₂, k ≤ v.2.length) :
    g₁ = g₂ := by
  induction g₁ generalizing g₂ q a₁ a₂ b₁ b₂ with
  | nil =>
    simp only [d84,Option.some.injEq,Prod.mk.injEq] at h₁
    rcases h₁ with ⟨rfl,rfl⟩
    cases g₂ with
    | nil => rfl
    | cons j g =>
      cases q with
      | nil => simp [d84] at h₂
      | cons v qs =>
        cases he : d84 g (qs ++ d38 v j) with
        | none => simp [d84,he] at h₂
        | some out =>
          rcases out with ⟨a,b⟩
          simp only [d84, he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h₂
          rcases h₂ with ⟨rfl,rfl⟩
          exact ((not_lt_of_ge (hb₁ v List.mem_cons_self)) (ha₂ v List.mem_cons_self)).elim
  | cons j₁ g₁ ih =>
    cases q with
    | nil => simp [d84] at h₁
    | cons v qs =>
      cases he₁ : d84 g₁ (qs ++ d38 v j₁) with
      | none => simp [d84,he₁] at h₁
      | some out₁ =>
        rcases out₁ with ⟨a,b⟩
        simp only [d84, he₁, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h₁
        rcases h₁ with ⟨rfl,rfl⟩
        cases g₂ with
        | nil =>
          simp only [d84,Option.some.injEq,Prod.mk.injEq] at h₂
          rcases h₂ with ⟨rfl,rfl⟩
          exact ((not_lt_of_ge (hb₂ v List.mem_cons_self)) (ha₁ v List.mem_cons_self)).elim
        | cons j₂ g₂ =>
          cases he₂ : d84 g₂ (qs ++ d38 v j₂) with
          | none => simp [d84,he₂] at h₂
          | some out₂ =>
            rcases out₂ with ⟨a',b'⟩
            simp only [d84, he₂, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h₂
            rcases h₂ with ⟨rfl,rfl⟩
            simp only [List.map_cons,List.cons.injEq] at hN₁ hN₂
            obtain ⟨hj₁,hN₁'⟩ := hN₁
            obtain ⟨hj₂,hN₂'⟩ := hN₂
            subst j₁
            subst j₂
            exact congrArg (List.cons (N v)) (ih he₁ he₂ hN₁' hN₂'
              (fun w hw => ha₁ w (List.mem_cons_of_mem _ hw))
              (fun w hw => ha₂ w (List.mem_cons_of_mem _ hw)) hb₁ hb₂)
lemma a57 (v : f67) (n : ℕ) :
    (d38 v n).map (fun a => a.2.length) =
      List.replicate n (v.2.length+1) := by
  simp [d38, e19, List.map_map, Function.comp_def]
def e30 (N : f67 → ℕ) (k : ℕ) : Finset f67 :=
  (f60 (fun a => N (false,a)) k).map ⟨fun a => (false,a), fun _ _ h => congrArg Prod.snd h⟩ ∪
  (f60 (fun a => N (true,a)) k).map ⟨fun a => (true,a), fun _ _ h => congrArg Prod.snd h⟩
lemma c9 (N : f67 → ℕ) (k : ℕ) (a : f67) :
    a ∈ e30 N k ↔
      a.2.length ≤ k ∧ a.2 ∈ d58 (fun b => N (a.1,b)) a.2.length := by
  rcases a with ⟨b,a⟩
  rw [e30, Finset.mem_union, Finset.mem_map, Finset.mem_map]
  change ((∃ x ∈ f60 (fun v => N (false,v)) k, (false,x) = (b,a)) ∨
    (∃ x ∈ f60 (fun v => N (true,v)) k, (true,x) = (b,a))) ↔ _
  cases b <;> simp [d96]
lemma b2 (N : f67 → ℕ) (k : ℕ)
    (done q : List f67) (hOK : e98 done q)
    (hR : ∀ v ∈ done ++ q, v ∈ e30 N k)
    (hord : e15 (q.map (fun a => a.2.length))) :
    ∃ g a b, d84 g q = some (a,b) ∧
      a.map N = g ∧ (∀ v ∈ a, v.2.length < k) ∧ (∀ v ∈ b, k ≤ v.2.length) := by
  classical
  let W := e30 N k
  generalize hm : W.card-done.length = m
  induction m using Nat.strong_induction_on generalizing done q with
  | h m ih =>
    cases q with
    | nil => exact ⟨[],[],[],rfl,rfl,by simp,by simp⟩
    | cons v q =>
      by_cases hk : v.2.length < k
      · let j := N v
        let q' := q ++ d38 v j
        have hOK' : e98 (done ++ [v]) q' := b45 hOK j
        have hR' (u : f67) (hu : u ∈ (done ++ [v]) ++ q') : u ∈ W := by
          have hu' : u ∈ (done ++ v :: q) ++ d38 v j := by
            simpa [q', List.append_assoc] using hu
          rcases List.mem_append.mp hu' with hu' | hu'
          · exact hR u hu'
          · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu'
            have hv := (c9 N k v).mp (hR v (List.mem_append_right _ List.mem_cons_self))
            exact (c9 _ _ _).mpr
              ⟨by simpa [e19] using hk,
                by simpa [e19] using
                  (a21).mpr ⟨hv.2,List.mem_range.mp hi⟩⟩
        have hq' : e15 (q'.map (fun a => a.2.length)) := by
          rw [List.map_append, a57]
          exact a93 hord j
        have hle : (done ++ [v]).length ≤ W.card := by
          have hnd : (done ++ [v]).Nodup := (List.nodup_append'.mp hOK'.1).1
          rw [← List.toFinset_card_of_nodup hnd]
          exact Finset.card_le_card (fun u hu => hR' u (List.mem_append_left _ (List.mem_toFinset.mp hu)))
        obtain ⟨g,a,b,hr,hN,ha,hb⟩ := ih (W.card-(done++[v]).length) (by
          rw [← hm]
          simp only [List.length_append,List.length_singleton] at hle ⊢
          omega) (done++[v]) q' hOK' hR' hq' rfl
        refine ⟨j::g,v::a,b,?_,by simp [j,hN], by simpa [hk] using ha,hb⟩
        change (d84 g q').map (fun out => (v::out.1,out.2)) = _
        simp [hr]
      · refine ⟨[],[],v::q,rfl,rfl,by simp,fun u hu => ?_⟩
        exact b86 hord (Nat.le_of_not_lt hk) _ (List.mem_map_of_mem (f := fun a : f67 => a.2.length) hu)
lemma a59 {k K : ℕ} {g : List ℕ} {q a b : List f67}
    {s : f24} (hq : q.map e25 = s.queue)
    (h : d84 g q = some (a,b)) (hdepth : ∀ v ∈ a, v.2.length < k)
    (hK : s.seen true + s.seen false + g.sum ≤ K) :
    ∃ t, f88 k K g s = some t ∧ t.queue = b.map e25 := by
  induction g generalizing q a b s with
  | nil =>
    simp only [d84, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    refine ⟨s,?_,hq.symm⟩
    simpa only [f88, List.sum_nil, Nat.add_zero, if_pos] using
      (show (if s.seen true + s.seen false ≤ K then some s else none) = some s by
        rw [if_pos (by simpa using hK)])
  | cons j g ih =>
    cases q with
    | nil => simp [d84] at h
    | cons v q =>
      cases he : d84 g (q ++ d38 v j) with
      | none => simp [d84,he] at h
      | some u =>
        rcases u with ⟨a',b'⟩
        simp only [d84,he,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        let s' := e52 s (e25 v) (q.map e25) j
        have hs' : (q ++ d38 v j).map e25 = s'.queue := by
          simp [s',e52,a56]
        have hc : s'.seen true + s'.seen false = s.seen true + s.seen false + j := by
          cases hv : (e25 v).1 <;> simp [s', e52,hv] <;> omega
        obtain ⟨t,ht,htq⟩ := ih hs' he (fun u hu => hdepth u (List.mem_cons_of_mem _ hu))
          (by rw [hc]; simpa [List.sum_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hK)
        have hc₀ : s.seen true + s.seen false ≤ K := by simp [List.sum_cons] at hK; omega
        have hv : (e25 v).2 < k := hdepth v List.mem_cons_self
        exact ⟨t,by simpa [f88,hc₀,← hq,hv,s'] using ht,htq⟩
def e47 : List f67 := [(true,[]),(false,[])]
structure f49 (k : ℕ) where
  word : List ℕ
  processed : List f67
  frontier : List f67
  replay : d84 word e47 = some (processed,frontier)
  interior : ∀ v ∈ processed, v.2.length < k
  boundary : ∀ v ∈ frontier, k ≤ v.2.length
lemma b68 (k : ℕ) : Function.Injective (@f49.word k) := by
  rintro ⟨g,a,b,ha,hi,hb⟩ ⟨g',a',b',ha',hi',hb'⟩ hh
  change g = g' at hh
  subst g'
  rw [ha] at ha'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ha')
  rfl
lemma a99 {g : List ℕ} {q a b : List f67}
    (h : d84 g q = some (a,b)) : a.length = g.length := by
  induction g generalizing q a b with
  | nil =>
    simp only [d84,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    rfl
  | cons j g ih =>
    cases q with
    | nil => simp [d84] at h
    | cons v qs =>
      cases he : d84 g (qs ++ d38 v j) with
      | none => simp [d84,he] at h
      | some res =>
        rcases res with ⟨a',b'⟩
        simp only [d84,he,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        simp [ih he]
def e32 {k : ℕ} (s : f49 k) (a : f67) : ℕ :=
  (s.word[s.processed.idxOf a]?).getD 0
lemma c93 {k : ℕ} (s : f49 k) :
    (s.processed ++ s.frontier).Nodup := by
  simpa using (c19 b34 s.replay).1
lemma c73 {k : ℕ} (s : f49 k) :
    s.processed.map (e32 s) = s.word := by
  have hlen := a99 s.replay
  have hn := (List.nodup_append'.mp (c93 s)).1
  apply List.ext_getElem (by simpa using hlen)
  intro i hi hj
  rw [List.getElem_map]
  simp only [e32, hn.idxOf_getElem]
  rw [List.getElem?_eq_getElem hj]
  rfl
lemma c87 {k : ℕ} (s : f49 k) (N : f67 → ℕ)
    (hN : s.processed.map N = s.word) {a : f67} (ha : a ∈ s.processed) :
    e32 s a = N a := by
  simp [e32, ← hN, List.getElem?_idxOf ha]
lemma b8 {I A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : I → Measure A) (ν : I → Measure B)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow A B I).symm
      ((Measure.infinitePi μ).prod (Measure.infinitePi ν))
      (Measure.infinitePi fun i => (μ i).prod (ν i)) := by
  classical
  let e := (MeasurableEquiv.arrowProdEquivProdArrow A B I).symm
  refine ⟨e.measurable, Measure.eq_infinitePi _ ?_⟩
  intro s U hU
  let P (x : I → A) (i : s) := x i
  let Q (x : I → B) (i : s) := x i
  let V : Set (s → A × B) := Set.univ.pi (fun i => U i)
  have hP : MeasurePreserving P (Measure.infinitePi μ) (Measure.pi fun i : s => μ i) := by
    refine ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _,?_⟩
    exact Measure.infinitePi_map_restrict μ
  have hQ : MeasurePreserving Q (Measure.infinitePi ν) (Measure.pi fun i : s => ν i) := by
    refine ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _,?_⟩
    exact Measure.infinitePi_map_restrict ν
  have hF := (MeasurePreserving.symm _
    (measurePreserving_arrowProdEquivProdArrow A B s (fun i => μ i) (fun i => ν i))).comp (hP.prod hQ)
  have hV : MeasurableSet V := MeasurableSet.univ_pi fun i => hU i
  have hS : MeasurableSet (Set.pi (↑s : Set I) U) := MeasurableSet.pi s.countable_toSet (fun i _ => hU i)
  let F (z : (I → A) × (I → B)) (i : s) := (z.1 i,z.2 i)
  have hpre : e ⁻¹' (Set.pi (↑s : Set I) U) = F ⁻¹' V := by
    ext z
    simp [e,F,V,Set.mem_pi,MeasurableEquiv.arrowProdEquivProdArrow,Equiv.arrowProdEquivProdArrow]
  rw [Measure.map_apply e.measurable hS, hpre]
  change MeasurePreserving F _ _ at hF
  rw [hF.measure_preimage hV.nullMeasurableSet, show V = _ from rfl, Measure.pi_pi]
  exact Finset.prod_coe_sort s (fun i => ((μ i).prod (ν i)) (U i))
noncomputable def e65 : Measure (f67 → ℝ × ℝ) :=
  Measure.infinitePi fun _ => f89.prod f89
noncomputable def d54 (c : NNReal) : Measure (f67 → ℕ) :=
  Measure.infinitePi fun _ => ProbabilityTheory.poissonMeasure c
def c38 (z : (f67 → ℝ × ℝ) × (f67 → ℕ)) :
    f67 → ℝ × ℝ × ℕ := fun a => ((z.1 a).1,(z.1 a).2,z.2 a)
lemma a53 (c : NNReal) :
    MeasurePreserving c38
      (e65.prod (d54 c)) (c97 c) := by
  have := c33
  let μ := f89.prod f89
  let ν := ProbabilityTheory.poissonMeasure c
  let e := (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℕ ≃ᵐ ℝ × ℝ × ℕ)
  have he : MeasurePreserving e (μ.prod ν) (e83 c) :=
    measurePreserving_prodAssoc _ _ _
  have ha := b8 (I := f67) (fun _ => μ) (fun _ => ν)
  have hb : MeasurePreserving (fun z : f67 → (ℝ × ℝ) × ℕ => fun i => e (z i))
      (Measure.infinitePi fun _ => μ.prod ν) (c97 c) := by
    refine ⟨measurable_pi_iff.mpr fun _ => he.measurable.comp (measurable_pi_apply _),?_⟩
    rw [Measure.infinitePi_map_pi _ (fun _ => he.measurable), he.map_eq]
    rfl
  exact hb.comp ha
def e69 {k : ℕ} (s : f49 k) : Set (f67 → ℕ) :=
  {N | s.processed.map N = s.word}
lemma a62 {k : ℕ} (s : f49 k) :
    MeasurableSet (e69 s) := by
  let : MeasurableSpace (List ℕ) := ⊤
  have hm (a : List f67) : Measurable (fun (N : f67 → ℕ) => a.map N) := by
    induction a with
    | nil => exact measurable_const
    | cons i a ih =>
      have hc : Measurable (fun w : ℕ × List ℕ => w.1 :: w.2) := Measurable.of_discrete
      exact hc.comp ((measurable_pi_apply i).prodMk ih)
  exact hm s.processed (show MeasurableSet {s.word} by trivial)
lemma c35 (c : NNReal) {k : ℕ} (s : f49 k) :
    d54 c (e69 s) =
      ∏ i ∈ Finset.range s.word.length, ProbabilityTheory.poissonMeasure c {s.word[i]?.getD 0} := by
  let J := Fin s.processed.length
  let f (i : J) : f67 := s.processed[i.val]
  let w (i : J) : ℕ := s.word[i.val]?.getD 0
  let V : Set (J → ℕ) := Set.univ.pi (fun i => {w i})
  have hf : Function.Injective f :=
    List.nodup_iff_injective_getElem.mp ((List.nodup_append'.mp (c93 s)).1)
  have hlen := a99 s.replay
  have he : e69 s = (fun (N : f67 → ℕ) i => N (f i)) ⁻¹' V := by
    ext N
    change s.processed.map N = s.word ↔ _
    simp only [Set.mem_preimage, V, Set.mem_univ_pi, Set.mem_singleton_iff]
    constructor
    · intro h i
      have hh := congrArg (fun l : List ℕ => l[i.val]?) h
      simpa [List.getElem?_map, List.getElem?_eq_getElem i.isLt, f, w] using congrArg (fun x : Option ℕ => x.getD 0) hh
    · intro h
      apply List.ext_getElem (by simpa using hlen)
      intro i hi hj
      have hi' : i < s.processed.length := by simpa using hi
      simpa [f,w,List.getElem?_eq_getElem hj] using h ⟨i,hi'⟩
  have hm : Measurable (fun (N : f67 → ℕ) i => N (f i)) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hmap := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : f67 => ProbabilityTheory.poissonMeasure c) hf
  rw [Measure.infinitePi_eq_pi (ι := J)] at hmap
  rw [he, ← Measure.map_apply hm (MeasurableSet.univ_pi (fun i => measurableSet_singleton _)),
    d54, hmap, Measure.pi_pi]
  change (∏ i : Fin s.processed.length, ProbabilityTheory.poissonMeasure c {s.word[i.val]?.getD 0}) = _
  exact (Fin.prod_univ_eq_prod_range
    (fun i : ℕ => ProbabilityTheory.poissonMeasure c {s.word[i]?.getD 0}) s.processed.length).trans (by rw [hlen])
lemma a18 {k : ℕ} (s : f49 k)
    (N : f67 → ℕ) (hN : N ∈ e69 s) (b : Bool)
    {v : List ℕ} (hv : v ∈ f60 (fun a => N (b,a)) k) :
    (b,v) ∈ s.processed ++ s.frontier := by
  obtain ⟨hroot,hchild⟩ := a25 s.replay hN
  induction v using List.reverseRecOn with
  | nil => exact hroot _ (by cases b <;> simp [e47])
  | append_singleton v j ih =>
    obtain ⟨hl,hgen⟩ := d96.mp hv
    have ⟨hpar,hj⟩ := a21.mp
      (by simpa using hgen : v ++ [j] ∈ d58 (fun a => N (b,a)) (v.length+1))
    have hlt : v.length < k := by simp at hl; omega
    have hm := ih (d96.mpr ⟨hlt.le,hpar⟩)
    have hproc : (b,v) ∈ s.processed := (List.mem_append.mp hm).resolve_right
      (fun h => (not_lt_of_ge (s.boundary _ h)) hlt)
    exact hchild _ hproc _ (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)
abbrev f33 (k : ℕ) (s : f49 k) (b : Bool) :=
  {a : List ℕ // (b,a) ∈ s.processed ++ s.frontier}
noncomputable def e60 {k : ℕ} (s : f49 k) (b : Bool)
    (x : f33 k s b → ℝ × ℝ) (a : List ℕ) : ℝ × ℝ × ℕ :=
  let m := if h : (b,a) ∈ s.processed ++ s.frontier then x ⟨a,h⟩ else (0,0)
  (m.1,m.2,e32 s (b,a))
noncomputable def f44 {k : ℕ} (s : f49 k) (b : Bool)
    (x : f33 k s b → ℝ × ℝ) : Bool × Bool :=
  (d49 (e60 s b x) k false,
    d49 (e60 s b x) k true)
lemma a68 {k : ℕ} (s : f49 k) (b : Bool) :
    Measurable (e60 s b) := by
  refine measurable_pi_iff.mpr fun a => ?_
  by_cases h : (b,a) ∈ s.processed ++ s.frontier
  · change Measurable (fun (x : f33 k s b → ℝ × ℝ) =>
      let m := if h : (b,a) ∈ s.processed ++ s.frontier then x ⟨a,h⟩ else (0,0)
      (m.1,m.2,e32 s (b,a)))
    simp only [dif_pos h]
    exact (measurable_pi_apply _).fst.prodMk ((measurable_pi_apply _).snd.prodMk measurable_const)
  · simp only [e60, dif_neg h]
    exact measurable_const
lemma a92 {k : ℕ} (s : f49 k) (b : Bool) :
    Measurable (f44 s b) :=
  ((a26 k false).comp (a68 s b)).prodMk
    ((a26 k true).comp (a68 s b))
lemma b81 {k : ℕ} (s : f49 k) (b : Bool)
    (N : f67 → ℕ) (hN : N ∈ e69 s)
    (x : f67 → ℝ × ℝ) (bound : Bool) :
    d49 (fun a => ((x (b,a)).1,(x (b,a)).2,N (b,a))) k bound =
      d49 (e60 s b (fun a => x (b,a.val))) k bound := by
  apply a82
  intro a ha
  have hm := a18 s N hN b ha
  simp only [e60, dif_pos hm, true_and]
  intro hlt
  exact (c87 s N hN
    ((List.mem_append.mp hm).resolve_right fun hc => (not_lt_of_ge (s.boundary _ hc)) hlt)).symm
lemma b23 (J : Type*) :
    MeasurePreserving (fun (x : J × Bool → ℝ) j => (x (j,false), x (j,true)))
      (Measure.infinitePi fun _ : J × Bool => f89)
      (Measure.infinitePi fun _ : J => f89.prod f89) := by
  have := c33
  let e := MeasurableEquiv.curry J Bool ℝ
  have he : MeasurePreserving e (Measure.infinitePi fun _ : J × Bool => f89)
      (Measure.infinitePi fun _ : J => Measure.infinitePi (fun _ : Bool => f89)) :=
    ⟨e.measurable, Measure.infinitePi_map_curry (fun _ _ => f89)⟩
  have hm : MeasurePreserving (fun x : Bool → ℝ => (x false,x true))
      (Measure.infinitePi (fun _ : Bool => f89)) (f89.prod f89) :=
    ⟨(measurable_pi_apply false).prodMk (measurable_pi_apply true),Measure.infinitePi_map_eval_prod (by decide)⟩
  have hg : MeasurePreserving (fun z : J → Bool → ℝ => fun i => (z i false,z i true))
      (Measure.infinitePi fun _ => Measure.infinitePi (fun _ : Bool => f89))
      (Measure.infinitePi fun _ => f89.prod f89) := by
    refine ⟨measurable_pi_iff.mpr (fun _ => hm.measurable.comp (measurable_pi_apply _)),?_⟩
    rw [Measure.infinitePi_map_pi _ (fun _ => hm.measurable),hm.map_eq]
  exact hg.comp he
noncomputable def b87 {k : ℕ} (s : f49 k) (b : Bool)
    (z : f33 k s b × Bool → ℝ) : Bool × Bool :=
  f44 s b (fun j => (z (j,false),z (j,true)))
def c80 {k : ℕ} (s : f49 k) :
    Set (f67 → ℝ × ℝ × ℕ) :=
  (fun (z : f67 → ℝ × ℝ × ℕ) a => (z a).2.2) ⁻¹' e69 s
noncomputable def d28 (k : ℕ) (b : Bool)
    (z : f67 → ℝ × ℝ × ℕ) : Bool × Bool :=
  (d49 (fun a => z (b,a)) k false, d49 (fun a => z (b,a)) k true)
lemma a7 {k : ℕ} (s : f49 k) :
    MeasurableSet (c80 s) :=
  (measurable_pi_iff.mpr fun a => (measurable_pi_apply a).snd.snd) (a62 s)
lemma a14 (k : ℕ) (b : Bool) :
    Measurable (d28 k b) :=
  ((a26 k false).prodMk (a26 k true)).comp
    (measurable_pi_iff.mpr fun a => measurable_pi_apply (b,a))
lemma a45 (c : NNReal) {k : ℕ} (s : f49 k) :
    c97 c (c80 s) =
      d54 c (e69 s) := by
  rw [← (a53 c).measure_preimage (a7 s).nullMeasurableSet]
  have := c33
  have : IsProbabilityMeasure e65 := by unfold e65; infer_instance
  have : IsProbabilityMeasure (d54 c) := by unfold d54; infer_instance
  rw [show c38 ⁻¹' c80 s =
    Set.univ ×ˢ e69 s by ext z; simp [c38,c80],
    Measure.prod_prod, measure_univ, one_mul]
lemma a77 (c : NNReal) {k : ℕ} (s : f49 k)
    (b : Bool) (v : Bool × Bool) :
    c97 c (c80 s ∩ d28 k b ⁻¹' {v}) =
      d54 c (e69 s) *
      (Measure.infinitePi fun _ : f33 k s b × Bool => f89)
        (b87 s b ⁻¹' {v}) := by
  have := c33
  have : IsProbabilityMeasure (d54 c) := by unfold d54; infer_instance
  let J := f33 k s b
  let E := f44 s b ⁻¹' {v}
  let proj (x : f67 → ℝ × ℝ) (j : J) := x (b,j.val)
  have hE := a92 s b (measurableSet_singleton v)
  have hp : MeasurePreserving proj e65
      (Measure.infinitePi (fun _ : J => f89.prod f89)) := by
    refine ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _,?_⟩
    exact Measure.map_infinitePi_infinitePi_of_inj (fun i j he => Subtype.ext (congrArg Prod.snd he))
  have hS := (a7 s).inter
    (a14 k b (measurableSet_singleton v))
  rw [← (a53 c).measure_preimage hS.nullMeasurableSet,
    show c38 ⁻¹'
        (c80 s ∩ d28 k b ⁻¹' {v}) =
        (proj ⁻¹' E) ×ˢ e69 s by
      ext ⟨x,N⟩
      change (N ∈ e69 s ∧
        (d49 (fun a => ((x (b,a)).1,(x (b,a)).2,N (b,a))) k false,
         d49 (fun a => ((x (b,a)).1,(x (b,a)).2,N (b,a))) k true) = v) ↔
        (f44 s b (proj x) = v ∧ N ∈ e69 s)
      by_cases hn : N ∈ e69 s
      · simp [hn,b81 s b N hn, f44,proj]; rfl
      · simp [hn],
    Measure.prod_prod, hp.measure_preimage hE.nullMeasurableSet, mul_comm,
    ← (b23 J).measure_preimage hE.nullMeasurableSet]
  rfl
noncomputable def f73 {n : ℕ} (known : List (g1 n)) (fallback : g1 n)
    (a : f67) : g1 n := by
  classical
  exact if h : ∃ w ∈ known, w.address = a then h.choose else fallback
lemma c59 {n : ℕ} {known : List (g1 n)}
    (hnd : (known.map g1.address).Nodup) (fallback : g1 n)
    {w : g1 n} (hw : w ∈ known) (a : f67) (ha : w.address = a) :
    f73 known fallback a = w := by
  classical
  let he : ∃ v ∈ known, v.address = a := ⟨w,hw,ha⟩
  unfold f73
  rw [dif_pos he]
  exact List.inj_on_of_nodup_map hnd he.choose_spec.1 hw (he.choose_spec.2.trans ha.symm)
lemma d91 {n : ℕ} {known : List (g1 n)} (fallback : g1 n)
    {a : f67} (ha : a ∈ known.map g1.address) :
    f73 known fallback a ∈ known ∧ (f73 known fallback a).address = a := by
  let he := List.mem_map.mp ha
  unfold f73
  rw [dif_pos he]
  exact he.choose_spec
lemma d10 {n k : ℕ} (s : f49 k)
    (records : List (e75 n))
    (ha : records.map (fun r => r.parent.address) = s.processed)
    (hlabels : records.map (fun r => r.labels.length) = s.word)
    (r : e75 n) (hr : r ∈ records) :
    e32 s r.parent.address = r.labels.length := by
  have hf : records.map (fun r => e32 s r.parent.address) =
      records.map (fun r => r.labels.length) := by
    simpa only [Function.comp_def, List.map_map] using
      (show (records.map (fun r => r.parent.address)).map (e32 s) =
        records.map (fun r => r.labels.length) from by
          rw [ha,c73, hlabels])
  exact List.map_inj_left.mp hf r hr
lemma c90 {n : ℕ} (r : e75 n)
    (i : Fin r.labels.length) :
    let w : g1 n := ⟨e19 r.parent.address i,
      ⟨!r.parent.vertex.side,r.labels[i.val],r.parent.vertex.depth+1⟩,r.parent.vertex⟩
    w ∈ e6 r.parent r.labels := by
  exact List.mem_map.mpr ⟨(r.labels[i.val],i.val),
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt),rfl⟩
lemma b10 {k : ℕ} (s : f49 k) (b : Bool) (a : List ℕ)
    (_ha : (b,a) ∈ s.processed ++ s.frontier) {i : ℕ} (hi : i < e32 s (b,a)) :
    (b,a++[i]) ∈ s.processed ++ s.frontier := by
  have hproc : (b,a) ∈ s.processed := by
    by_contra hn
    have hindex : s.processed.idxOf (b,a) = s.processed.length := List.idxOf_eq_length hn
    have hzero : e32 s (b,a) = 0 := by
      rw [e32, hindex, a99 s.replay,
        List.getElem?_eq_none (Nat.le_refl _)]
      rfl
    omega
  exact (a25 s.replay (c73 s)).2 _ hproc _
    (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
lemma a31 {n k : ℕ} (s : f49 k) (b : Bool)
    (x : Bool × (Fin n × Fin n) → ℝ) (A : Admissibility n) (r : Fin n × Fin n)
    (F : List ℕ → g1 n)
    (hroot : d93 (F []) = (if b then Sum.inl r else Sum.inr r))
    (hchild : ∀ a, (b,a) ∈ s.processed ++ s.frontier → a.length < k →
      ∀ i : Fin (e32 s (b,a)),
        (F (a++[i.val])).vertex.side = !(F a).vertex.side ∧ (F (a++[i.val])).previous = (F a).vertex)
    (hneigh : ∀ a, (b,a) ∈ s.processed ++ s.frontier → a.length < k → ∀ j,
      A (g6 (F a).vertex j) ↔ j = (F a).previous.label ∨
        ∃ i : Fin (e32 s (b,a)), (F (a++[i.val])).vertex.label = j) :
    e61 (b75 (d98 x).1
      (d98 x).2 A) k (fun d => if d then Sum.inl r else Sum.inr r) b =
      f44 s b (fun a => f46 x (F a.val)) := by
  classical
  let R := b75 (d98 x).1 (d98 x).2 A
  let G := fun a => d93 (F a)
  let X := e60 s b (fun a => f46 x (F a.val))
  let Q := fun a => (b,a) ∈ s.processed ++ s.frontier
  have hrootQ : Q [] := (a25 s.replay (c73 s)).1 _
    (by cases b <;> simp [e47])
  have hc (a i) (ha : Q a) (hi : i < (X a).2.2) : Q (a++[i]) :=
    b10 s b a ha hi
  have hR (a : List ℕ) (ha : Q a) (hk : a.length < ([] : List ℕ).length+k) (e : f58 n) :
      R (G a) e ↔ ∃ i, i < (X a).2.2 ∧ G (a++[i]) = e ∧ (X (a++[i])).1 < (X a).2.1 := by
    let child (i : Fin (e32 s (b,a))) := F (a++[i.val])
    have hr := b56 x A (F a) _ child (hchild a ha (by simpa using hk))
      (hneigh a ha (by simpa using hk)) e
    refine hr.trans ?_
    simp only [Fin.exists_iff]
    apply exists_congr
    intro i
    refine ⟨fun ⟨hi,hge,hm⟩ => ⟨hi,hge,?_⟩, fun ⟨hi,hge,hm⟩ => ⟨hi,hge,?_⟩⟩
    · have ha' : (b,a) ∈ s.processed ++ s.frontier := ha
      have hb' : (b,a++[i]) ∈ s.processed ++ s.frontier := hc a i ha hi
      simpa only [X,e60,dif_pos ha',dif_pos hb',child] using hm
    · have ha' : (b,a) ∈ s.processed ++ s.frontier := ha
      have hb' : (b,a++[i]) ∈ s.processed ++ s.frontier := hc a i ha hi
      simpa only [X,e60,dif_pos ha',dif_pos hb',child] using hm
  obtain ⟨hl,hu⟩ := a23 R G X Q hc k [] hrootQ hR
  unfold e61 f44
  simp only [← hroot]
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq,R,G,X,List.nil_append] using hl
  · apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq,R,G,X,List.nil_append] using hu
def f15 {n k : ℕ} (root : Fin n × Fin n) (K : ℕ) (s : f49 k) :
    Set (Admissibility n) :=
  f10 root k K s.word \ f34 root k K s.word.length
lemma a71 {n k K : ℕ} (s : f49 k) (b : Bool)
    (root : Fin n × Fin n) (A : Admissibility n) (hA : A ∈ f15 root K s) :
    ∃ e : f33 k s b × Bool ↪ Bool × (Fin n × Fin n),
      ∀ x : Bool × (Fin n × Fin n) → ℝ,
        e61 (b75 (d98 x).1
          (d98 x).2 A) k (fun d => if d then Sum.inl root else Sum.inr root) b =
        b87 s b (fun j => x (e j)) := by
  classical
  obtain ⟨⟨t,⟨hroot,he⟩,hg⟩,hclean⟩ := hA
  have hg' : t.count = (f71 root).count ++ s.word := by simpa [f71] using hg
  obtain ⟨recs,hrecords,hcounts⟩ := d0 s.word he hg'
  obtain ⟨a,q,hname,herase,hq⟩ := b61 hrecords (a86 root)
  have hnamed := a84 hname
  rw [hcounts, show (e35 root).map g1.address = e47 from rfl,
    s.replay] at hnamed
  obtain ⟨ha,hqa⟩ := Prod.mk.inj (Option.some.inj hnamed.symm)
  let L := a.map e75.parent ++ q
  have hL : L.map g1.address = s.processed ++ s.frontier := by
    simp only [L,List.map_append,List.map_map,Function.comp_def,ha,hqa]
  have hnd : (L.map g1.address).Nodup := hL.symm ▸ c93 s
  have hk : f22 t L := by
    simpa [L] using b90 hrecords (prior := []) (a86 root)
      (by simpa using b54 root) hname
  have hvalid := c0 hname (fun u hu => by
    simp only [e35, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> simp [d94,e25,f74])
  have hmem := a39 hname
  have hlabels : a.map (fun r => r.labels.length) = s.word := by
    rw [← herase, List.map_map] at hcounts
    exact hcounts
  let f₀ : g1 n := ⟨(b,[]),⟨true,root.1,0⟩,⟨false,root.2,0⟩⟩
  let F (u : List ℕ) := f73 L f₀ (b,u)
  have hF (u : List ℕ) (hu : (b,u) ∈ s.processed ++ s.frontier) :
      F u ∈ L ∧ (F u).address = (b,u) := d91 f₀ (hL.symm ▸ hu)
  have hFr : d93 (F []) = (if b then Sum.inl root else Sum.inr root) := by
    cases b
    · let v : g1 n := ⟨(false,[]),⟨false,root.2,0⟩,⟨true,root.1,0⟩⟩
      change d93 (f73 L f₀ (false,[])) = Sum.inr root
      rw [c59 hnd f₀ (hmem.1 v (by simp [v,e35])) _ rfl]
      cases root
      rfl
    · let v : g1 n := ⟨(true,[]),⟨true,root.1,0⟩,⟨false,root.2,0⟩⟩
      change d93 (f73 L f₀ (true,[])) = Sum.inl root
      rw [c59 hnd f₀ (hmem.1 v (by simp [v,e35])) _ rfl]
      cases root
      rfl
  have hlocal (u : List ℕ) (hu : (b,u) ∈ s.processed ++ s.frontier) (hdepth : u.length < k) :
      (∀ i : Fin (e32 s (b,u)),
        (F (u++[i.val])).vertex.side = !(F u).vertex.side ∧ (F (u++[i.val])).previous = (F u).vertex) ∧
      (∀ j, A (g6 (F u).vertex j) ↔ j = (F u).previous.label ∨
        ∃ i : Fin (e32 s (b,u)), (F (u++[i.val])).vertex.label = j) := by
    have hproc : (b,u) ∈ s.processed := (List.mem_append.mp hu).resolve_right
      (fun h => (not_lt_of_ge (s.boundary _ h)) hdepth)
    obtain ⟨p,hp,haddr⟩ := List.mem_map.mp (ha.symm ▸ hproc)
    have hpL : p.parent ∈ L := List.mem_append_left _ (List.mem_map_of_mem hp)
    have hFu : F u = p.parent := c59 hnd f₀ hpL _ haddr
    have hdeg : e32 s (b,u) = p.labels.length := by
      rw [← haddr]
      exact d10 s a ha hlabels p hp
    have hc (i : Fin p.labels.length) :
        F (u++[i.val]) = ⟨e19 p.parent.address i,
          ⟨!p.parent.vertex.side,p.labels[i.val],p.parent.vertex.depth+1⟩,p.parent.vertex⟩ := by
      apply c59 hnd f₀ (hmem.2 p hp _ (c90 p i))
      simp [e19,haddr]
    rw [hFu]
    constructor
    · intro i
      have hcast := hc (Fin.cast hdeg i)
      simp only [Fin.val_cast] at hcast
      rw [hcast]
      exact ⟨rfl,rfl⟩
    · intro j
      rw [d2 hroot he hclean hrecords herase hname hk p hp j]
      apply or_congr_right
      constructor
      · intro hj
        obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp hj
        refine ⟨Fin.cast hdeg.symm ⟨i,hi⟩,?_⟩
        simp only [Fin.val_cast]
        rw [hc ⟨i,hi⟩]
        exact heq
      · rintro ⟨i,hi⟩
        have hcast := hc (Fin.cast hdeg i)
        simp only [Fin.val_cast] at hcast
        rw [hcast] at hi
        exact List.mem_iff_getElem.mpr ⟨i.val,(Fin.cast hdeg i).isLt,hi⟩
  let J := f33 k s b
  let e (j : J × Bool) :=
    (if j.2 then (F j.1.val).vertex.side else !(F j.1.val).vertex.side, f38 (F j.1.val))
  have hei : Function.Injective e := by
    rintro ⟨i,d⟩ ⟨j,d'⟩ heq
    have hFi := hF i.val i.property
    have hFj := hF j.val j.property
    have heqF := a8 hk.1 hvalid (b74 hname)
      hFi.1 hFj.1 (by rw [hFi.2,hFj.2]) (congrArg Prod.snd heq)
    have hij : i = j := Subtype.ext (congrArg Prod.snd (hFi.2.symm.trans
      ((congrArg g1.address heqF).trans hFj.2)))
    subst j
    have h := congrArg Prod.fst heq
    have hd : d = d' := by cases d <;> cases d' <;> cases hs : (F i.val).vertex.side <;> simp_all [e]
    exact Prod.ext rfl hd
  refine ⟨⟨e,hei⟩,fun x => ?_⟩
  exact a31 s b x A root F hFr
    (fun u hu hd => (hlocal u hu hd).1) (fun u hu hd => (hlocal u hu hd).2)
noncomputable def e56 {n : ℕ} (p : unitInterval) (r : Fin n × Fin n) :
    Measure ((Bool × (Fin n × Fin n) → ℝ) × Admissibility n) :=
  (Measure.infinitePi fun _ : Bool × (Fin n × Fin n) => f89).prod (f72 p r)
noncomputable def d86 {n : ℕ} (z : (Bool × (Fin n × Fin n) → ℝ) × Admissibility n) :
    Profile n × Admissibility n :=
  (f47 (d98 z.1),z.2)
lemma b39 {n : ℕ} (p : unitInterval) (r : Fin n × Fin n) :
    MeasurePreserving d86 (e56 p r) (f13 p r) := by
  have := c33
  let μ := Measure.infinitePi fun _ : Bool × (Fin n × Fin n) => f89
  let ν := Admissibility.law n p
  let C := e26 {r}
  have hprod : ProbabilityTheory.cond (μ.prod ν) (Set.univ ×ˢ C) =
      μ.prod (ProbabilityTheory.cond ν C) := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.prod_prod, measure_univ, one_mul,
      ← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_smul_right]
  rw [show e56 p r = μ.prod (ProbabilityTheory.cond ν C) from rfl, ← hprod]
  exact a80 p r
lemma a63 {n k : ℕ} (p : unitInterval) (r : Fin n × Fin n)
    (K : ℕ) (s : f49 k) :
    e56 p r (Prod.snd ⁻¹' f15 r K s) =
      f72 p r (f15 r K s) := by
  have := c33
  rw [e56,show Prod.snd ⁻¹' f15 r K s = Set.univ ×ˢ f15 r K s by
    ext z; simp, Measure.prod_prod, measure_univ, one_mul]
lemma b12 {n k : ℕ} (p : unitInterval) (hp : 0 < (p : ℝ))
    (r : Fin n × Fin n) (K : ℕ) (s : f49 k) (b : Bool) (v : Bool × Bool) :
    e56 p r
      (Prod.snd ⁻¹' f15 r K s ∩ {z | c66 k (d86 z) r b = v}) =
    f72 p r (f15 r K s) *
      (Measure.infinitePi fun _ : f33 k s b × Bool => f89)
        (b87 s b ⁻¹' {v}) := by
  classical
  have := c33
  let ν := f72 p r
  have : IsProbabilityMeasure ν := c86 p hp r
  let C := f15 r K s
  let J := f33 k s b × Bool
  let I := Bool × (Fin n × Fin n)
  let μ := Measure.infinitePi fun _ : I => f89
  let Y (z : (I → ℝ) × Admissibility n) := c66 k (d86 z) r b
  let f := b87 s b
  by_cases hc : C.Nonempty
  · obtain ⟨A₀,hA₀⟩ := hc
    obtain ⟨e₀,_⟩ := a71 s b r A₀ hA₀
    let e (A : Admissibility n) : J ↪ I :=
      if hA : A ∈ C then (a71 s b r A hA).choose else e₀
    have hY : Measurable Y := (Measurable.of_discrete (f := fun ω : Profile n × Admissibility n =>
      c66 k ω r b)).comp (b39 p r).measurable
    have hf : Measurable f := (a92 s b).comp
      (b23 _).measurable
    have hlocal (A : Admissibility n) (hA : A ∈ C) :
        ∀ᵐ x ∂μ, Y (x,A) = f (fun j => x (e A j)) := by
      filter_upwards [(b63 n).quasiMeasurePreserving.ae
          (a42 n A)] with x hx
      change e61 (c31 (f47 (d98 x)) A)
        k (fun d => if d then Sum.inl r else Sum.inr r) b = _
      rw [hx]
      simpa only [e,dif_pos hA,f] using (a71 s b r A hA).choose_spec x
    exact c21 ν C MeasurableSet.of_discrete {v} (measurableSet_singleton v) e Y f hY hf hlocal
  · have he : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hc
    change (μ.prod ν) (Prod.snd ⁻¹' C ∩ {z | Y z = v}) = ν C * _
    simp [he]
lemma a55 {Ω : ℕ → Type*} {Z J : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Z]
    (μ : ∀ n, Measure (Ω n)) (ν : Measure Z) [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    (T : Finset J) (A : (n : ℕ) → J → Set (Ω n)) (B : J → Set Z)
    (hA : ∀ n j, j ∈ T → MeasurableSet (A n j)) (hB : ∀ j ∈ T, MeasurableSet (B j))
    (hAd : ∀ n, (↑T : Set J).PairwiseDisjoint (A n)) (hBd : (↑T : Set J).PairwiseDisjoint B)
    (hμ : Tendsto (fun n => (μ n).real Set.univ) atTop (𝓝 (ν.real Set.univ)))
    (h : ∀ j ∈ T, Tendsto (fun n => (μ n).real (A n j)) atTop (𝓝 (ν.real (B j)))) :
    Tendsto (fun n => (μ n).real (⋃ j ∈ T, A n j)ᶜ) atTop (𝓝 (ν.real (⋃ j ∈ T, B j)ᶜ)) := by
  have h1 (n : ℕ) : (μ n).real (⋃ j ∈ T, A n j)ᶜ = (μ n).real Set.univ -
      ∑ j ∈ T, (μ n).real (A n j) := by
    rw [measureReal_compl (Finset.measurableSet_biUnion T (hA n)), measureReal_biUnion_finset (hAd n) (hA n)]
  have h2 : ν.real (⋃ j ∈ T, B j)ᶜ = ν.real Set.univ - ∑ j ∈ T, ν.real (B j) := by
    rw [measureReal_compl (Finset.measurableSet_biUnion T hB), measureReal_biUnion_finset hBd hB]
  simp only [h1, h2]
  exact hμ.sub (tendsto_finsetSum _ h)
lemma b46 {n k K : ℕ} (r : Fin n × Fin n) (s : f49 k)
    {A : Admissibility n} {t : f51 n}
    (ht : f78 k K A s.word.length (f71 r) = some t) (hc : t.count = s.word) :
    ∀ v ∈ t.queue, k ≤ v.depth := by
  have hr := d27 s.word ht (by simpa [f71] using hc)
  rw [b20] at hr
  obtain ⟨a,b,hab,hq,_⟩ := b18 (q := e47) rfl hr
  have hb : b = s.frontier := (Prod.mk.inj (Option.some.inj (hab.symm.trans s.replay))).2
  subst b
  intro v hv
  have hm : (v.side,v.depth) ∈ s.frontier.map e25 := by
    rw [hq]
    exact List.mem_map_of_mem hv
  obtain ⟨w,hw,he⟩ := List.mem_map.mp hm
  have hdepth : w.2.length = v.depth := congrArg Prod.snd he
  rw [← hdepth]
  exact s.boundary w hw
lemma d5 {n k K j l : ℕ} {A : Admissibility n} {s t : f51 n}
    (ht : f78 k K A j s = some t) (hterm : ∀ v ∈ t.queue, k ≤ v.depth)
    (hle : j ≤ l) :
    f78 k K A l s = some t := by
  have hK := e45 ht
  have hstay : f78 k K A 1 t = some t := by
    cases hq : t.queue with
    | nil => simp [f78,hK,hq]
    | cons v vs =>
      have hv : ¬ v.depth < k := not_lt_of_ge (hterm v (hq ▸ List.mem_cons_self))
      simp [f78,hK,hq,hv]
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hle
  induction a with
  | zero => simpa using ht
  | succ a ih =>
    rw [Nat.add_succ, b92, ih (Nat.le_add_right _ _)]
    exact hstay
lemma a97 {n k K : ℕ} (r : Fin n × Fin n) :
    Pairwise (fun s t : f49 k => Disjoint (f15 (K := K) r s)
      (f15 (K := K) r t)) := by
  intro s t hst
  apply Set.disjoint_left.mpr
  intro A hA hB
  obtain ⟨⟨u,⟨_,hu⟩,hs⟩,_⟩ := hA
  obtain ⟨⟨v,⟨_,hv⟩,ht⟩,_⟩ := hB
  apply hst
  apply b68 k
  rcases le_total s.word.length t.word.length with hlen | hlen
  · have h := d5 hu (b46 r s hu hs) hlen
    rw [hv] at h
    exact hs.symm.trans ((congrArg f51.count (Option.some.inj h).symm).trans ht)
  · have h := d5 hv (b46 r t hv ht) hlen
    rw [hu] at h
    exact hs.symm.trans ((congrArg f51.count (Option.some.inj h)).trans ht)
lemma b60 (k : ℕ) :
    (⋃ s : f49 k, c80 s) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro X
  let N (a : f67) := (X a).2.2
  have hr (a : f67) (ha : a ∈ [] ++ e47) : a ∈ e30 N k := by
    simp only [List.nil_append,e47,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl <;> simp [c9,d58]
  obtain ⟨g,a,b,h,hN,hi,hb⟩ := b2 N k [] e47
    b34 hr (by simp [e47,e15])
  exact Set.mem_iUnion.mpr ⟨⟨g,a,b,h,hi,hb⟩,hN⟩
lemma a81 (k : ℕ) :
    Pairwise (fun s t : f49 k => Disjoint (c80 s)
      (c80 t)) := by
  intro s t hst
  apply Set.disjoint_left.mpr
  intro X hs ht
  apply hst
  exact b68 k
    (a15 s.replay t.replay hs ht s.interior t.interior s.boundary t.boundary)
lemma a32 (c : NNReal) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ T : Finset (f49 k), (c97 c).real
      (⋃ s ∈ T, c80 s)ᶜ < η := by
  classical
  have := c33
  have : IsProbabilityMeasure (e83 c) := by unfold e83; infer_instance
  let ν := c97 c
  have : IsProbabilityMeasure ν := by unfold ν c97; infer_instance
  let : Countable (f49 k) := (b68 k).countable
  let : Encodable (f49 k) := Encodable.ofCountable _
  let T (i : ℕ) := ((Finset.range i).image (Encodable.decode (α := f49 k))).eraseNone
  let B (i : ℕ) := ⋃ s ∈ T i, c80 s
  have hmono : Monotone B := by
    intro i j hij
    refine Set.biUnion_mono (fun s hs => ?_) fun _ _ => Set.Subset.rfl
    exact Finset.eraseNone.monotone (Finset.image_subset_image (Finset.range_mono hij)) hs
  have hB : (⋃ i, B i) = Set.univ := by
    rw [← b60 k]
    apply le_antisymm
    · exact Set.iUnion_subset fun i => Set.iUnion_subset fun s => Set.iUnion_subset fun _ => Set.subset_iUnion _ s
    · apply Set.iUnion_subset
      intro s X hX
      let i := Encodable.encode s + 1
      have hs : s ∈ T i := Finset.mem_eraseNone.mpr (Finset.mem_image.mpr
        ⟨Encodable.encode s,Finset.mem_range.mpr (Nat.lt_succ_self _),Encodable.encodek s⟩)
      exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨hs,hX⟩⟩⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := ν) hmono
  rw [hB,measure_univ] at hlim
  have hl : Tendsto (fun i => ν.real (B i)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Measure.real, ENNReal.toReal_one] using
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hlim
  obtain ⟨i,hi⟩ := (hl.eventually_const_lt (show 1-η < 1 by linarith)).exists
  refine ⟨T i,?_⟩
  have hm : MeasurableSet (B i) := Finset.measurableSet_biUnion (T i) fun s _ => a7 s
  change ν.real (B i)ᶜ < η
  rw [measureReal_compl hm,probReal_univ]
  linarith
lemma b76 {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (p : ℕ → unitInterval) (c : NNReal) (hc : 0 < c)
    (hp : Tendsto (fun i => (p i : ℝ)*(ns i : ℝ)) atTop (𝓝 (c : ℝ)))
    (r : ∀ i, Fin (ns i) × Fin (ns i)) (k : ℕ) (b : Bool) (v : Bool × Bool) :
    Tendsto (fun i => e56 (p i) (r i)
        {z | c66 k (d86 z) (r i) b = v}) atTop
      (𝓝 (c97 c (d28 k b ⁻¹' {v}))) := by
  classical
  have := c33
  have : IsProbabilityMeasure (e83 c) := by unfold e83; infer_instance
  let ν := c97 c
  have : IsProbabilityMeasure ν := by unfold ν c97; infer_instance
  let μ i := e56 (p i) (r i)
  have hpos : ∀ᶠ i in atTop, 0 < (p i : ℝ) := by
    filter_upwards [(tendsto_order.mp hp).1 0 (show (0 : ℝ) < (c : ℝ) from hc)] with i hi
    exact pos_of_mul_pos_left hi (Nat.cast_nonneg _)
  have hfinite : ∀ i, IsFiniteMeasure (g12 (p i) (ι := Fin (ns i) × Fin (ns i))) := by
    intro i
    unfold g12
    infer_instance
  have hμfinite : ∀ i, IsFiniteMeasure (μ i) := by
    intro i
    unfold μ e56 f72
    infer_instance
  let Q (i : ℕ) := {z | c66 k (d86 z) (r i) b = v}
  let R := d28 k b ⁻¹' {v}
  have hQ (i : ℕ) : MeasurableSet (Q i) :=
    (b39 (p i) (r i)).measurable
      (MeasurableSet.of_discrete : MeasurableSet {ω : Profile (ns i) × Admissibility (ns i) |
        c66 k ω (r i) b = v})
  have hR : MeasurableSet R := a14 k b (measurableSet_singleton v)
  have hreal : Tendsto (fun i => (μ i).real (Q i)) atTop (𝓝 (ν.real R)) := by
    apply a4 μ ν Q R hQ hR
    intro η hη
    obtain ⟨T,hT⟩ := a32 c k (half_pos hη)
    let K := 2 + ∑ s ∈ T, s.word.sum
    have hK : 2 ≤ K := Nat.le_add_right 2 _
    let A (i : ℕ) (s : f49 k) :
        Set ((Bool × (Fin (ns i) × Fin (ns i)) → ℝ) × Admissibility (ns i)) :=
      Prod.snd ⁻¹' f15 (r i) K s
    let B (s : f49 k) := c80 s
    have hmA (i : ℕ) (s : f49 k) (_ : s ∈ T) : MeasurableSet (A i s) :=
      measurable_snd MeasurableSet.of_discrete
    have hmB (s : f49 k) (_ : s ∈ T) : MeasurableSet (B s) :=
      a7 s
    have hdA (i : ℕ) : (↑T : Set (f49 k)).PairwiseDisjoint (A i) := by
      intro s _ t _ hst
      exact Disjoint.preimage Prod.snd (a97 (K := K) (r i) hst)
    have hdB : (↑T : Set (f49 k)).PairwiseDisjoint B :=
      fun _ _ _ _ hst => a81 k hst
    have hmass (s : f49 k) (hs : s ∈ T) :
        Tendsto (fun i => f72 (p i) (r i) (f15 (r i) K s))
          atTop (𝓝 (d54 c (e69 s))) := by
      have hsub : s.word.sum ≤ ∑ t ∈ T, t.word.sum :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (f49.word j).sum) hs
      obtain ⟨t,ht,_⟩ := a59 (s := e46) rfl s.replay
        s.interior (by change 1+1+s.word.sum ≤ K; omega)
      rw [c35, ← b88 c k K s.word]
      exact c18 hns k K s.word ht hK p r c hc (by simpa [mul_comm] using hp)
    have hmassR (s : f49 k) (hs : s ∈ T) :
        Tendsto (fun i => (μ i).real (A i s)) atTop (𝓝 (ν.real (B s))) := by
      simp only [A,B,μ,ν,Measure.real,a63,a45]
      have : IsProbabilityMeasure (d54 c) := by unfold d54; infer_instance
      exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp (hmass s hs)
    have huniv : Tendsto (fun i => (μ i).real Set.univ) atTop (𝓝 (ν.real Set.univ)) := by
      rw [probReal_univ]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hpos] with i hi
      have : IsProbabilityMeasure (f72 (p i) (r i)) := c86 _ hi _
      have : IsProbabilityMeasure (μ i) := by unfold μ e56; infer_instance
      exact probReal_univ.symm
    have hcompl := a55 μ ν T A B hmA hmB hdA hdB huniv hmassR
    have hl : ν.real (⋃ s ∈ T, B s)ᶜ < η := hT.trans (half_lt_self hη)
    refine ⟨T,A,B,hmA,hmB,hdA,hdB,(hcompl.eventually_lt_const hl).mono (fun _ hi => hi.le),hl.le,?_⟩
    intro s hs
    let W := (Measure.infinitePi fun _ : f33 k s b × Bool => f89)
          (b87 s b ⁻¹' {v})
    have : IsProbabilityMeasure (d54 c) := by unfold d54; infer_instance
    have hm := ((ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp (hmass s hs)).mul_const W.toReal
    rw [show ν.real (B s ∩ R) =
        (d54 c (e69 s)).toReal * W.toReal by
      rw [Measure.real,a77,ENNReal.toReal_mul]]
    refine hm.congr' ?_
    filter_upwards [hpos] with i hi
    change (f72 (p i) (r i) (f15 (r i) K s)).toReal * W.toReal =
      (μ i).real (A i s ∩ Q i)
    rw [Measure.real,b12 (p i) hi (r i) K s b v,ENNReal.toReal_mul]
  have ht := ENNReal.tendsto_ofReal hreal
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at ht
  exact ht.congr fun i => ENNReal.ofReal_toReal (measure_ne_top _ _)
lemma e36 : d6 := by
  intro ns hns p c hc hp r k b v
  have h := b76 hns p c hc hp r k b v
  have := c33
  have : IsProbabilityMeasure (e83 c) := by unfold e83; infer_instance
  have : IsProbabilityMeasure (d72 c) := by unfold d72; infer_instance
  have htree : MeasurePreserving (fun (z : f67 → ℝ × ℝ × ℕ) a => z (b,a))
      (c97 c) (d72 c) :=
    (measurePreserving_eval (fun _ : Bool => d72 c) b).comp (b16 c)
  let R : Set (List ℕ → ℝ × ℝ × ℕ) :=
    {X | (d49 X k false, d49 X k true) = v}
  have hR : MeasurableSet R :=
    ((a26 k false).prodMk
      (a26 k true)) (measurableSet_singleton v)
  rw [show d28 k b ⁻¹' {v} =
    (fun (z : f67 → ℝ × ℝ × ℕ) a => z (b,a)) ⁻¹' R from rfl, htree.measure_preimage hR.nullMeasurableSet] at h
  exact h.congr fun i => (b39 (p i) (r i)).measure_preimage
    MeasurableSet.of_discrete.nullMeasurableSet
lemma c27 : b4 :=
  b44 e36
lemma c64 : c95 :=
  b48 c27
lemma aux_lower_sequence {C : ℝ} (hC : 0 < C) (hC' : C < 9/4) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {ns : ℕ → ℕ}, Tendsto ns atTop atTop → ∀ (p : ∀ i, unitInterval),
      (∀ᶠ i in atTop, (p i : ℝ)*(ns i : ℝ) ≤ C*(Real.log (ns i))^2) →
      Tendsto (fun i => marketLaw (ns i) (p i) (hyperbolaEvent (ns i) (p i) ε)) atTop (𝓝 0) :=
  d61 c64 hC hC'

end PittelHyperbola

theorem OMA.solution : OMA.R_Arxiv_2406_10319_pittel_hyperbola_threshold_R1.H2 := by
  intro η hη
  have hC0 : (0 : ℝ) < (9 / 4 : ℝ) * (1 - η) := by nlinarith [hη.1, hη.2]
  have hC1 : (9 / 4 : ℝ) * (1 - η) < 9 / 4 := by nlinarith [hη.1, hη.2]
  obtain ⟨ε, hε, hlow⟩ := PittelHyperbola.aux_lower_sequence hC0 hC1
  refine ⟨ε, hε, ?_⟩
  refine PittelHyperbola.aux_sequence_to_isup
    (fun n (p : {p : unitInterval // 1 / (n : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (9 / 4 : ℝ) * (1 - η) * (Real.log n) ^ 2 / n}) =>
      Arxiv.«2406.10319».marketLaw n p.1 (Arxiv.«2406.10319».hyperbolaEvent n p.1 ε)) ?_
  intro ns hns p
  have hns' : Filter.Tendsto ns Filter.atTop Filter.atTop := hns.tendsto_atTop
  refine hlow hns' (fun i => (p i).1) ?_
  filter_upwards [hns'.eventually (Filter.eventually_gt_atTop 0)] with i hi
  have hni : (0 : ℝ) < (ns i : ℝ) := by exact_mod_cast hi
  exact (le_div_iff₀ hni).mp (p i).2.2
