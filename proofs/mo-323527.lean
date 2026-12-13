import OMAStatements.S_mo_323527
import Mathlib

namespace OMA.Aux323527

open Set Filter Topology

open OMA.S_mo_323527

lemma lemA {Y : Type*} [TopologicalSpace Y] {X O F : Set Y} {p : Y} (hX : IsPreconnected X)
    (hp : p ∈ X) (hO : IsOpen O) (hF : IsOpen F) (hd : ∀ q, q ∈ O → q ∉ F)
    (hc : ∀ q, q ∈ O ∨ q = p ∨ q ∈ F) :
    IsPreconnected (X ∩ (O ∪ {p})) := by
  have key : ∀ U V : Set Y, IsOpen U → IsOpen V → X ∩ (O ∪ {p}) ⊆ U ∪ V → p ∈ U →
      (X ∩ (O ∪ {p}) ∩ V).Nonempty → (X ∩ (O ∪ {p}) ∩ (U ∩ V)).Nonempty := by
    rintro U V hU hV hsub hpU ⟨z, ⟨hzX, hzO⟩, hzV⟩
    rcases hzO with hzO | hzp
    · have h1 : X ⊆ (U ∪ F) ∪ (V ∩ O) := by
        intro w hw
        rcases hc w with h | h | h
        · rcases hsub ⟨hw, Or.inl h⟩ with h' | h'
          · exact Or.inl (Or.inl h')
          · exact Or.inr ⟨h', h⟩
        · rw [h]; exact Or.inl (Or.inl hpU)
        · exact Or.inl (Or.inr h)
      obtain ⟨w, hwX, hw1, hw2⟩ := hX (U ∪ F) (V ∩ O) (hU.union hF) (hV.inter hO) h1
        ⟨p, hp, Or.inl hpU⟩ ⟨z, hzX, hzV, hzO⟩
      rcases hw1 with h | h
      · exact ⟨w, ⟨hwX, Or.inl hw2.2⟩, h, hw2.1⟩
      · exact absurd h (hd w hw2.2)
    · rw [Set.mem_singleton_iff] at hzp
      rw [hzp] at hzV
      exact ⟨p, ⟨hp, Or.inr rfl⟩, hpU, hzV⟩
  intro U V hU hV hsub hnU hnV
  rcases hsub ⟨hp, Or.inr rfl⟩ with h | h
  · exact key U V hU hV hsub h hnV
  · have h2 := key V U hV hU (by rw [Set.union_comm V U]; exact hsub) h hnU
    rwa [Set.inter_comm V U] at h2

lemma cantor_dens_aux : ∀ n : ℕ, ∀ y ∈ cantorSet, ∃ a, a ∉ cantorSet ∧ |a - y| ≤ (1/2) / 3^n := by
  intro n
  induction n with
  | zero =>
    intro y hy
    refine ⟨1/2, ?_, ?_⟩
    · intro h
      rw [cantorSet_eq_union_halves] at h
      rcases h with ⟨z, hz, hz'⟩ | ⟨z, hz, hz'⟩
      · have h0 := cantorSet_subset_unitInterval hz
        have h1 : z / 3 = 1 / 2 := hz'
        linarith [h0.2]
      · have h0 := cantorSet_subset_unitInterval hz
        have h1 : (2 + z) / 3 = 1 / 2 := hz'
        linarith [h0.1]
    · have h0 := cantorSet_subset_unitInterval hy
      rw [abs_le]
      constructor <;> norm_num <;> linarith [h0.1, h0.2]
  | succ n ih =>
    intro y hy
    have h3 : (1:ℝ) ≤ 3^n := one_le_pow₀ (by norm_num)
    have hb : (1/2:ℝ)/3^n ≤ 1/2 := div_le_self (by norm_num) h3
    have e : (1/2:ℝ)/3^(n+1) = (1/2)/3^n/3 := by rw [pow_succ]; field_simp
    have hy' := hy
    rw [cantorSet_eq_union_halves] at hy'
    rcases hy' with ⟨z, hz, hzy⟩ | ⟨z, hz, hzy⟩
    · have hzy' : z / 3 = y := hzy
      have h0 := cantorSet_subset_unitInterval hz
      obtain ⟨a, ha, hab⟩ := ih z hz
      rw [abs_le] at hab
      refine ⟨a / 3, ?_, ?_⟩
      · intro h
        rw [cantorSet_eq_union_halves] at h
        rcases h with ⟨w, hw, hw'⟩ | ⟨w, hw, hw'⟩
        · have h1 : w / 3 = a / 3 := hw'
          have h2 : w = a := by linarith
          exact ha (h2 ▸ hw)
        · have h1 : (2 + w) / 3 = a / 3 := hw'
          have hw0 := cantorSet_subset_unitInterval hw
          linarith [hw0.1, h0.2, hab.2]
      · rw [abs_le, e, ← hzy']
        constructor <;> linarith [hab.1, hab.2]
    · have hzy' : (2 + z) / 3 = y := hzy
      have h0 := cantorSet_subset_unitInterval hz
      obtain ⟨a, ha, hab⟩ := ih z hz
      rw [abs_le] at hab
      refine ⟨(2 + a) / 3, ?_, ?_⟩
      · intro h
        rw [cantorSet_eq_union_halves] at h
        rcases h with ⟨w, hw, hw'⟩ | ⟨w, hw, hw'⟩
        · have h1 : w / 3 = (2 + a) / 3 := hw'
          have hw0 := cantorSet_subset_unitInterval hw
          linarith [hw0.2, h0.1, hab.1]
        · have h1 : (2 + w) / 3 = (2 + a) / 3 := hw'
          have h2 : w = a := by linarith
          exact ha (h2 ▸ hw)
      · rw [abs_le, e, ← hzy']
        constructor <;> linarith [hab.1, hab.2]

lemma cantor_dens (u v : ℝ) (huv : u < v) : ∃ a, a ∉ cantorSet ∧ u < a ∧ a < v := by
  by_cases hm : (u + v) / 2 ∈ cantorSet
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < v - u by linarith)
      (show (1/3:ℝ) < 1 by norm_num)
    obtain ⟨a, ha, hab⟩ := cantor_dens_aux n _ hm
    have e : (1/2:ℝ)/3^n = (1/2) * (1/3)^n := by rw [one_div_pow]; ring
    rw [e, abs_le] at hab
    exact ⟨a, ha, by linarith [hab.1], by linarith [hab.2]⟩
  · exact ⟨(u + v) / 2, hm, by linarith, by linarith⟩

lemma cantor_flip : ∀ n : ℕ, ∀ c ∈ cantorSet, ∃ y ∈ cantorSet, |y - c| = 2 / 3^(n+1) := by
  intro n
  induction n with
  | zero =>
    intro c hc
    have hc' := hc
    rw [cantorSet_eq_union_halves] at hc'
    rcases hc' with ⟨z, hz, hzc⟩ | ⟨z, hz, hzc⟩
    · have hzc' : z / 3 = c := hzc
      refine ⟨(2 + z) / 3, ?_, ?_⟩
      · rw [cantorSet_eq_union_halves]; exact Or.inr ⟨z, hz, rfl⟩
      · rw [← hzc']
        have e : (2 + z) / 3 - z / 3 = 2 / 3 := by ring
        rw [e]; norm_num
    · have hzc' : (2 + z) / 3 = c := hzc
      refine ⟨z / 3, ?_, ?_⟩
      · rw [cantorSet_eq_union_halves]; exact Or.inl ⟨z, hz, rfl⟩
      · rw [← hzc']
        have e : z / 3 - (2 + z) / 3 = -(2 / 3) := by ring
        rw [e, abs_neg]; norm_num
  | succ n ih =>
    intro c hc
    have e3 : (2:ℝ) / 3^(n+1+1) = 2 / 3^(n+1) / 3 := by rw [pow_succ 3 (n+1)]; field_simp
    have hc' := hc
    rw [cantorSet_eq_union_halves] at hc'
    rcases hc' with ⟨z, hz, hzc⟩ | ⟨z, hz, hzc⟩
    · have hzc' : z / 3 = c := hzc
      obtain ⟨y, hy, hyz⟩ := ih z hz
      refine ⟨y / 3, ?_, ?_⟩
      · rw [cantorSet_eq_union_halves]; exact Or.inl ⟨y, hy, rfl⟩
      · rw [← hzc']
        have e : y / 3 - z / 3 = (y - z) / 3 := by ring
        rw [e, abs_div, hyz, e3]; norm_num
    · have hzc' : (2 + z) / 3 = c := hzc
      obtain ⟨y, hy, hyz⟩ := ih z hz
      refine ⟨(2 + y) / 3, ?_, ?_⟩
      · rw [cantorSet_eq_union_halves]; exact Or.inr ⟨y, hy, rfl⟩
      · rw [← hzc']
        have e : (2 + y) / 3 - (2 + z) / 3 = (y - z) / 3 := by ring
        rw [e, abs_div, hyz, e3]; norm_num

lemma ann (r : ℝ) (i j : ℕ) (hij : i < j) (h1 : 3/2 < r * 3^i) (h2 : r * 3^j < 9/2) : False := by
  have h3 : (3:ℝ)^(i+1) ≤ 3^j := pow_le_pow_right₀ (by norm_num) hij
  have hi : (0:ℝ) < 3^i := by positivity
  have hr : 0 < r := by
    by_contra h
    have := mul_nonneg (neg_nonneg.2 (not_lt.1 h)) hi.le
    linarith
  have h4 : r * 3^(i+1) ≤ r * 3^j := mul_le_mul_of_nonneg_left h3 hr.le
  rw [pow_succ] at h4
  nlinarith

noncomputable def tau : CantorFan → ℝ :=
  Quotient.lift (fun p : CantorCylinder => (p.2 : ℝ)) (by
    intro a b h
    have h' : a = b ∨ (AtApex a ∧ AtApex b) := h
    rcases h' with h' | ⟨ha, hb⟩
    · rw [h']
    · show (a.2 : ℝ) = (b.2 : ℝ)
      rw [show (a.2 : ℝ) = 1 from ha, show (b.2 : ℝ) = 1 from hb])

noncomputable def mu : CantorFan → ℝ :=
  Quotient.lift (fun p : CantorCylinder => (1 - (p.2 : ℝ)) * (p.1 : ℝ)) (by
    intro a b h
    have h' : a = b ∨ (AtApex a ∧ AtApex b) := h
    rcases h' with h' | ⟨ha, hb⟩
    · rw [h']
    · show (1 - (a.2 : ℝ)) * (a.1 : ℝ) = (1 - (b.2 : ℝ)) * (b.1 : ℝ)
      rw [show (a.2 : ℝ) = 1 from ha, show (b.2 : ℝ) = 1 from hb]; ring)

lemma tau_cont : Continuous tau :=
  Continuous.quotient_lift (continuous_subtype_val.comp continuous_snd) _

lemma mu_cont : Continuous mu :=
  Continuous.quotient_lift ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
    (continuous_subtype_val.comp continuous_fst)) _

lemma tau_mk (z : CantorCylinder) : tau (Quotient.mk collapseApex z) = (z.2 : ℝ) := rfl

lemma mu_mk (z : CantorCylinder) :
    mu (Quotient.mk collapseApex z) = (1 - (z.2 : ℝ)) * (z.1 : ℝ) := rfl

noncomputable def apex : CantorFan :=
  Quotient.mk collapseApex (⟨0, zero_mem_cantorSet⟩, ⟨1, ⟨zero_le_one, le_refl 1⟩⟩)

lemma tau_apex : tau apex = 1 := rfl

lemma eq_apex (z : CantorCylinder) (h : (z.2 : ℝ) = 1) : Quotient.mk collapseApex z = apex :=
  Quotient.sound (Or.inr ⟨h, rfl⟩)

def O (a b : ℝ) : Set CantorFan :=
  {q | tau q < 1 ∧ a * (1 - tau q) < mu q ∧ mu q < b * (1 - tau q)}

def Fc (a b : ℝ) : Set CantorFan :=
  {q | mu q < a * (1 - tau q) ∨ b * (1 - tau q) < mu q}

lemma isOpen_O (a b : ℝ) : IsOpen (O a b) :=
  (isOpen_lt tau_cont continuous_const).inter
    ((isOpen_lt (continuous_const.mul (continuous_const.sub tau_cont)) mu_cont).inter
      (isOpen_lt mu_cont (continuous_const.mul (continuous_const.sub tau_cont))))

lemma isOpen_Fc (a b : ℝ) : IsOpen (Fc a b) :=
  (isOpen_lt mu_cont (continuous_const.mul (continuous_const.sub tau_cont))).union
    (isOpen_lt (continuous_const.mul (continuous_const.sub tau_cont)) mu_cont)

lemma hd (a b : ℝ) : ∀ q, q ∈ O a b → q ∉ Fc a b := by
  rintro q ⟨h1, h2, h3⟩ (h | h) <;> linarith

lemma hc {a b : ℝ} (ha : a ∉ cantorSet) (hb : b ∉ cantorSet) :
    ∀ q, q ∈ O a b ∨ q = apex ∨ q ∈ Fc a b := by
  intro q
  obtain ⟨z, rfl⟩ := Quotient.exists_rep q
  by_cases ht : (z.2 : ℝ) = 1
  · exact Or.inr (Or.inl (eq_apex z ht))
  · have ht1 : (z.2 : ℝ) < 1 := lt_of_le_of_ne z.2.2.2 ht
    have hzC : (z.1 : ℝ) ∈ cantorSet := z.1.2
    have hza : (z.1 : ℝ) ≠ a := fun h => ha (h ▸ hzC)
    have hzb : (z.1 : ℝ) ≠ b := fun h => hb (h ▸ hzC)
    simp only [O, Fc, Set.mem_ofPred_eq, tau_mk, mu_mk]
    rcases lt_or_gt_of_ne hza with h | h
    · right; right; left; nlinarith
    · rcases lt_or_gt_of_ne hzb with h' | h'
      · left; refine ⟨ht1, ?_, ?_⟩ <;> nlinarith
      · right; right; right; nlinarith

def G (H : Set ℝ) : Set CantorFan :=
  {q | ∃ a b, a ∉ cantorSet ∧ b ∉ cantorSet ∧ Ioo a b ⊆ H ∧ q ∈ O a b}

lemma isOpen_G (H : Set ℝ) : IsOpen (G H) := by
  rw [isOpen_iff_mem_nhds]
  rintro q ⟨a, b, ha, hb, hH, hq⟩
  exact Filter.mem_of_superset ((isOpen_O a b).mem_nhds hq) (fun w hw => ⟨a, b, ha, hb, hH, hw⟩)

def Sfam (X : Set CantorFan) (H : Set ℝ) : Set (Set CantorFan) :=
  {T | T = {apex} ∨ ∃ a b, a ∉ cantorSet ∧ b ∉ cantorSet ∧ Ioo a b ⊆ H ∧
    T = X ∩ (O a b ∪ {apex})}

lemma S_preconn {X : Set CantorFan} (hX : IsPreconnected X) (hp : apex ∈ X) (H : Set ℝ) :
    IsPreconnected (⋃₀ Sfam X H) := by
  refine isPreconnected_sUnion apex _ ?_ ?_
  · rintro T (rfl | ⟨a, b, ha, hb, hH, rfl⟩)
    · exact Set.mem_singleton _
    · exact ⟨hp, Or.inr rfl⟩
  · rintro T (rfl | ⟨a, b, ha, hb, hH, rfl⟩)
    · exact isPreconnected_singleton
    · exact lemA hX hp (isOpen_O a b) (isOpen_Fc a b) (hd a b) (hc ha hb)

lemma mem_closure_G (H : Set ℝ) (c : Subtype (fun x : ℝ => x ∈ cantorSet))
    (t : Set.Icc (0 : ℝ) 1) (ht : (t : ℝ) < 1) (k : ℕ → ℕ) (hk : ∀ n, n + 1 ≤ k n)
    (hH : ∀ n, ∀ z : ℝ, 3/2 < |z - (c : ℝ)| * 3^(k n) → |z - (c : ℝ)| * 3^(k n) < 9/2 → z ∈ H) :
    Quotient.mk collapseApex (c, t) ∈ closure (G H) := by
  have hy : ∀ n, ∃ y ∈ cantorSet, |y - (c : ℝ)| = 2 / 3^(k n) := by
    intro n
    obtain ⟨y, hy, hyc⟩ := cantor_flip (k n - 1) c c.2
    refine ⟨y, hy, ?_⟩
    rw [hyc, Nat.sub_add_cancel (by have := hk n; omega)]
  choose y hyC hyd using hy
  have hcont : Continuous (fun u : Subtype (fun x : ℝ => x ∈ cantorSet) =>
      Quotient.mk collapseApex (u, t)) :=
    (continuous_quotient_mk' (s := collapseApex)).comp
      (Continuous.prodMk continuous_id continuous_const)
  have htend : Tendsto (fun n => (⟨y n, hyC n⟩ : Subtype (fun x : ℝ => x ∈ cantorSet)))
      atTop (𝓝 c) := by
    rw [tendsto_subtype_rng]
    show Tendsto y atTop (𝓝 (c : ℝ))
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq, hyd]
    have hg : Tendsto (fun n : ℕ => 2 * (1/3 : ℝ)^n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/3 by norm_num)
        (show (1/3:ℝ) < 1 by norm_num)).const_mul 2
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hg
    have h3 : (3:ℝ)^n ≤ 3^(k n) := pow_le_pow_right₀ (by norm_num) (by have := hk n; omega)
    rw [one_div_pow, mul_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h3
  refine mem_closure_of_tendsto ((hcont.tendsto c).comp htend) (Eventually.of_forall fun n => ?_)
  show Quotient.mk collapseApex ((⟨y n, hyC n⟩ : Subtype (fun x : ℝ => x ∈ cantorSet)), t) ∈ G H
  have hpos : (0:ℝ) < (1/2) / 3^(k n) := by positivity
  have h3 : (0:ℝ) < 3^(k n) := by positivity
  obtain ⟨a, haC, ha1, ha2⟩ := cantor_dens (y n - (1/2) / 3^(k n)) (y n) (by linarith)
  obtain ⟨b, hbC, hb1, hb2⟩ := cantor_dens (y n) (y n + (1/2) / 3^(k n)) (by linarith)
  have h1 : |y n - (c : ℝ)| * 3^(k n) = 2 := by rw [hyd n]; field_simp
  refine ⟨a, b, haC, hbC, ?_, ?_⟩
  · intro z hz
    have hzy : |z - y n| < (1/2) / 3^(k n) := by
      rw [abs_lt]; constructor <;> linarith [hz.1, hz.2]
    have h2 : |z - y n| * 3^(k n) < 1/2 := by rwa [lt_div_iff₀ h3] at hzy
    apply hH n z
    · have h4 : |y n - (c : ℝ)| ≤ |y n - z| + |z - (c : ℝ)| := abs_sub_le _ _ _
      rw [abs_sub_comm (y n) z] at h4
      nlinarith [mul_le_mul_of_nonneg_right h4 h3.le]
    · have h4 : |z - (c : ℝ)| ≤ |z - y n| + |y n - (c : ℝ)| := abs_sub_le _ _ _
      nlinarith [mul_le_mul_of_nonneg_right h4 h3.le]
  · simp only [O, Set.mem_ofPred_eq, tau_mk, mu_mk]
    refine ⟨ht, ?_, ?_⟩ <;> nlinarith

lemma A_conn {X : Set CantorFan} (hX : IsPreconnected X) (hp : apex ∈ X) (hdense : Dense X)
    (H : Set ℝ) (x : CantorFan) (hxX : x ∈ X) (hx : x ∈ closure (G H)) :
    IsConnected (⋃₀ Sfam X H ∪ {x}) ∧ ⋃₀ Sfam X H ∪ {x} ⊆ X := by
  refine ⟨⟨⟨x, Or.inr rfl⟩, (S_preconn hX hp H).subset_closure Set.subset_union_left ?_⟩, ?_⟩
  · rintro w (hw | hw)
    · exact subset_closure hw
    · rw [Set.mem_singleton_iff] at hw
      rw [hw]
      have h1 : G H ⊆ closure (G H ∩ X) := hdense.open_subset_closure_inter (isOpen_G H)
      have h2 : closure (G H) ⊆ closure (G H ∩ X) := closure_minimal h1 isClosed_closure
      have h3 : G H ∩ X ⊆ ⋃₀ Sfam X H := by
        rintro q ⟨⟨a, b, ha, hb, hH, hq⟩, hqX⟩
        exact ⟨X ∩ (O a b ∪ {apex}), Or.inr ⟨a, b, ha, hb, hH, rfl⟩, hqX, Or.inl hq⟩
      exact closure_mono h3 (h2 hx)
  · rintro w (⟨T, hT, hwT⟩ | hw)
    · rcases hT with rfl | ⟨a, b, ha, hb, hH, rfl⟩
      · rw [Set.mem_singleton_iff] at hwT; rw [hwT]; exact hp
      · exact hwT.1
    · rw [Set.mem_singleton_iff] at hw; rw [hw]; exact hxX

end OMA.Aux323527

open OMA.Aux323527 OMA.S_mo_323527 Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323527.main) := by
  rintro ⟨X, ⟨hne, hpre⟩, hdense, hinter⟩
  have hm1 : (-1:ℝ) ∉ cantorSet := fun h => by
    have := (cantorSet_subset_unitInterval h).1; linarith
  obtain ⟨b0, hb0, hb01, hb02⟩ := cantor_dens 0 (1/4) (by norm_num)
  have z0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
  have hp : apex ∈ X := by
    by_contra hp
    have hsub : X ⊆ O (-1) b0 ∪ Fc (-1) b0 := by
      intro q hq
      rcases hc hm1 hb0 q with h | h | h
      · exact Or.inl h
      · exact absurd (h ▸ hq) hp
      · exact Or.inr h
    have n1 : (X ∩ O (-1) b0).Nonempty := by
      rw [Set.inter_comm]
      refine hdense.inter_open_nonempty (O (-1) b0) (isOpen_O _ _)
        ⟨Quotient.mk collapseApex (⟨0, zero_mem_cantorSet⟩, ⟨0, z0⟩), ?_⟩
      simp only [O, Set.mem_ofPred_eq, tau_mk, mu_mk]
      norm_num
      linarith
    have n2 : (X ∩ Fc (-1) b0).Nonempty := by
      rw [Set.inter_comm]
      refine hdense.inter_open_nonempty (Fc (-1) b0) (isOpen_Fc _ _)
        ⟨Quotient.mk collapseApex (⟨1/4, quarter_mem_cantorSet⟩, ⟨0, z0⟩), ?_⟩
      simp only [Fc, Set.mem_ofPred_eq, tau_mk, mu_mk]
      right
      norm_num
      linarith
    obtain ⟨w, hwX, hwO, hwF⟩ := hpre _ _ (isOpen_O _ _) (isOpen_Fc _ _) hsub n1 n2
    exact hd _ _ w hwO hwF
  obtain ⟨x, hxt, hxX⟩ := hdense.inter_open_nonempty {q | tau q < 1}
    (isOpen_lt tau_cont continuous_const)
    ⟨Quotient.mk collapseApex (⟨0, zero_mem_cantorSet⟩, ⟨0, z0⟩), by
      show (0:ℝ) < 1
      norm_num⟩
  obtain ⟨⟨c, t⟩, rfl⟩ := Quotient.exists_rep x
  have ht : (t : ℝ) < 1 := hxt
  have hxe := mem_closure_G
    {z | ∃ n : ℕ, 3/2 < |z - (c : ℝ)| * 3^(2*n+2) ∧ |z - (c : ℝ)| * 3^(2*n+2) < 9/2}
    c t ht (fun n => 2*n+2) (fun n => by omega) (fun n z h1 h2 => ⟨n, h1, h2⟩)
  have hxo := mem_closure_G
    {z | ∃ n : ℕ, 3/2 < |z - (c : ℝ)| * 3^(2*n+1) ∧ |z - (c : ℝ)| * 3^(2*n+1) < 9/2}
    c t ht (fun n => 2*n+1) (fun n => by omega) (fun n z h1 h2 => ⟨n, h1, h2⟩)
  obtain ⟨hAc, hAX⟩ := A_conn hpre hp hdense _ _ hxX hxe
  obtain ⟨hBc, hBX⟩ := A_conn hpre hp hdense _ _ hxX hxo
  have hI := hinter _ _ hAX hBX hAc hBc
  have key : ∀ w, w ∈ ⋃₀ Sfam X
      {z | ∃ n : ℕ, 3/2 < |z - (c : ℝ)| * 3^(2*n+2) ∧ |z - (c : ℝ)| * 3^(2*n+2) < 9/2} →
      w ∈ ⋃₀ Sfam X
      {z | ∃ n : ℕ, 3/2 < |z - (c : ℝ)| * 3^(2*n+1) ∧ |z - (c : ℝ)| * 3^(2*n+1) < 9/2} →
      w = apex := by
    rintro w ⟨T, hT, hwT⟩ ⟨T', hT', hwT'⟩
    rcases hT with rfl | ⟨a, b, ha, hb, hH, rfl⟩
    · exact hwT
    rcases hT' with rfl | ⟨a', b', ha', hb', hH', rfl⟩
    · exact hwT'
    rcases hwT.2 with hO | hO
    swap
    · exact hO
    rcases hwT'.2 with hO' | hO'
    swap
    · exact hO'
    exfalso
    obtain ⟨h1, h2, h3⟩ := hO
    obtain ⟨_, h2', h3'⟩ := hO'
    have hpos : 0 < 1 - tau w := by linarith
    obtain ⟨n, hn1, hn2⟩ := hH (show mu w / (1 - tau w) ∈ Ioo a b from
      ⟨by rw [lt_div_iff₀ hpos]; exact h2, by rw [div_lt_iff₀ hpos]; exact h3⟩)
    obtain ⟨m, hm1, hm2⟩ := hH' (show mu w / (1 - tau w) ∈ Ioo a' b' from
      ⟨by rw [lt_div_iff₀ hpos]; exact h2', by rw [div_lt_iff₀ hpos]; exact h3'⟩)
    rcases lt_or_gt_of_ne (show 2*n+2 ≠ 2*m+1 by omega) with h | h
    · exact ann _ _ _ h hn1 hm2
    · exact ann _ _ _ h hm1 hn2
  have hsub : (⋃₀ Sfam X
      {z | ∃ n : ℕ, 3/2 < |z - (c : ℝ)| * 3^(2*n+2) ∧ |z - (c : ℝ)| * 3^(2*n+2) < 9/2} ∪
        {Quotient.mk collapseApex (c, t)}) ∩ (⋃₀ Sfam X
      {z | ∃ n : ℕ, 3/2 < |z - (c : ℝ)| * 3^(2*n+1) ∧ |z - (c : ℝ)| * 3^(2*n+1) < 9/2} ∪
        {Quotient.mk collapseApex (c, t)}) ⊆
      {q | (1 + (t:ℝ)) / 2 < tau q} ∪ {q | tau q < (1 + (t:ℝ)) / 2} := by
    rintro w ⟨hwA, hwB⟩
    rcases hwA with hwA | hwA
    · rcases hwB with hwB | hwB
      · left
        rw [key w hwA hwB]
        show (1 + (t:ℝ)) / 2 < tau apex
        rw [tau_apex]; linarith
      · right
        rw [Set.mem_singleton_iff] at hwB
        rw [hwB]
        show (t:ℝ) < (1 + (t:ℝ)) / 2
        linarith
    · right
      rw [Set.mem_singleton_iff] at hwA
      rw [hwA]
      show (t:ℝ) < (1 + (t:ℝ)) / 2
      linarith
  obtain ⟨w, _, hw1, hw2⟩ := hI _ _ (isOpen_lt continuous_const tau_cont)
    (isOpen_lt tau_cont continuous_const) hsub
    ⟨apex, ⟨Or.inl ⟨{apex}, Or.inl rfl, rfl⟩, Or.inl ⟨{apex}, Or.inl rfl, rfl⟩⟩, by
      show (1 + (t:ℝ)) / 2 < tau apex
      rw [tau_apex]; linarith⟩
    ⟨Quotient.mk collapseApex (c, t), ⟨Or.inr rfl, Or.inr rfl⟩, by
      show (t:ℝ) < (1 + (t:ℝ)) / 2
      linarith⟩
  have hw1' : (1 + (t:ℝ)) / 2 < tau w := hw1
  have hw2' : tau w < (1 + (t:ℝ)) / 2 := hw2
  linarith
