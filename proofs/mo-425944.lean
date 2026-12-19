import OMAStatements.S_mo_425944
import Mathlib
open Filter Topology
namespace OMA.Aux425944

abbrev Pl := EuclideanSpace ℝ (Fin 2)

structure Tri where
  P : Fin 3 → Pl
  lam : Fin 3 → (Pl →ᵃ[ℝ] ℝ)
  lamP : ∀ i j, lam i (P j) = if i = j then 1 else 0
  lsum : ∀ x, lam 0 x + lam 1 x + lam 2 x = 1
  recon : ∀ x, x = lam 0 x • P 0 + lam 1 x • P 1 + lam 2 x • P 2

namespace Tri
def body (t : Tri) : Set Pl := {x | ∀ k, 0 ≤ t.lam k x}
def ins (t : Tri) : Set Pl := {x | ∀ k, 0 < t.lam k x}
def lin (t : Tri) (k : Fin 3) : Pl →ₗ[ℝ] ℝ := (t.lam k).linear
def cone (t : Tri) (q : Pl) : Set Pl := {v | ∀ k, t.lam k q = 0 → 0 < t.lin k v}
def ccone (t : Tri) (q : Pl) : Set Pl := {v | ∀ k, t.lam k q = 0 → 0 ≤ t.lin k v}
def opn (t : Tri) (k : Fin 3) (q : Pl) : Prop := t.lam k q = 0 ∧ ∀ j, j ≠ k → 0 < t.lam j q
noncomputable def len (t : Tri) (k : Fin 3) : ℝ := dist (t.P (k+1)) (t.P (k+2))
noncomputable def cen (t : Tri) : Pl := (1/3:ℝ) • t.P 0 + (1/3:ℝ) • t.P 1 + (1/3:ℝ) • t.P 2

theorem lam_add (t : Tri) (k : Fin 3) (x v : Pl) : t.lam k (x + v) = t.lam k x + t.lin k v := by
  have := (t.lam k).map_vadd x v
  simp only [vadd_eq_add] at this
  rw [add_comm x v, this, add_comm]; rfl

theorem lin_sub (t : Tri) (k : Fin 3) (x y : Pl) : t.lin k (x - y) = t.lam k x - t.lam k y := by
  have := t.lam_add k y (x - y)
  rw [add_sub_cancel] at this; linarith

theorem lam_cont (t : Tri) (k : Fin 3) : Continuous (t.lam k) :=
  (t.lam k).continuous_of_finiteDimensional

theorem lin_cont (t : Tri) (k : Fin 3) : Continuous (t.lin k) :=
  (t.lin k).continuous_of_finiteDimensional

theorem lam_comb (t : Tri) (k : Fin 3) (x : Pl) (a : ℝ) (v : Pl) :
    t.lam k (x + a • v) = t.lam k x + a * t.lin k v := by
  rw [lam_add, map_smul, smul_eq_mul]

theorem ext_lam (t : Tri) {x y : Pl} (h : ∀ k, t.lam k x = t.lam k y) : x = y := by
  rw [t.recon x, t.recon y, h 0, h 1, h 2]

theorem ext_lin (t : Tri) {x y : Pl} (h : ∀ k, t.lin k x = t.lin k y) : x = y := by
  have : (0:Pl) + x = 0 + y := t.ext_lam fun k => by rw [lam_add, lam_add, h]
  simpa using this

theorem lam_cen (t : Tri) (k : Fin 3) : t.lam k t.cen = 1/3 := by
  have h : t.cen = t.P 0 + (1/3:ℝ) • (t.P 1 - t.P 0) + (1/3:ℝ) • (t.P 2 - t.P 0) := by
    unfold cen; module
  rw [h, lam_comb, lam_comb, lin_sub, lin_sub, lamP, lamP, lamP]
  have : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
  rcases this with rfl | rfl | rfl <;> norm_num [Fin.ext_iff]

theorem cen_cone (t : Tri) (q : Pl) : t.cen - q ∈ t.cone q := by
  intro k hk
  rw [lin_sub, lam_cen, hk]; norm_num

theorem lsum3 (t : Tri) (x : Pl) (k : Fin 3) : t.lam k x + t.lam (k+1) x + t.lam (k+2) x = 1 := by
  have := t.lsum x
  fin_cases k <;> simp <;> linarith

theorem three (k j : Fin 3) : j = k ∨ j = k+1 ∨ j = k+2 := by revert k j; decide

theorem ne1 : ∀ j : Fin 3, j + 1 ≠ j := by decide
theorem ne2 : ∀ j : Fin 3, j + 2 ≠ j := by decide
theorem ne3 : ∀ j : Fin 3, j + 1 ≠ j + 2 := by decide
theorem third : ∀ j k : Fin 3, ∃ m, m ≠ j ∧ m ≠ k := by decide

theorem eq_P (t : Tri) {q : Pl} {k : Fin 3} (h : ∀ j, j ≠ k → t.lam j q = 0) : q = t.P k := by
  apply t.ext_lam
  intro j
  rw [lamP]
  split_ifs with hj
  · subst hj
    have := t.lsum3 q j
    rw [h (j+1) (ne1 j), h (j+2) (ne2 j)] at this
    linarith
  · exact h j hj

theorem classify (t : Tri) {q : Pl} (hq : q ∈ t.body) :
    q ∈ t.ins ∨ (∃ k, t.opn k q) ∨ ∃ k, q = t.P k := by
  by_cases h : q ∈ t.ins
  · exact Or.inl h
  right
  have : ∃ k, t.lam k q = 0 := by
    by_contra hc; push Not at hc
    exact h fun k => lt_of_le_of_ne (hq k) (hc k).symm
  obtain ⟨k, hk⟩ := this
  by_cases h1 : t.lam (k+1) q = 0
  · right; refine ⟨k+2, t.eq_P fun j hj => ?_⟩
    rcases three k j with rfl | rfl | rfl
    · exact hk
    · exact h1
    · exact absurd rfl hj
  by_cases h2 : t.lam (k+2) q = 0
  · right; refine ⟨k+1, t.eq_P fun j hj => ?_⟩
    rcases three k j with rfl | rfl | rfl
    · exact hk
    · exact absurd rfl hj
    · exact h2
  left; refine ⟨k, hk, fun j hj => ?_⟩
  rcases three k j with rfl | rfl | rfl
  · exact absurd rfl hj
  · exact lt_of_le_of_ne (hq _) (Ne.symm h1)
  · exact lt_of_le_of_ne (hq _) (Ne.symm h2)

theorem P_body (t : Tri) (k : Fin 3) : t.P k ∈ t.body := by
  intro j; rw [lamP]; split_ifs <;> norm_num

theorem opn_body (t : Tri) {k : Fin 3} {q : Pl} (h : t.opn k q) : q ∈ t.body := by
  intro j
  by_cases hj : j = k
  · rw [hj, h.1]
  · exact (h.2 j hj).le

theorem opn_ne_P (t : Tri) {k m : Fin 3} {q : Pl} (h : t.opn k q) : q ≠ t.P m := by
  rintro rfl
  have h1 := h.1
  have h2 := h.2
  rw [lamP] at h1
  obtain ⟨j, hj1, hj2⟩ : ∃ j : Fin 3, j ≠ k ∧ j ≠ m := third k m
  have := h2 j hj1
  rw [lamP, if_neg hj2] at this
  exact lt_irrefl _ this

theorem opn_uniq (t : Tri) {k m : Fin 3} {q : Pl} (h : t.opn k q) (h' : t.opn m q) : k = m := by
  by_contra hne
  have := h'.2 k hne
  rw [h.1] at this; exact lt_irrefl _ this

theorem cone_ev (t : Tri) {q v : Pl} (hq : q ∈ t.body) (hv : v ∈ t.cone q) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), q + s • v ∈ t.ins := by
  have : ∀ k, ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < t.lam k (q + s • v) := by
    intro k
    rcases (hq k).eq_or_lt with h | h
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [lam_comb, ← h, zero_add]
      exact mul_pos hs (hv k h.symm)
    · have hc : Continuous fun s : ℝ => t.lam k (q + s • v) :=
        (t.lam_cont k).comp (by fun_prop)
      have : ∀ᶠ s in 𝓝 (0:ℝ), 0 < t.lam k (q + s • v) :=
        hc.continuousAt.eventually_mem (Ioi_mem_nhds (by simpa using h))
      exact this.filter_mono nhdsWithin_le_nhds
  exact (eventually_all.2 this)

theorem cone_perturb (t : Tri) {q v : Pl} (z : Pl) (hv : v ∈ t.cone q) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), v + s • z ∈ t.cone q := by
  have : ∀ k, ∀ᶠ s in 𝓝[>] (0:ℝ), t.lam k q = 0 → 0 < t.lin k (v + s • z) := by
    intro k
    by_cases h : t.lam k q = 0
    · have hc : Continuous fun s : ℝ => t.lin k (v + s • z) :=
        (t.lin_cont k).comp (by fun_prop)
      have : ∀ᶠ s in 𝓝 (0:ℝ), 0 < t.lin k (v + s • z) :=
        hc.continuousAt.eventually_mem (Ioi_mem_nhds (by simpa using hv k h))
      filter_upwards [this.filter_mono nhdsWithin_le_nhds] with s hs _ using hs
    · exact Eventually.of_forall fun s hs => absurd hs h
  exact eventually_all.2 this

theorem cone_opn (t : Tri) {q v : Pl} {k : Fin 3} (h : t.opn k q) : v ∈ t.cone q ↔ 0 < t.lin k v := by
  constructor
  · intro hv; exact hv k h.1
  · intro hv j hj
    by_cases hjk : j = k
    · rw [hjk]; exact hv
    · have := h.2 j hjk; rw [hj] at this; exact absurd this (lt_irrefl _)
end Tri

/-- a tiling by triangles -/
structure Til (ι : Type) where
  t : ι → Tri
  cover : ∀ x, ∃ i, x ∈ (t i).body
  locfin : ∀ R : ℝ, {i | ((t i).body ∩ Metric.closedBall 0 R).Nonempty}.Finite
  disj : ∀ i j, i ≠ j → Disjoint (t i).ins (t j).ins
  nolen : ∀ i j, i ≠ j → ∀ a b, (t i).len a ≠ (t j).len b

namespace Til
variable {ι : Type} (F : Til ι)

theorem cone_disj {i j : ι} (hij : i ≠ j) {q v : Pl} (hi : q ∈ (F.t i).body) (hj : q ∈ (F.t j).body)
    (h1 : v ∈ (F.t i).cone q) (h2 : v ∈ (F.t j).cone q) : False := by
  obtain ⟨s, hs1, hs2⟩ := (((F.t i).cone_ev hi h1).and ((F.t j).cone_ev hj h2)).exists
  exact Set.disjoint_left.1 (F.disj i j hij) hs1 hs2

theorem tiles_at (q : Pl) : {i | q ∈ (F.t i).body}.Finite :=
  (F.locfin ‖q‖).subset fun i hi => ⟨q, hi, by simp⟩

theorem cone_cover (q v : Pl) : ∃ i, q ∈ (F.t i).body ∧ v ∈ (F.t i).ccone q := by
  choose c hc using fun n : ℕ => F.cover (q + (1/((n:ℝ)+1)) • v)
  have hfin := F.locfin (‖q‖ + ‖v‖)
  have hmem : ∀ n, c n ∈ {i | ((F.t i).body ∩ Metric.closedBall 0 (‖q‖ + ‖v‖)).Nonempty} := by
    intro n
    refine ⟨_, hc n, ?_⟩
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    gcongr
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have : 1/((n:ℝ)+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    nlinarith [norm_nonneg v]
  have : ∃ i, ∃ᶠ n in atTop, c n = i := by
    by_contra hcon; push Not at hcon
    have h2 : ∀ᶠ n in atTop, ∀ i ∈ hfin.toFinset, c n ≠ i := by
      rw [Finset.eventually_all]
      intro i _; simpa using hcon i
    obtain ⟨n, hn⟩ := h2.exists
    exact hn (c n) (hfin.mem_toFinset.2 (hmem n)) rfl
  obtain ⟨i, hi⟩ := this
  have hlim : Tendsto (fun n : ℕ => q + (1/((n:ℝ)+1)) • v) atTop (𝓝 q) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v
    simpa using this.const_add q
  have hcl : IsClosed (F.t i).body := by
    have : (F.t i).body = ⋂ k, {x | 0 ≤ (F.t i).lam k x} := by ext; simp [Tri.body]
    rw [this]
    exact isClosed_iInter fun k => isClosed_le continuous_const ((F.t i).lam_cont k)
  have hfr : ∃ᶠ n : ℕ in atTop, q + (1/((n:ℝ)+1)) • v ∈ (F.t i).body :=
    hi.mono fun n hn => hn ▸ hc n
  refine ⟨i, hcl.mem_of_frequently_of_tendsto hfr hlim, ?_⟩
  obtain ⟨n, hn⟩ := hfr.exists
  intro k hk
  have := hn k
  rw [Tri.lam_comb, hk, zero_add] at this
  exact nonneg_of_mul_nonneg_right this (by positivity)

theorem dir_cover (q d w : Pl) : ∃ i, q ∈ (F.t i).body ∧ d ∈ (F.t i).ccone q ∧
    ∃ s : ℝ, 0 < s ∧ d + s • w ∈ (F.t i).ccone q := by
  choose c hc1 hc2 using fun n : ℕ => F.cone_cover q (d + (1/((n:ℝ)+1)) • w)
  have : ∃ i, ∃ᶠ n in atTop, c n = i := by
    by_contra hcon; push Not at hcon
    have h2 : ∀ᶠ n in atTop, ∀ i ∈ (F.tiles_at q).toFinset, c n ≠ i := by
      rw [Finset.eventually_all]
      intro i _; simpa using hcon i
    obtain ⟨n, hn⟩ := h2.exists
    exact hn (c n) ((F.tiles_at q).mem_toFinset.2 (hc1 n)) rfl
  obtain ⟨i, hi⟩ := this
  have hlim : Tendsto (fun n : ℕ => d + (1/((n:ℝ)+1)) • w) atTop (𝓝 d) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const w
    simpa using this.const_add d
  have hfr : ∃ᶠ n : ℕ in atTop, d + (1/((n:ℝ)+1)) • w ∈ (F.t i).ccone q :=
    hi.mono fun n hn => hn ▸ hc2 n
  obtain ⟨n0, hn0⟩ := hi.exists
  obtain ⟨n, hn⟩ := hfr.exists
  refine ⟨i, hn0 ▸ hc1 n0, ?_, _, by positivity, hn⟩
  intro k hk
  have hcl : IsClosed {x | 0 ≤ (F.t i).lin k x} := isClosed_le continuous_const ((F.t i).lin_cont k)
  exact hcl.mem_of_frequently_of_tendsto (hfr.mono fun n h => h k hk) hlim

/-- at a junction, all other tiles have a corner -/
theorem junc_corner {i j u : ι} {k m : Fin 3} {q : Pl} (hi : (F.t i).opn k q) (hj : q = (F.t j).P m)
    (hu : q ∈ (F.t u).body) (hui : u ≠ i) : ∃ a, q = (F.t u).P a := by
  have hib := (F.t i).opn_body hi
  rcases (F.t u).classify hu with h | ⟨a, h⟩ | h
  · exfalso
    refine F.cone_disj hui hu hib (v := (F.t i).cen - q) ?_ ((F.t i).cen_cone q)
    intro k hk; have := h k; rw [hk] at this; exact absurd this (lt_irrefl _)
  · exfalso
    have hjb : q ∈ (F.t j).body := hj ▸ (F.t j).P_body m
    have hji : j ≠ i := by rintro rfl; exact (F.t j).opn_ne_P hi hj
    have hju : j ≠ u := by rintro rfl; exact (F.t j).opn_ne_P h hj
    set w := (F.t j).cen - q
    have hw := (F.t j).cen_cone q
    have aux : ∀ (u : ι) (a : Fin 3), (F.t u).opn a q → j ≠ u → (F.t u).lin a w < 0 := by
      intro u a h hju
      obtain ⟨s, hs, hs0⟩ := (((F.t j).cone_perturb ((F.t u).cen - q) hw).and
        self_mem_nhdsWithin).exists
      have h1 : ¬ 0 < (F.t u).lin a (w + s • ((F.t u).cen - q)) := fun hp =>
        F.cone_disj hju hjb ((F.t u).opn_body h) hs (((F.t u).cone_opn h).2 hp)
      have h2 := (F.t u).cen_cone q a h.1
      rw [map_add, map_smul, smul_eq_mul] at h1
      have : 0 < s * (F.t u).lin a ((F.t u).cen - q) := mul_pos hs0 h2
      linarith
    have h1 := aux i k hi hji
    have h2 := aux u a h hju
    refine F.cone_disj hui hu hib (v := -w) (((F.t u).cone_opn h).2 ?_) (((F.t i).cone_opn hi).2 ?_)
    · rw [map_neg]; linarith
    · rw [map_neg]; linarith
  · exact h

/-- two open sides at the same point are collinear -/
theorem collinear {i u : ι} {k a : Fin 3} {q d : Pl} (hiu : i ≠ u) (hi : (F.t i).opn k q)
    (hu : (F.t u).opn a q) (hd : (F.t i).lin k d = 0) : (F.t u).lin a d = 0 := by
  have key : ∀ d, (F.t i).lin k d = 0 → ¬ 0 < (F.t u).lin a d := by
    intro d hd hp
    obtain ⟨s, hs, hs0⟩ := (((F.t u).cone_perturb ((F.t i).cen - q) (((F.t u).cone_opn hu).2 hp)).and
        self_mem_nhdsWithin).exists
    refine F.cone_disj hiu ((F.t i).opn_body hi) ((F.t u).opn_body hu) (((F.t i).cone_opn hi).2 ?_) hs
    rw [map_add, map_smul, hd, zero_add]
    exact mul_pos hs0 ((F.t i).cen_cone q k hi.1)
  have h1 := key d hd
  have h2 := key (-d) (by rw [map_neg, hd, neg_zero])
  rw [map_neg] at h2
  linarith

end Til
end OMA.Aux425944

namespace OMA.Aux425944
open Filter Topology
namespace Tri

theorem linsum (t : Tri) (v : Pl) (k : Fin 3) : t.lin k v + t.lin (k+1) v + t.lin (k+2) v = 0 := by
  have h1 := t.lsum3 (0 + v) k
  have h2 := t.lsum3 0 k
  simp only [lam_add] at h1
  linarith

theorem linsum' (t : Tri) (v : Pl) {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    t.lin a v + t.lin b v + t.lin c v = 0 := by
  have h := t.linsum v a
  rcases three a b with rfl | rfl | rfl
  · exact absurd rfl hab
  · rcases three a c with rfl | rfl | rfl
    · exact absurd rfl hac
    · exact absurd rfl hbc
    · exact h
  · rcases three a c with rfl | rfl | rfl
    · exact absurd rfl hac
    · linarith
    · exact absurd rfl hbc

theorem lsum' (t : Tri) (v : Pl) {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    t.lam a v + t.lam b v + t.lam c v = 1 := by
  have h := t.linsum' (v - t.P a) hab hac hbc
  simp only [lin_sub, lamP, if_true, if_neg hab.symm, if_neg hac.symm] at h
  linarith

theorem all3 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → ∀ l, l = a ∨ l = b ∨ l = c := by decide

theorem P_inj (t : Tri) {a b : Fin 3} (h : t.P a = t.P b) : a = b := by
  by_contra hne
  have h1 := t.lamP a a
  rw [h, t.lamP, if_neg hne] at h1
  simp at h1

theorem len_eq (t : Tri) {m c c' : Fin 3} (h1 : c ≠ m) (h2 : c' ≠ m) (h3 : c ≠ c') :
    t.len m = dist (t.P c) (t.P c') := by
  unfold len
  rcases three m c with rfl | rfl | rfl
  · exact absurd rfl h1
  · rcases three m c' with rfl | rfl | rfl
    · exact absurd rfl h2
    · exact absurd rfl h3
    · rfl
  · rcases three m c' with rfl | rfl | rfl
    · exact absurd rfl h2
    · rw [dist_comm]
    · exact absurd rfl h3

theorem lin_ev (t : Tri) {e : Fin 3} {d : Pl} (z : Pl) (h : 0 < t.lin e d) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < t.lin e (d + s • z) := by
  have hc : Continuous fun s : ℝ => t.lin e (d + s • z) := (t.lin_cont e).comp (by fun_prop)
  have : ∀ᶠ s in 𝓝 (0:ℝ), 0 < t.lin e (d + s • z) :=
    hc.continuousAt.eventually_mem (Ioi_mem_nhds (by simpa using h))
  exact this.filter_mono nhdsWithin_le_nhds

theorem kerdim (t : Tri) {k : Fin 3} {d y : Pl} (hd : t.lin k d = 0) (hd0 : d ≠ 0) (hy : t.lin k y = 0) :
    ∃ c : ℝ, y = c • d := by
  have h1 := t.linsum d k
  have h2 := t.linsum y k
  have hne : t.lin (k+1) d ≠ 0 := by
    intro h
    apply hd0
    apply t.ext_lin
    intro j
    rw [map_zero]
    rcases three k j with rfl | rfl | rfl
    · exact hd
    · exact h
    · linarith
  refine ⟨t.lin (k+1) y / t.lin (k+1) d, t.ext_lin fun j => ?_⟩
  rw [map_smul, smul_eq_mul]
  rcases three k j with rfl | rfl | rfl
  · rw [hd, hy, mul_zero]
  · field_simp
  · have e1 : t.lin (k+2) y = - t.lin (k+1) y := by linarith
    have e2 : t.lin (k+2) d = - t.lin (k+1) d := by linarith
    rw [e1, e2]; field_simp

/-- side `s` of `t` starts at `q` in direction `d` -/
def Dir (t : Tri) (s : Fin 3) (q d : Pl) : Prop :=
  ∃ m e, m ≠ e ∧ s ≠ m ∧ s ≠ e ∧ q = t.P m ∧ ∃ τ : ℝ, 0 < τ ∧ t.P e - q = τ • d

theorem Dir.out {t : Tri} {s : Fin 3} {q d : Pl} (h : t.Dir s q d) :
    ∃ m e, m ≠ e ∧ s ≠ m ∧ s ≠ e ∧ q = t.P m ∧ t.lin s d = 0 ∧ 0 < t.lin e d := by
  obtain ⟨m, e, h1, h2, h3, rfl, τ, hτ, h⟩ := h
  refine ⟨m, e, h1, h2, h3, rfl, ?_, ?_⟩
  · have := congrArg (t.lin s) h
    rw [lin_sub, lamP, lamP, if_neg h2, if_neg h3, map_smul, smul_eq_mul] at this
    have h0 : τ * t.lin s d = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hτ.ne'
    · exact h
  · have := congrArg (t.lin e) h
    rw [lin_sub, lamP, lamP, if_pos rfl, if_neg h1.symm, map_smul, smul_eq_mul] at this
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos hτ.le (not_lt.1 hc)
    linarith

theorem toward (t : Tri) {m j : Fin 3} {q y : Pl} (hq : t.opn m q) (hy : t.lam m y = 0) (hj : j ≠ m)
    (hlt : t.lam j q < t.lam j y) : ∃ σ : ℝ, 0 < σ ∧ y - q = σ • (t.P j - q) := by
  obtain ⟨c, hc1, hc2⟩ := third j m
  have hs := t.lsum' q hj hc1.symm hc2.symm
  have hsy := t.lsum' y hj hc1.symm hc2.symm
  have hcpos := hq.2 c hc2
  have hm := hq.1
  have hpos : 0 < 1 - t.lam j q := by linarith
  refine ⟨(t.lam j y - t.lam j q) / (1 - t.lam j q), div_pos (by linarith) hpos, t.ext_lin fun l => ?_⟩
  rw [map_smul, smul_eq_mul, lin_sub, lin_sub, lamP]
  rcases all3 j m c hj hc1.symm hc2.symm l with rfl | rfl | rfl
  · rw [if_pos rfl]; field_simp
  · rw [if_neg hj.symm, hm, hy]; ring
  · rw [if_neg hc1]
    have e1 : t.lam l q = 1 - t.lam j q := by linarith
    have e2 : t.lam l y = 1 - t.lam j y := by linarith
    rw [e1, e2]; field_simp; ring

theorem opn_mid (t : Tri) (k : Fin 3) {a b : Fin 3} (ha : a ≠ k) (hb : b ≠ k) (hab : a ≠ b) :
    t.opn k (t.P a + (1/2:ℝ) • (t.P b - t.P a)) := by
  constructor
  · rw [lam_comb, lin_sub, lamP, lamP, if_neg ha.symm, if_neg hb.symm]; norm_num
  · intro j hj
    rw [lam_comb, lin_sub, lamP, lamP]
    rcases all3 a b k hab ha hb j with rfl | rfl | rfl
    · rw [if_pos rfl, if_neg hab]; norm_num
    · rw [if_pos rfl, if_neg hab.symm]; norm_num
    · exact absurd rfl hj

end Tri

namespace Til
variable {ι : Type} (F : Til ι)

theorem hside (i : ι) (k : Fin 3) (hno : ∀ u a, ¬ (F.t i).opn k ((F.t u).P a)) :
    ∃ u m, i ≠ u ∧ ∃ e e', e ≠ k ∧ e' ≠ k ∧ e ≠ e' ∧ (F.t u).opn m ((F.t i).P e) ∧
      (F.t u).lam m ((F.t i).P e') = 0 := by
  set m0 := (F.t i).P (k+1) + (1/2:ℝ) • ((F.t i).P (k+2) - (F.t i).P (k+1)) with hm0
  have ho : (F.t i).opn k m0 := (F.t i).opn_mid k (Tri.ne1 k) (Tri.ne2 k) (Tri.ne3 k)
  have hib := (F.t i).opn_body ho
  have hw := (F.t i).cen_cone m0
  obtain ⟨u, hu, hv⟩ := F.cone_cover m0 (-((F.t i).cen - m0))
  have hiu : i ≠ u := by
    rintro rfl
    have h1 := hv k ho.1
    have h2 := hw k ho.1
    rw [map_neg] at h1; linarith
  have hom : ∃ m, (F.t u).opn m m0 := by
    rcases (F.t u).classify hu with h | h | ⟨a, h⟩
    · exfalso
      refine F.cone_disj hiu hib hu hw ?_
      intro k hk; have := h k; rw [hk] at this; exact absurd this (lt_irrefl _)
    · exact h
    · exact absurd (h ▸ ho) (hno u a)
  obtain ⟨m, hm⟩ := hom
  have hlin : ∀ e, e ≠ k → (F.t u).lin m ((F.t i).P e - m0) = 0 := by
    intro e he
    apply F.collinear hiu ho hm
    rw [Tri.lin_sub, Tri.lamP, if_neg he.symm, ho.1, sub_zero]
  have hlam0 : ∀ e, e ≠ k → (F.t u).lam m ((F.t i).P e) = 0 := by
    intro e he
    have := hlin e he
    rw [Tri.lin_sub, hm.1] at this; linarith
  have hclip : ∀ e, e ≠ k → ∀ j, j ≠ m → 0 ≤ (F.t u).lam j ((F.t i).P e) := by
    intro e he j hj
    by_contra hneg
    push Not at hneg
    set x := (F.t i).P e
    have hα := hm.2 j hj
    set α := (F.t u).lam j m0
    set β := (F.t u).lam j x
    have hαβ : 0 < α - β := by linarith
    have hτ0 : 0 < α / (α - β) := div_pos hα hαβ
    have hτ1 : α / (α - β) < 1 := by rw [div_lt_one hαβ]; linarith
    obtain ⟨c, hc1, hc2⟩ := Tri.third j m
    have hy : m0 + (α / (α - β)) • (x - m0) = (F.t u).P c := by
      apply Tri.eq_P
      intro l hl
      rw [Tri.lam_comb]
      rcases Tri.all3 j m c hj hc1.symm hc2.symm l with rfl | rfl | rfl
      · rw [Tri.lin_sub]
        change α + α / (α - β) * (β - α) = 0
        field_simp; ring
      · rw [hlin e he, hm.1]; ring
      · exact absurd rfl hl
    apply hno u c
    rw [← hy]
    constructor
    · rw [Tri.lam_comb, Tri.lin_sub, Tri.lamP, if_neg he.symm, ho.1]; ring
    · intro l hl
      rw [Tri.lam_comb, Tri.lin_sub]
      have h1 := ho.2 l hl
      have h2 := (F.t i).P_body e l
      change 0 ≤ (F.t i).lam l x at h2
      nlinarith [mul_pos (sub_pos.2 hτ1) h1, mul_nonneg hτ0.le h2]
  have hcl : ∀ e, e ≠ k → (F.t u).opn m ((F.t i).P e) ∨ ∃ c, c ≠ m ∧ (F.t i).P e = (F.t u).P c := by
    intro e he
    have hb : (F.t i).P e ∈ (F.t u).body := by
      intro j
      by_cases hj : j = m
      · rw [hj, hlam0 e he]
      · exact hclip e he j hj
    rcases (F.t u).classify hb with h | ⟨a, h⟩ | ⟨c, h⟩
    · have := h m; rw [hlam0 e he] at this; exact absurd this (lt_irrefl _)
    · left
      have : a = m := by
        by_contra hne
        have := h.2 m (Ne.symm hne); rw [hlam0 e he] at this; exact absurd this (lt_irrefl _)
      exact this ▸ h
    · right
      refine ⟨c, ?_, h⟩
      rintro rfl
      have := hlam0 e he
      rw [h, Tri.lamP, if_pos rfl] at this; norm_num at this
  refine ⟨u, m, hiu, ?_⟩
  rcases hcl (k+1) (Tri.ne1 k) with h | ⟨c, hc, h⟩
  · exact ⟨k+1, k+2, Tri.ne1 k, Tri.ne2 k, Tri.ne3 k, h, hlam0 _ (Tri.ne2 k)⟩
  rcases hcl (k+2) (Tri.ne2 k) with h' | ⟨c', hc', h'⟩
  · exact ⟨k+2, k+1, Tri.ne2 k, Tri.ne1 k, (Tri.ne3 k).symm, h', hlam0 _ (Tri.ne1 k)⟩
  exfalso
  have hcc : c ≠ c' := by
    rintro rfl
    exact Tri.ne3 k ((F.t i).P_inj (h.trans h'.symm))
  apply F.nolen i u hiu k m
  rw [(F.t u).len_eq hc hc' hcc, ← h, ← h']; rfl

theorem exists_dir {i j : ι} {k m : Fin 3} {q d : Pl} (hi : (F.t i).opn k q) (hj : q = (F.t j).P m)
    (hd : (F.t i).lin k d = 0) (hd0 : d ≠ 0) : ∃ u s, u ≠ i ∧ (F.t u).Dir s q d := by
  have hib := (F.t i).opn_body hi
  have hw := (F.t i).cen_cone q
  obtain ⟨u, hu, hdu, s, hs, hds⟩ := F.dir_cover q d (-((F.t i).cen - q))
  have hui : u ≠ i := by
    rintro rfl
    have h1 := hds k hi.1
    have h2 := hw k hi.1
    rw [map_add, map_smul, map_neg, hd, smul_eq_mul] at h1
    nlinarith
  obtain ⟨a, ha⟩ := F.junc_corner hi hj hu hui
  have hact : ∀ l, l ≠ a → (F.t u).lam l q = 0 := by
    intro l hl; rw [ha, Tri.lamP, if_neg hl]
  have hna : (F.t u).lam a q = 1 := by rw [ha, Tri.lamP, if_pos rfl]
  have hex : ∃ l, l ≠ a ∧ (F.t u).lin l d = 0 := by
    by_contra hcon
    push Not at hcon
    have hdc : d ∈ (F.t u).cone q := by
      intro l hl
      have hla : l ≠ a := by rintro rfl; rw [hna] at hl; norm_num at hl
      exact lt_of_le_of_ne (hdu l hl) (hcon l hla).symm
    obtain ⟨s, hs, hs0⟩ := (((F.t u).cone_perturb ((F.t i).cen - q) hdc).and
        self_mem_nhdsWithin).exists
    refine F.cone_disj hui hu hib hs (((F.t i).cone_opn hi).2 ?_)
    rw [map_add, map_smul, hd, zero_add]
    exact mul_pos hs0 (hw k hi.1)
  obtain ⟨l, hl, hld⟩ := hex
  obtain ⟨c, hca, hcl⟩ := Tri.third a l
  have hsum := (F.t u).linsum' d hl.symm hca.symm hcl.symm
  have hc0 := hdu c (hact c hca)
  have hcpos : 0 < (F.t u).lin c d := by
    rcases hc0.eq_or_lt with h | h
    · exfalso
      apply hd0
      apply (F.t u).ext_lin
      intro x
      rw [map_zero]
      rcases Tri.all3 a l c hl.symm hca.symm hcl.symm x with rfl | rfl | rfl
      · linarith
      · exact hld
      · exact h.symm
    · exact h
  refine ⟨u, l, hui, a, c, hca.symm, hl, hcl.symm, ha, 1 / (F.t u).lin c d, by positivity, ?_⟩
  apply (F.t u).ext_lin
  intro x
  rw [Tri.lin_sub, map_smul, smul_eq_mul, Tri.lamP]
  rcases Tri.all3 a l c hl.symm hca.symm hcl.symm x with rfl | rfl | rfl
  · rw [if_neg hca.symm, hna]
    have : (F.t u).lin x d = - (F.t u).lin c d := by linarith
    rw [this]; field_simp; ring
  · rw [if_neg hcl.symm, hact x hl, hld]; ring
  · rw [if_pos rfl, hact x hca]; field_simp; ring

theorem dir_neg {i u : ι} {k s : Fin 3} {q d : Pl} (hi : (F.t i).opn k q) (hd : (F.t i).lin k d = 0)
    (hui : u ≠ i) (hu : (F.t u).Dir s q d) : (F.t u).lin s ((F.t i).cen - q) < 0 := by
  obtain ⟨m, e, h1, h2, h3, hq, hs0, hepos⟩ := hu.out
  have hub : q ∈ (F.t u).body := hq ▸ (F.t u).P_body m
  have hib := (F.t i).opn_body hi
  have hqs : (F.t u).lam s q = 0 := by rw [hq, Tri.lamP, if_neg h2]
  have hz := (F.t u).cen_cone q s hqs
  have hw := (F.t i).cen_cone q k hi.1
  set z := (F.t u).cen - q
  set w := (F.t i).cen - q
  have hd0 : d ≠ 0 := by rintro rfl; rw [map_zero] at hepos; exact lt_irrefl _ hepos
  have hkz : (F.t i).lin k z ≤ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨η, hη, hη0⟩ := (((F.t u).lin_ev z hepos).and self_mem_nhdsWithin).exists
    have hη0 : 0 < η := hη0
    refine F.cone_disj hui hub hib (v := d + η • z) ?_ (((F.t i).cone_opn hi).2 ?_)
    · intro l hl
      rcases Tri.all3 m e s h1 h2.symm h3.symm l with rfl | rfl | rfl
      · rw [hq, Tri.lamP, if_pos rfl] at hl; norm_num at hl
      · exact hη
      · rw [map_add, map_smul, hs0, zero_add]; exact mul_pos hη0 hz
    · rw [map_add, map_smul, hd, zero_add]; exact mul_pos hη0 hcon
  obtain ⟨c, hc⟩ := (F.t i).kerdim (k := k) (y := z - ((F.t i).lin k z / (F.t i).lin k w) • w) hd hd0 (by
    rw [map_sub, map_smul, smul_eq_mul]; field_simp; ring)
  have h := congrArg ((F.t u).lin s) hc
  rw [map_sub, map_smul, map_smul, hs0, smul_eq_mul, smul_eq_mul, mul_zero] at h
  by_contra hcon
  push Not at hcon
  have : (F.t i).lin k z / (F.t i).lin k w ≤ 0 := div_nonpos_of_nonpos_of_nonneg hkz hw.le
  nlinarith

theorem dir_uniq {i u u' : ι} {k s s' : Fin 3} {q d : Pl} (hi : (F.t i).opn k q)
    (hd : (F.t i).lin k d = 0) (hui : u ≠ i) (hui' : u' ≠ i)
    (hu : (F.t u).Dir s q d) (hu' : (F.t u').Dir s' q d) : u = u' ∧ s = s' := by
  have hn := F.dir_neg hi hd hui hu
  have hn' := F.dir_neg hi hd hui' hu'
  obtain ⟨m, e, h1, h2, h3, hq, hs0, hepos⟩ := hu.out
  obtain ⟨m', e', h1', h2', h3', hq', hs0', hepos'⟩ := hu'.out
  have huu : u = u' := by
    by_contra hne
    set w := (F.t i).cen - q
    obtain ⟨η, ⟨hη, hη'⟩, hη0⟩ := ((((F.t u).lin_ev (-w) hepos).and ((F.t u').lin_ev (-w) hepos')).and
      self_mem_nhdsWithin).exists
    have hη0 : 0 < η := hη0
    refine F.cone_disj hne (hq ▸ (F.t u).P_body m) (hq' ▸ (F.t u').P_body m') (v := d + η • (-w)) ?_ ?_
    · intro l hl
      rcases Tri.all3 m e s h1 h2.symm h3.symm l with rfl | rfl | rfl
      · rw [hq, Tri.lamP, if_pos rfl] at hl; norm_num at hl
      · exact hη
      · rw [map_add, map_smul, hs0, map_neg, smul_eq_mul]; nlinarith
    · intro l hl
      rcases Tri.all3 m' e' s' h1' h2'.symm h3'.symm l with rfl | rfl | rfl
      · rw [hq', Tri.lamP, if_pos rfl] at hl; norm_num at hl
      · exact hη'
      · rw [map_add, map_smul, hs0', map_neg, smul_eq_mul]; nlinarith
  subst huu
  refine ⟨rfl, ?_⟩
  have hmm : m = m' := (F.t u).P_inj (hq.symm.trans hq')
  subst hmm
  rcases Tri.all3 m e s h1 h2.symm h3.symm s' with rfl | rfl | rfl
  · exact absurd rfl h2'
  · rw [hs0'] at hepos; exact absurd hepos (lt_irrefl _)
  · rfl

def J : Set Pl := {q | ∃ i k j m, (F.t i).opn k q ∧ q = (F.t j).P m}

def JD (q : Pl) (x : Fin 3 → ι × Fin 3) : Prop :=
  (F.t (x 0).1).opn (x 0).2 q ∧ (x 1).1 ≠ (x 0).1 ∧ (x 2).1 ≠ (x 0).1 ∧
  (F.t (x 1).1).Dir (x 1).2 q ((F.t (x 0).1).P ((x 0).2 + 1) - q) ∧
  (F.t (x 2).1).Dir (x 2).2 q ((F.t (x 0).1).P ((x 0).2 + 2) - q)

theorem lin_side (t : Tri) {k e : Fin 3} {q : Pl} (hi : t.opn k q) (he : e ≠ k) :
    t.lin k (t.P e - q) = 0 := by
  rw [Tri.lin_sub, Tri.lamP, if_neg he.symm, hi.1, sub_zero]

theorem exists_JD {q : Pl} (hq : q ∈ F.J) : ∃ x, F.JD q x := by
  obtain ⟨i, k, j, m, hi, hj⟩ := hq
  obtain ⟨u, s, hu, hus⟩ := F.exists_dir hi hj (lin_side _ hi (Tri.ne1 k))
    (sub_ne_zero.2 ((F.t i).opn_ne_P hi).symm)
  obtain ⟨u', s', hu', hus'⟩ := F.exists_dir hi hj (lin_side _ hi (Tri.ne2 k))
    (sub_ne_zero.2 ((F.t i).opn_ne_P hi).symm)
  exact ⟨![(i,k),(u,s),(u',s')], hi, hu, hu', hus, hus'⟩

theorem JD0 {q : Pl} (hq : q ∈ F.J) {x} (hx : F.JD q x) {i k} (hi : (F.t i).opn k q) : x 0 = (i, k) := by
  obtain ⟨_, _, j, m, _, hj⟩ := hq
  have h1 : i = (x 0).1 := by
    by_contra hne
    obtain ⟨a, ha⟩ := F.junc_corner hx.1 hj ((F.t i).opn_body hi) hne
    exact (F.t i).opn_ne_P hi ha
  have h2 : k = (x 0).2 := by
    subst h1; exact (F.t _).opn_uniq hi hx.1
  rw [h1, h2]

theorem surj (i : ι) (k : Fin 3) : ∃ q ∈ F.J, q ∈ (F.t i).body ∧ ∃ c, ∀ x, F.JD q x → x c = (i, k) := by
  by_cases hno : ∀ u a, ¬ (F.t i).opn k ((F.t u).P a)
  · obtain ⟨u, m, hiu, e, e', he, he', hee, ho, hl⟩ := F.hside i k hno
    set q := (F.t i).P e
    have hqJ : q ∈ F.J := ⟨u, m, i, e, ho, rfl⟩
    refine ⟨q, hqJ, (F.t i).P_body e, ?_⟩
    have hne : (F.t u).lam (m+1) q ≠ (F.t u).lam (m+1) ((F.t i).P e') := by
      intro h
      apply hee
      apply (F.t i).P_inj
      apply (F.t u).ext_lam
      intro j
      have h1 := (F.t u).lsum3 q m
      have h2 := (F.t u).lsum3 ((F.t i).P e') m
      have h3 := ho.1
      change (F.t u).lam j q = _
      rcases Tri.three m j with rfl | rfl | rfl
      · rw [hl, h3]
      · exact h
      · linarith
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨σ, hσ, hy⟩ := (F.t u).toward ho hl (Tri.ne1 m) h
      refine ⟨1, fun x hx => ?_⟩
      have h0 := F.JD0 hqJ hx ho
      obtain ⟨a1, a2, a3, a4, a5⟩ := hx
      rw [h0] at a1 a2 a3 a4 a5
      have := F.dir_uniq a1 (lin_side _ a1 (Tri.ne1 _)) hiu a2 (s := k)
        ⟨e, e', hee, he.symm, he'.symm, rfl, σ, hσ, hy⟩ a4
      exact Prod.ext this.1.symm this.2.symm
    · have h1 := (F.t u).lsum3 q m
      have h2 := (F.t u).lsum3 ((F.t i).P e') m
      have h3 := ho.1
      obtain ⟨σ, hσ, hy⟩ := (F.t u).toward ho hl (Tri.ne2 m) (by linarith)
      refine ⟨2, fun x hx => ?_⟩
      have h0 := F.JD0 hqJ hx ho
      obtain ⟨a1, a2, a3, a4, a5⟩ := hx
      rw [h0] at a1 a2 a3 a4 a5
      have := F.dir_uniq a1 (lin_side _ a1 (Tri.ne2 _)) hiu a3 (s := k)
        ⟨e, e', hee, he.symm, he'.symm, rfl, σ, hσ, hy⟩ a5
      exact Prod.ext this.1.symm this.2.symm
  · push Not at hno
    obtain ⟨u, a, h⟩ := hno
    have hq : (F.t u).P a ∈ F.J := ⟨i, k, u, a, h, rfl⟩
    exact ⟨_, hq, (F.t i).opn_body h, 0, fun x hx => F.JD0 hq hx h⟩

theorem on_seg (t : Tri) {k e : Fin 3} {q : Pl} (h : t.opn k q) (he : e ≠ k) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    t.opn k (q + τ • (t.P e - q)) := by
  constructor
  · rw [Tri.lam_comb, lin_side t h he, h.1]; ring
  · intro j hj
    rw [Tri.lam_comb, Tri.lin_sub]
    have a1 := h.2 j hj
    have a2 := t.P_body e j
    nlinarith [mul_pos (sub_pos.2 h1) a1, mul_nonneg h0.le a2]

theorem tight {q : Pl} (hq : q ∈ F.J) {x} (hx : F.JD q x) {c e : Fin 3} (he : e ≠ (x 0).2)
    (hc : (F.t (x c).1).Dir (x c).2 q ((F.t (x 0).1).P e - q)) :
    (F.t (x c).1).len (x c).2 = dist q ((F.t (x 0).1).P e) ∨
    ∃ q' ∈ F.J, q' ≠ q ∧ q' ∈ (F.t (x c).1).body ∧ ∃ c, ∀ x', F.JD q' x' → x' 0 = x c := by
  obtain ⟨m, e', h1, h2, h3, h4, τ, hτ, h5⟩ := hc
  have hqe : q ≠ (F.t (x 0).1).P e := (F.t _).opn_ne_P hx.1
  rcases lt_trichotomy τ 1 with h | h | h
  · right
    have ho := on_seg _ hx.1 he hτ h
    rw [← h5, add_sub_cancel] at ho
    have hJ : (F.t (x c).1).P e' ∈ F.J := ⟨_, _, _, _, ho, rfl⟩
    refine ⟨_, hJ, ?_, (F.t _).P_body _, 0, fun x' hx' => F.JD0 hJ hx' ho⟩
    rw [h4]; intro hh; exact h1 ((F.t _).P_inj hh).symm
  · left
    rw [h, one_smul, sub_left_inj] at h5
    rw [(F.t (x c).1).len_eq h2.symm h3.symm h1, ← h4, h5]
  · right
    have hq' : (F.t (x 0).1).P e = (F.t (x c).1).P m + (1/τ) • ((F.t (x c).1).P e' - (F.t (x c).1).P m) := by
      rw [← h4, h5, smul_smul, one_div, inv_mul_cancel₀ hτ.ne', one_smul, add_sub_cancel]
    have ho : (F.t (x c).1).opn (x c).2 ((F.t (x 0).1).P e) := by
      have hτ1 : 1/τ < 1 := by rw [div_lt_one hτ]; exact h
      have hτ0 : 0 < 1/τ := by positivity
      rw [hq']
      constructor
      · rw [Tri.lam_comb, Tri.lin_sub, Tri.lamP, Tri.lamP, if_neg h2, if_neg h3]; ring
      · intro j hj
        rw [Tri.lam_comb, Tri.lin_sub, Tri.lamP, Tri.lamP]
        rcases Tri.all3 m e' _ h1 h2.symm h3.symm j with rfl | rfl | rfl
        · rw [if_pos rfl, if_neg h1]; linarith
        · rw [if_pos rfl, if_neg h1.symm]; linarith
        · exact absurd rfl hj
    have hJ : (F.t (x 0).1).P e ∈ F.J := ⟨_, _, _, _, ho, rfl⟩
    exact ⟨_, hJ, hqe.symm, (F.t _).opn_body ho, c, fun x' hx' => F.JD0 hJ hx' ho⟩

theorem good {q : Pl} (hq : q ∈ F.J) {x} (hx : F.JD q x) :
    (F.t (x 1).1).len (x 1).2 + (F.t (x 2).1).len (x 2).2 = (F.t (x 0).1).len (x 0).2 ∨
    ∃ q' ∈ F.J, q' ≠ q ∧ (∃ c, q' ∈ (F.t (x c).1).body) ∧ ∃ c, ∀ x', F.JD q' x' → x' 0 = x c := by
  rcases F.tight hq hx (c := 1) (Tri.ne1 _) hx.2.2.2.1 with h1 | ⟨q', a, b, c, d⟩
  swap
  · exact Or.inr ⟨q', a, b, ⟨1, c⟩, d⟩
  rcases F.tight hq hx (c := 2) (Tri.ne2 _) hx.2.2.2.2 with h2 | ⟨q', a, b, c, d⟩
  swap
  · exact Or.inr ⟨q', a, b, ⟨2, c⟩, d⟩
  left
  rw [h1, h2]
  have ho := hx.1
  set t := F.t (x 0).1
  set k := (x 0).2
  unfold Tri.len
  rw [dist_comm q]
  apply dist_add_dist_of_mem_segment
  have hs := t.lsum3 q k
  rw [ho.1] at hs
  refine ⟨t.lam (k+1) q, t.lam (k+2) q, (ho.2 _ (Tri.ne1 k)).le, (ho.2 _ (Tri.ne2 k)).le, by linarith, ?_⟩
  apply t.ext_lam
  have hh : t.lam (k+1) q • t.P (k+1) + t.lam (k+2) q • t.P (k+2)
      = t.P (k+1) + t.lam (k+2) q • (t.P (k+2) - t.P (k+1)) := by
    rw [show t.lam (k+1) q = 1 - t.lam (k+2) q by linarith]; module
  intro j
  rw [hh, Tri.lam_comb, Tri.lin_sub, Tri.lamP, Tri.lamP]
  rcases Tri.three k j with rfl | rfl | rfl
  · rw [if_neg (Tri.ne1 _).symm, if_neg (Tri.ne2 _).symm, ho.1]; ring
  · rw [if_pos rfl, if_neg (Tri.ne3 _)]; linarith
  · rw [if_neg (Tri.ne3 _).symm, if_pos rfl]; ring

end Til
end OMA.Aux425944

namespace OMA.Aux425944
open Filter Topology MeasureTheory

theorem finite_core {α β : Type} [Nonempty α] [DecidableEq α] [DecidableEq β] (Jf : Finset α) (S : Finset β)
    (x : α → Fin 3 → β) (g : β → ℝ) (n n' : ℕ) (G : ℝ) (hG : 0 ≤ G) (hS : S.card = 3 * n)
    (hsurj : ∀ s ∈ S, ∃ q ∈ Jf, ∃ c, x q c = s) (hcard : Jf.card ≤ n') (hg : ∀ s ∈ S, |g s| ≤ G)
    (hgood : ∀ q ∈ Jf, (∃ c, x q c ∈ S) → 0 ≤ ∑ c, g (x q c) ∨ ∃ q' ∈ Jf, q' ≠ q ∧ ∃ c, x q' 0 = x q c) :
    -(18 * G * ((n':ℝ) - n)) ≤ ∑ s ∈ S, g s := by
  choose! a ha1 b hb using hsurj
  let p : β → α × Fin 3 := fun s => (a s, b s)
  let X : α × Fin 3 → β := fun d => x d.1 d.2
  have hXp : ∀ s ∈ S, X (p s) = s := hb
  have hinj : Set.InjOn p S := fun s hs s' hs' h => by rw [← hXp s hs, ← hXp s' hs', h]
  let D : Finset (α × Fin 3) := Jf ×ˢ Finset.univ
  let P := S.image p
  have hPD : P ⊆ D := by
    intro d hd
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hd
    exact Finset.mem_product.2 ⟨ha1 s hs, Finset.mem_univ _⟩
  have hPc : P.card = 3 * n := by rw [Finset.card_image_of_injOn hinj, hS]
  let rest := D \ P
  have hDc : D.card = Jf.card * 3 := by simp [D, Finset.card_product]
  have hrc : rest.card + 3 * n ≤ 3 * n' := by
    have h := Finset.card_sdiff_add_card_eq_card hPD
    rw [hPc, hDc] at h
    change rest.card + _ = _ at h
    omega
  let badq := rest.image Prod.fst ∪ rest.image (fun d => a (X d))
  have hbc : badq.card ≤ 2 * rest.card := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := rest) (f := Prod.fst)
    have h2 := Finset.card_image_le (s := rest) (f := fun d => a (X d))
    omega
  have hsum : ∑ s ∈ S, g s = ∑ q ∈ Jf, ∑ c, if (q, c) ∈ P then g (x q c) else 0 := by
    have e1 : ∑ s ∈ S, g s = ∑ d ∈ P, g (X d) := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun s hs => by rw [hXp s hs]
    rw [e1, ← Finset.sum_product' (f := fun q c => if (q, c) ∈ P then g (x q c) else 0)]
    change _ = ∑ d ∈ D, if d ∈ P then g (X d) else 0
    rw [← Finset.sum_filter]
    congr 1
    ext d; simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hPD h, h⟩, fun h => h.2⟩
  have hPS : ∀ d ∈ P, X d ∈ S := by
    intro d hd
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hd
    rw [hXp s hs]; exact hs
  have hPp : ∀ d ∈ P, p (X d) = d := by
    intro d hd
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hd
    rw [hXp s hs]
  have hterm : ∀ q ∈ Jf, (if q ∈ badq then -(3 * G) else 0) ≤ ∑ c, if (q, c) ∈ P then g (x q c) else 0 := by
    intro q hq
    split_ifs with hb
    · have : ∀ c : Fin 3, -G ≤ if (q, c) ∈ P then g (x q c) else 0 := by
        intro c
        split_ifs with h
        · exact (abs_le.1 (hg _ (hPS _ h))).1
        · linarith
      rw [Fin.sum_univ_three]
      linarith [this 0, this 1, this 2]
    · have hnb := hb
      have hall : ∀ c, (q, c) ∈ P := by
        intro c
        by_contra h
        apply hnb
        refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨(q, c), ?_, rfl⟩)
        exact Finset.mem_sdiff.2 ⟨Finset.mem_product.2 ⟨hq, Finset.mem_univ _⟩, h⟩
      simp only [hall, if_true]
      rcases hgood q hq ⟨0, hPS _ (hall 0)⟩ with h | ⟨q', hq', hne, c, hc⟩
      · exact h
      · exfalso
        have hX : X (q', 0) = X (q, c) := hc
        have hpq := hPp _ (hall c)
        have hr : (q', (0 : Fin 3)) ∈ rest := by
          refine Finset.mem_sdiff.2 ⟨Finset.mem_product.2 ⟨hq', Finset.mem_univ _⟩, fun h => ?_⟩
          have := hPp _ h
          rw [hX, hpq] at this
          exact hne (congrArg Prod.fst this).symm
        apply hnb
        refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hr, ?_⟩)
        rw [hX]; exact congrArg Prod.fst hpq
  rw [hsum]
  refine le_trans ?_ (Finset.sum_le_sum hterm)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Jf.filter (· ∈ badq)).card ≤ 6 * (n' - n) := by
    have := Finset.card_le_card (show Jf.filter (· ∈ badq) ⊆ badq from fun q hq => (Finset.mem_filter.1 hq).2)
    omega
  have h2 : n ≤ n' := by omega
  have h3 : ((Jf.filter (· ∈ badq)).card : ℝ) ≤ 6 * ((n':ℝ) - n) := by
    rw [← Nat.cast_sub h2]; exact_mod_cast h1
  nlinarith

namespace Tri
def ocone (t : Tri) (m : Fin 3) : Set Pl := {v | ∀ l, l ≠ m → 0 < t.lin l v}

theorem isOpen_pos (t : Tri) (l : Fin 3) : IsOpen {v | 0 < t.lin l v} :=
  isOpen_lt continuous_const (t.lin_cont l)

theorem isOpen_ocone (t : Tri) (m : Fin 3) : IsOpen (t.ocone m) := by
  have : t.ocone m = ⋂ l, ⋂ (_ : l ≠ m), {v | 0 < t.lin l v} := by ext; simp [ocone]
  rw [this]
  exact isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ => t.isOpen_pos l

noncomputable def w (t : Tri) (m : Fin 3) : ENNReal := volume (t.ocone m ∩ Metric.ball 0 1)

theorem vol_neg (s : Set Pl) : volume (-s ∩ Metric.ball 0 1) = volume (s ∩ Metric.ball 0 1) := by
  rw [← Measure.measure_neg volume (s ∩ Metric.ball 0 1)]
  congr 1
  ext v; simp

theorem w_sum (t : Tri) : 2 * (t.w 0 + t.w 1 + t.w 2) ≤ volume (Metric.ball (0:Pl) 1) := by
  have hB : MeasurableSet (Metric.ball (0:Pl) 1) := Metric.isOpen_ball.measurableSet
  have hm : ∀ m, MeasurableSet (t.ocone m ∩ Metric.ball 0 1) := fun m =>
    (t.isOpen_ocone m).measurableSet.inter hB
  have hm0 : MeasurableSet (-(t.ocone 0) ∩ Metric.ball (0:Pl) 1) :=
    (t.isOpen_ocone 0).measurableSet.neg.inter hB
  set H : Set Pl := {v | 0 < t.lin 0 v}
  have hH : MeasurableSet (H ∩ Metric.ball 0 1) := (t.isOpen_pos 0).measurableSet.inter hB
  have hHn : MeasurableSet (-H ∩ Metric.ball 0 1) := (t.isOpen_pos 0).measurableSet.neg.inter hB
  have hs : ∀ v, t.lin 0 v + t.lin 1 v + t.lin 2 v = 0 := fun v => t.linsum v 0
  have e1 : t.w 0 + t.w 1 + t.w 2 ≤ volume (H ∩ Metric.ball 0 1) := by
    unfold w
    rw [← vol_neg (t.ocone 0), ← measure_union _ (hm 1), ← measure_union _ (hm 2)]
    · apply measure_mono
      rintro v ((⟨h, hb⟩ | ⟨h, hb⟩) | ⟨h, hb⟩)
      · refine ⟨?_, hb⟩
        have h1 := h 1 (by decide); have h2 := h 2 (by decide)
        rw [map_neg] at h1 h2
        change 0 < t.lin 0 v; linarith [hs v]
      · exact ⟨h 0 (by decide), hb⟩
      · exact ⟨h 0 (by decide), hb⟩
    · rw [Set.disjoint_left]
      rintro v (⟨h, hb⟩ | ⟨h, hb⟩) ⟨h', hb'⟩
      · have h1 := h 1 (by decide); have h2 := h' 1 (by decide)
        rw [map_neg] at h1; linarith
      · have h1 := h 2 (by decide); have h2 := h' 1 (by decide); have h3 := h 0 (by decide)
        linarith [hs v]
    · rw [Set.disjoint_left]
      rintro v ⟨h, hb⟩ ⟨h', hb'⟩
      have h1 := h 2 (by decide); have h2 := h' 2 (by decide)
      rw [map_neg] at h1; linarith
  calc 2 * (t.w 0 + t.w 1 + t.w 2) ≤ 2 * volume (H ∩ Metric.ball 0 1) := by gcongr
    _ = volume (H ∩ Metric.ball 0 1) + volume (-H ∩ Metric.ball 0 1) := by rw [vol_neg, two_mul]
    _ = volume ((H ∩ Metric.ball 0 1) ∪ (-H ∩ Metric.ball 0 1)) := by
        rw [measure_union _ hHn]
        rw [Set.disjoint_left]
        rintro v ⟨h, hb⟩ ⟨h', hb'⟩
        have h' : 0 < t.lin 0 (-v) := h'
        have h : 0 < t.lin 0 v := h
        rw [map_neg] at h'; linarith
    _ ≤ _ := measure_mono (by rintro v (⟨_, h⟩ | ⟨_, h⟩) <;> exact h)

theorem ker_null (t : Tri) (l : Fin 3) : volume {v | t.lin l v = 0} = 0 := by
  have : {v | t.lin l v = 0} = (LinearMap.ker (t.lin l) : Set Pl) := by ext; simp
  rw [this]
  apply Measure.addHaar_submodule
  intro h
  have : t.P l - t.P (l+1) ∈ LinearMap.ker (t.lin l) := by rw [h]; trivial
  rw [LinearMap.mem_ker, lin_sub, lamP, lamP, if_pos rfl, if_neg (ne1 l).symm] at this
  norm_num at this
end Tri

namespace Til
variable {ι : Type} (F : Til ι)

theorem junc_weight {q : Pl} (hq : q ∈ F.J) (A : Finset (ι × Fin 3))
    (hA : ∀ u m, q = (F.t u).P m → (u, m) ∈ A) (hA' : ∀ p ∈ A, q = (F.t p.1).P p.2) :
    volume (Metric.ball (0:Pl) 1) ≤ 2 * ∑ p ∈ A, (F.t p.1).w p.2 := by
  obtain ⟨i, k, j, m, hi, hj⟩ := hq
  set H : Set Pl := {v | 0 < (F.t i).lin k v}
  set N : Set Pl := {v | (F.t i).lin k v = 0} ∪ ⋃ p ∈ A, ⋃ l : Fin 3, {v | (F.t p.1).lin l v = 0}
  have hN : volume N = 0 := by
    refine measure_union_null ((F.t i).ker_null k) ?_
    refine (measure_biUnion_null_iff (I := (A : Set (ι × Fin 3))) A.countable_toSet).2 ?_
    intro p _
    rw [measure_iUnion_null_iff]
    exact fun l => (F.t p.1).ker_null l
  have hcov : -H ∩ Metric.ball 0 1 ⊆ (⋃ p ∈ A, (F.t p.1).ocone p.2 ∩ Metric.ball 0 1) ∪ N := by
    rintro v ⟨hv, hb⟩
    have hv : 0 < (F.t i).lin k (-v) := hv
    rw [map_neg] at hv
    by_cases hvN : v ∈ N
    · exact Or.inr hvN
    left
    obtain ⟨u, hu, hvu⟩ := F.cone_cover q v
    have hui : u ≠ i := by
      rintro rfl
      have := hvu k hi.1; linarith
    obtain ⟨a, ha⟩ := F.junc_corner hi hj hu hui
    have hmem := hA u a ha
    refine Set.mem_biUnion hmem ⟨?_, hb⟩
    intro l hl
    have h0 : (F.t u).lam l q = 0 := by rw [ha, Tri.lamP, if_neg hl]
    refine lt_of_le_of_ne (hvu l h0) fun h => hvN (Or.inr ?_)
    exact Set.mem_biUnion hmem (Set.mem_iUnion.2 ⟨l, h.symm⟩)
  have h1 : volume (-H ∩ Metric.ball 0 1) ≤ ∑ p ∈ A, (F.t p.1).w p.2 := by
    calc _ ≤ _ := measure_mono hcov
      _ ≤ _ := measure_union_le _ _
      _ = volume (⋃ p ∈ A, (F.t p.1).ocone p.2 ∩ Metric.ball 0 1) := by rw [hN, add_zero]
      _ ≤ _ := measure_biUnion_finset_le _ _
  have h2 : Metric.ball (0:Pl) 1 ⊆ ((H ∩ Metric.ball 0 1) ∪ (-H ∩ Metric.ball 0 1)) ∪ N := by
    intro v hb
    rcases lt_trichotomy ((F.t i).lin k v) 0 with h | h | h
    · refine Or.inl (Or.inr ⟨?_, hb⟩)
      change 0 < (F.t i).lin k (-v)
      rw [map_neg]; linarith
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inl ⟨h, hb⟩)
  calc _ ≤ _ := measure_mono h2
    _ ≤ _ := measure_union_le _ _
    _ ≤ (volume (H ∩ Metric.ball 0 1) + volume (-H ∩ Metric.ball 0 1)) + 0 := by
        rw [hN]; gcongr; exact measure_union_le _ _
    _ = 2 * volume (-H ∩ Metric.ball 0 1) := by rw [Tri.vol_neg, add_zero, two_mul]
    _ ≤ _ := by gcongr

theorem count (T : Finset ι) (Jf : Finset Pl) (hJ : ∀ q ∈ Jf, q ∈ F.J)
    (hT : ∀ q ∈ Jf, ∀ u m, q = (F.t u).P m → u ∈ T) : Jf.card ≤ T.card := by
  classical
  set V := volume (Metric.ball (0:Pl) 1)
  have hV0 : V ≠ 0 := (Metric.measure_ball_pos volume _ one_pos).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  set D : Finset (ι × Fin 3) := T ×ˢ Finset.univ
  have h1 : (Jf.card : ENNReal) * V ≤ T.card * V := by
    calc (Jf.card : ENNReal) * V = ∑ q ∈ Jf, V := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ Jf, 2 * ∑ p ∈ D.filter (fun p => q = (F.t p.1).P p.2), (F.t p.1).w p.2 := by
          refine Finset.sum_le_sum fun q hq => F.junc_weight (hJ q hq) _ ?_ ?_
          · intro u m h
            exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hT q hq u m h, Finset.mem_univ _⟩, h⟩
          · intro p hp; exact (Finset.mem_filter.1 hp).2
      _ = 2 * ∑ p ∈ D, ∑ q ∈ Jf, if q = (F.t p.1).P p.2 then (F.t p.1).w p.2 else 0 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp_rw [Finset.sum_filter]
      _ ≤ 2 * ∑ p ∈ D, (F.t p.1).w p.2 := by
          gcongr with p hp
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact zero_le
      _ = ∑ u ∈ T, 2 * ((F.t u).w 0 + (F.t u).w 1 + (F.t u).w 2) := by
          rw [Finset.sum_product, Finset.mul_sum]
          simp_rw [Fin.sum_univ_three]
      _ ≤ ∑ u ∈ T, V := Finset.sum_le_sum fun u _ => (F.t u).w_sum
      _ = T.card * V := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 := (ENNReal.mul_le_mul_iff_left hV0 hVt).1 h1
  exact_mod_cast h2

theorem JD_body {q x} (hx : F.JD q x) (c : Fin 3) : q ∈ (F.t (x c).1).body := by
  obtain ⟨h0, _, _, ⟨m1, _, _, _, _, h1, _⟩, ⟨m2, _, _, _, _, h2, _⟩⟩ := hx
  have : c = 0 ∨ c = 1 ∨ c = 2 := by revert c; decide
  rcases this with rfl | rfl | rfl
  · exact (F.t _).opn_body h0
  · rw [h1]; exact (F.t _).P_body _
  · rw [h2]; exact (F.t _).P_body _

noncomputable def T (R : ℝ) : Finset ι := (F.locfin R).toFinset

theorem mem_T {R : ℝ} {i : ι} {x : Pl} (h : x ∈ (F.t i).body) (hx : ‖x‖ ≤ R) : i ∈ F.T R :=
  (Set.Finite.mem_toFinset _).2 ⟨x, h, by simpa using hx⟩

theorem of_T {R δ : ℝ} (hδ : ∀ i, ∀ x ∈ (F.t i).body, ∀ y ∈ (F.t i).body, dist x y ≤ δ)
    {i : ι} (hi : i ∈ F.T R) {x : Pl} (hx : x ∈ (F.t i).body) : ‖x‖ ≤ R + δ := by
  obtain ⟨y, hy, hyR⟩ := (Set.Finite.mem_toFinset _).1 hi
  rw [mem_closedBall_zero_iff] at hyR
  have := hδ i x hx y hy
  have h2 := norm_le_norm_add_norm_sub' x y
  rw [← dist_eq_norm] at h2
  linarith

theorem isOpen_ins (i : ι) : IsOpen (F.t i).ins := by
  have : (F.t i).ins = ⋂ k, {x | 0 < (F.t i).lam k x} := by ext; simp [Tri.ins]
  rw [this]
  exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const ((F.t i).lam_cont k)

theorem packing {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ i, ∀ x ∈ (F.t i).body, ∀ y ∈ (F.t i).body, dist x y ≤ δ)
    {c : ℝ} (hc0 : 0 < c) (hc : ∀ i, ENNReal.ofReal c ≤ volume (F.t i).ins) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R → ((F.T R).card : ℝ) ≤ C * (R + δ)^2 := by
  set V := volume (Metric.ball (0:Pl) 1)
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨V.toReal / c, by positivity, fun R hR => ?_⟩
  have h1 : ((F.T R).card : ENNReal) * ENNReal.ofReal c ≤ ENNReal.ofReal ((R+δ)^2) * V := by
    calc ((F.T R).card : ENNReal) * ENNReal.ofReal c = ∑ i ∈ F.T R, ENNReal.ofReal c := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ F.T R, volume (F.t i).ins := Finset.sum_le_sum fun i _ => hc i
      _ = volume (⋃ i ∈ F.T R, (F.t i).ins) := by
          rw [measure_biUnion_finset]
          · intro i _ j _ hij; exact F.disj i j hij
          · intro i _; exact (F.isOpen_ins i).measurableSet
      _ ≤ volume (Metric.closedBall (0:Pl) (R+δ)) := by
          apply measure_mono
          intro x hx
          simp only [Set.mem_iUnion] at hx
          obtain ⟨i, hi, hx⟩ := hx
          rw [mem_closedBall_zero_iff]
          exact F.of_T hδ hi fun k => (hx k).le
      _ = _ := by
          rw [Measure.addHaar_closedBall _ _ (by linarith)]
          simp [V]
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVt) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0.le,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
  linarith

theorem growth {n : ℝ → ℕ} {C δ h ε : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hε : 0 < ε)
    (hn : ∀ R, 0 ≤ R → (n R : ℝ) ≤ C * (R + δ)^2) (h0 : 1 ≤ n 0) :
    ∃ R, 0 ≤ R ∧ (n (R + h) : ℝ) ≤ (1 + ε) * n R ∧ 0 < n R := by
  by_contra hcon
  push Not at hcon
  have key : ∀ k : ℕ, (1+ε)^k ≤ (n (k * h) : ℝ) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have hpos : (0:ℝ) < n (k*h) := lt_of_lt_of_le (by positivity) ih
      have hpos' : 0 < n (k*h) := by exact_mod_cast hpos
      have h3 : (1+ε) * n (k*h) < (n (k*h + h) : ℝ) := by
        by_contra h4
        have := hcon (k*h) (by positivity) (not_lt.1 h4)
        omega
      have h5 : ((k+1:ℕ):ℝ) * h = k*h + h := by push_cast; ring
      rw [h5, pow_succ]
      nlinarith
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 2 (show 1 < 1+ε by linarith)
  have hlim2 := hlim.const_mul (C * (h+δ)^2)
  rw [mul_zero] at hlim2
  obtain ⟨k, hk1, hk⟩ := ((hlim2.eventually_lt_const one_pos).and (eventually_ge_atTop 1)).exists
  have h6 := key k
  have h7 := hn (k*h) (by positivity)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h8 : (k*h + δ)^2 ≤ ((h+δ)*k)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  have hp : (0:ℝ) < (1+ε)^k := by positivity
  rw [← mul_div_assoc, div_lt_one hp] at hk1
  have h9 := mul_le_mul_of_nonneg_left h8 hC
  nlinarith

theorem core {δ c S Q : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ i, ∀ x ∈ (F.t i).body, ∀ y ∈ (F.t i).body, dist x y ≤ δ)
    (hc0 : 0 < c) (hc : ∀ i, ENNReal.ofReal c ≤ volume (F.t i).ins)
    (hS : ∀ i, (F.t i).len 0 ^2 + (F.t i).len 1 ^2 + (F.t i).len 2 ^2 = S)
    (hQ : ∀ i, (F.t i).len 0 ^4 + (F.t i).len 1 ^4 + (F.t i).len 2 ^4 = Q)
    (hSQ : 2 * Q < S^2) : False := by
  classical
  obtain ⟨C, hC, hpack⟩ := F.packing hδ0 hδ hc0 hc
  set g : ι × Fin 3 → ℝ := fun s => 2 * (F.t s.1).len s.2 ^4 - 2 * S * (F.t s.1).len s.2 ^2 + S^2/3
  have hS0 : 0 ≤ S := by
    obtain ⟨i, _⟩ := F.cover 0
    rw [← hS i]; positivity
  have hlS : ∀ i k, (F.t i).len k ^ 2 ≤ S := by
    intro i k
    have h0 := sq_nonneg ((F.t i).len 0)
    have h1 := sq_nonneg ((F.t i).len 1)
    have h2 := sq_nonneg ((F.t i).len 2)
    have h := hS i
    have : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
    rcases this with rfl | rfl | rfl <;> linarith
  set G : ℝ := 5 * S^2
  have hG : 0 ≤ G := by positivity
  have hg : ∀ s, |g s| ≤ G := by
    intro s
    have h1 := hlS s.1 s.2
    have h0 := sq_nonneg ((F.t s.1).len s.2)
    have e : (F.t s.1).len s.2 ^ 4 = ((F.t s.1).len s.2 ^ 2)^2 := by ring
    simp only [g, e]
    set y := (F.t s.1).len s.2 ^ 2
    have h3 : y^2 ≤ S^2 := by nlinarith
    have h4 : S*y ≤ S^2 := by nlinarith
    have h5 : 0 ≤ S*y := by positivity
    rw [abs_le]
    constructor <;> simp only [G] <;> nlinarith [sq_nonneg y]
  set κ := S^2 - 2*Q
  have hκ : 0 < κ := by simp only [κ]; linarith
  set ε := κ / (36 * (G + 1))
  have hε : 0 < ε := by positivity
  have hT0 : 1 ≤ (F.T 0).card := by
    obtain ⟨i, hi⟩ := F.cover 0
    exact Finset.card_pos.2 ⟨i, F.mem_T hi (by simp)⟩
  obtain ⟨R, hR, hgr, hpos⟩ := growth (n := fun R => (F.T R).card) (h := 2*δ) hC hδ0 (by positivity) hε hpack hT0
  set R2 := R + 2*δ
  set Jf : Finset Pl := ((F.T R2 ×ˢ (Finset.univ : Finset (Fin 3))).image
    (fun p => (F.t p.1).P p.2)).filter (fun q => q ∈ F.J ∧ ‖q‖ ≤ R2)
  have hJf : ∀ q, q ∈ F.J → ‖q‖ ≤ R2 → q ∈ Jf := by
    intro q hq hn
    refine Finset.mem_filter.2 ⟨?_, hq, hn⟩
    obtain ⟨_, _, j, m, _, hj⟩ := hq
    exact Finset.mem_image.2 ⟨(j, m), Finset.mem_product.2
      ⟨F.mem_T (hj ▸ (F.t j).P_body m) hn, Finset.mem_univ _⟩, hj.symm⟩
  have hJf1 : ∀ q ∈ Jf, q ∈ F.J := fun q hq => (Finset.mem_filter.1 hq).2.1
  have hJf2 : ∀ q ∈ Jf, ‖q‖ ≤ R2 := fun q hq => (Finset.mem_filter.1 hq).2.2
  obtain ⟨i0, _⟩ := F.cover 0
  have hxex : ∀ q : Pl, ∃ x : Fin 3 → ι × Fin 3, q ∈ F.J → F.JD q x := by
    intro q
    by_cases hq : q ∈ F.J
    · obtain ⟨x, hx⟩ := F.exists_JD hq; exact ⟨x, fun _ => hx⟩
    · exact ⟨fun _ => (i0, 0), fun h => absurd h hq⟩
  choose x hx using hxex
  have hcard : Jf.card ≤ (F.T R2).card := by
    refine F.count _ _ hJf1 ?_
    intro q hq u m h
    exact F.mem_T (h ▸ (F.t u).P_body m) (hJf2 q hq)
  have hmain := finite_core Jf (F.T R ×ˢ (Finset.univ : Finset (Fin 3))) x g (F.T R).card (F.T R2).card G hG
    (by rw [Finset.card_product]; simp [mul_comm]) ?_ hcard (fun s _ => hg s) ?_
  · have hsum : ∑ s ∈ F.T R ×ˢ (Finset.univ : Finset (Fin 3)), g s = -κ * (F.T R).card := by
      rw [Finset.sum_product]
      have : ∀ i ∈ F.T R, ∑ k, g (i, k) = -κ := by
        intro i _
        rw [Fin.sum_univ_three]
        simp only [g, κ]
        linear_combination 2 * hQ i - 2 * S * hS i
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum] at hmain
    have hposR : (0:ℝ) < (F.T R).card := by exact_mod_cast hpos
    have h1 : ((F.T R2).card : ℝ) - (F.T R).card ≤ ε * (F.T R).card := by linarith
    have h2 : 18 * G * (((F.T R2).card : ℝ) - (F.T R).card) ≤ 18 * G * (ε * (F.T R).card) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 18 * G * ε < κ := by
      have : ε * (36 * (G+1)) = κ := by simp only [ε]; field_simp
      nlinarith
    nlinarith
  · rintro ⟨i, k⟩ hs
    have hi := (Finset.mem_product.1 hs).1
    obtain ⟨q, hq, hqb, c, hcx⟩ := F.surj i k
    have hn := F.of_T hδ hi hqb
    exact ⟨q, hJf q hq (by simp only [R2]; linarith), c, hcx _ (hx q hq)⟩
  · rintro q hq ⟨c, hcS⟩
    have hqJ := hJf1 q hq
    have hi := (Finset.mem_product.1 hcS).1
    have hn := F.of_T hδ hi (F.JD_body (hx q hqJ) c)
    rcases F.good hqJ (hx q hqJ) with h | ⟨q', hq', hne, ⟨c1, hc1⟩, c2, hc2⟩
    · left
      rw [Fin.sum_univ_three]
      simp only [g]
      rw [← h]
      set a := (F.t (x q 1).1).len (x q 1).2
      set b := (F.t (x q 2).1).len (x q 2).2
      nlinarith [sq_nonneg ((a+b)^2 + a^2 + b^2 - S)]
    · right
      refine ⟨q', hJf q' hq' ?_, hne, c2, hc2 _ (hx q' hq')⟩
      have hd := hδ _ q' hc1 q (F.JD_body (hx q hqJ) c1)
      have h2 := norm_le_norm_add_norm_sub' q' q
      rw [← dist_eq_norm] at h2
      simp only [R2]; linarith

end Til
end OMA.Aux425944

namespace OMA.Aux425944
open Filter Topology MeasureTheory OMA.S_mo_425944

theorem nsq (v : Pl) : ‖v‖^2 = v 0 ^2 + v 1 ^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

theorem three_pt (p0 p1 p2 : Pl) (c0 c1 c2 : ℝ) (h : c0 + c1 + c2 = 0) :
    ‖c0 • p0 + c1 • p1 + c2 • p2‖^2 =
      -(c0*c1*dist p0 p1^2 + c0*c2*dist p0 p2^2 + c1*c2*dist p1 p2^2) := by
  have hc : c2 = -c0 - c1 := by linarith
  subst hc
  simp only [dist_eq_norm, nsq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

namespace Tri
theorem lam_bary (t : Tri) (c : Fin 3 → ℝ) (h : c 0 + c 1 + c 2 = 1) (k : Fin 3) :
    t.lam k (c 0 • t.P 0 + c 1 • t.P 1 + c 2 • t.P 2) = c k := by
  have e : c 0 • t.P 0 + c 1 • t.P 1 + c 2 • t.P 2 =
      t.P 0 + c 1 • (t.P 1 - t.P 0) + c 2 • (t.P 2 - t.P 0) := by
    rw [show c 0 = 1 - c 1 - c 2 by linarith]; module
  rw [e, lam_comb, lam_comb, lin_sub, lin_sub, lamP, lamP, lamP]
  have : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
  rcases this with rfl | rfl | rfl <;> norm_num [Fin.ext_iff]
  linarith

theorem dist_third (t : Tri) : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ dist (t.P i) (t.P j) = t.len k := by
  intro i j hij
  obtain ⟨k, h1, h2⟩ := third i j
  exact ⟨k, h1, h2, (t.len_eq h1.symm h2.symm hij).symm⟩

theorem congr_of (t t' : Tri) (σ : Fin 3 ≃ Fin 3) (h : ∀ k, t'.len (σ k) = t.len k) :
    ∃ f : IsometryEquiv Pl Pl, f '' t.body = t'.body := by
  have hd : ∀ i j, i ≠ j → dist (t'.P (σ i)) (t'.P (σ j)) = dist (t.P i) (t.P j) := by
    intro i j hij
    obtain ⟨k, h1, h2, h3⟩ := t.dist_third i j hij
    rw [h3, ← h k]
    exact (t'.len_eq (fun e => h1 (σ.injective e).symm) (fun e => h2 (σ.injective e).symm)
      (fun e => hij (σ.injective e))).symm
  let f : Pl → Pl := fun x => t.lam 0 x • t'.P (σ 0) + t.lam 1 x • t'.P (σ 1) + t.lam 2 x • t'.P (σ 2)
  let g : Pl → Pl := fun x => t'.lam (σ 0) x • t.P 0 + t'.lam (σ 1) x • t.P 1 + t'.lam (σ 2) x • t.P 2
  have hsum : ∀ x, t'.lam (σ 0) x + t'.lam (σ 1) x + t'.lam (σ 2) x = 1 := fun x =>
    t'.lsum' x (fun e => absurd (σ.injective e) (by decide)) (fun e => absurd (σ.injective e) (by decide))
      (fun e => absurd (σ.injective e) (by decide))
  have hg : ∀ x k, t.lam k (g x) = t'.lam (σ k) x := fun x k =>
    t.lam_bary (fun i => t'.lam (σ i) x) (hsum x) k
  have hf : ∀ x k, t'.lam (σ k) (f x) = t.lam k x := by
    intro x k
    have e1 : f x = ∑ i, t.lam i x • t'.P (σ i) := by rw [Fin.sum_univ_three]
    have e2 : f x = ∑ i, t.lam (σ.symm i) x • t'.P i := by
      rw [e1]; exact Fintype.sum_equiv σ _ _ (fun i => by simp)
    rw [e2, Fin.sum_univ_three]
    have hs : t.lam (σ.symm 0) x + t.lam (σ.symm 1) x + t.lam (σ.symm 2) x = 1 :=
      t.lsum' x (fun e => absurd (σ.symm.injective e) (by decide))
        (fun e => absurd (σ.symm.injective e) (by decide)) (fun e => absurd (σ.symm.injective e) (by decide))
    rw [t'.lam_bary (fun i => t.lam (σ.symm i) x) hs (σ k)]; simp
  have hfg : ∀ x, f (g x) = x := by
    intro x
    apply t'.ext_lam
    intro k
    obtain ⟨j, rfl⟩ := σ.surjective k
    rw [hf, hg]
  have hiso : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have e1 : f x - f y = t.lin 0 (x-y) • t'.P (σ 0) + t.lin 1 (x-y) • t'.P (σ 1) + t.lin 2 (x-y) • t'.P (σ 2) := by
      simp only [f, lin_sub]; module
    have e2 : x - y = t.lin 0 (x-y) • t.P 0 + t.lin 1 (x-y) • t.P 1 + t.lin 2 (x-y) • t.P 2 := by
      conv_lhs => rw [t.recon x, t.recon y]
      simp only [lin_sub]; module
    have hs : t.lin 0 (x-y) + t.lin 1 (x-y) + t.lin 2 (x-y) = 0 := t.linsum (x-y) 0
    rw [e1, three_pt _ _ _ _ _ _ hs]
    conv_rhs => rw [e2]
    rw [three_pt _ _ _ _ _ _ hs, hd 0 1 (by decide), hd 0 2 (by decide), hd 1 2 (by decide)]
  refine ⟨IsometryEquiv.mk' f g hfg hiso, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ k
    obtain ⟨j, rfl⟩ := σ.surjective k
    change 0 ≤ t'.lam (σ j) (f x)
    rw [hf]; exact hx j
  · intro hy
    exact ⟨g y, fun k => by rw [hg]; exact hy _, hfg y⟩

theorem len_nn (t : Tri) (k : Fin 3) : 0 ≤ t.len k := dist_nonneg

theorem sum_rot (g : Fin 3 → ℝ) (a : Fin 3) : g a + g (a+1) + g (a+2) = g 0 + g 1 + g 2 := by
  have : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
  rcases this with rfl | rfl | rfl
  · rfl
  · change g 1 + g 2 + g 0 = _; ring
  · change g 2 + g 0 + g 1 = _; ring

theorem sss (t t' : Tri) {S Q : ℝ}
    (hS : t.len 0 ^2 + t.len 1 ^2 + t.len 2 ^2 = S) (hS' : t'.len 0 ^2 + t'.len 1 ^2 + t'.len 2 ^2 = S)
    (hQ : t.len 0 ^4 + t.len 1 ^4 + t.len 2 ^4 = Q) (hQ' : t'.len 0 ^4 + t'.len 1 ^4 + t'.len 2 ^4 = Q)
    {a b : Fin 3} (h : t.len a = t'.len b) : ∃ f : IsometryEquiv Pl Pl, f '' t.body = t'.body := by
  have s1 := sum_rot (fun k => t.len k ^2) a
  have s2 := sum_rot (fun k => t'.len k ^2) b
  have q1 := sum_rot (fun k => t.len k ^4) a
  have q2 := sum_rot (fun k => t'.len k ^4) b
  rw [h, hS, ← hS', ← s2] at s1
  rw [h, hQ, ← hQ', ← q2] at q1
  have hp : (t.len (a+1) ^2 - t'.len (b+1)^2) * (t.len (a+1)^2 - t'.len (b+2)^2) = 0 := by
    have e : t.len (a+2)^2 = t'.len (b+1)^2 + t'.len (b+2)^2 - t.len (a+1)^2 := by linarith
    have e4 : t.len (a+2)^4 = (t'.len (b+1)^2 + t'.len (b+2)^2 - t.len (a+1)^2)^2 := by rw [← e]; ring
    rw [e4] at q1
    linear_combination q1/2
  rcases mul_eq_zero.1 hp with hh | hh
  · have h1 : t.len (a+1) = t'.len (b+1) :=
      (sq_eq_sq₀ (len_nn _ _) (len_nn _ _)).1 (by linarith)
    have h2 : t.len (a+2) = t'.len (b+2) :=
      (sq_eq_sq₀ (len_nn _ _) (len_nn _ _)).1 (by linarith)
    refine t.congr_of t' (Equiv.addRight (b - a)) fun k => ?_
    change t'.len (k + (b - a)) = t.len k
    rcases three a k with rfl | rfl | rfl
    · rw [h, show ∀ x y : Fin 3, x + (y - x) = y by decide]
    · rw [h1, show ∀ x y : Fin 3, x + 1 + (y - x) = y + 1 by decide]
    · rw [h2, show ∀ x y : Fin 3, x + 2 + (y - x) = y + 2 by decide]
  · have h1 : t.len (a+1) = t'.len (b+2) :=
      (sq_eq_sq₀ (len_nn _ _) (len_nn _ _)).1 (by linarith)
    have h2 : t.len (a+2) = t'.len (b+1) :=
      (sq_eq_sq₀ (len_nn _ _) (len_nn _ _)).1 (by linarith)
    refine t.congr_of t' (Equiv.subLeft (b + a)) fun k => ?_
    rw [Equiv.subLeft_apply]
    rcases three a k with rfl | rfl | rfl
    · rw [h, show ∀ x y : Fin 3, y + x - x = y by decide]
    · rw [h1, show ∀ x y : Fin 3, y + x - (x + 1) = y + 2 by decide]
    · rw [h2, show ∀ x y : Fin 3, y + x - (x + 2) = y + 1 by decide]
end Tri

/-! placements -/
noncomputable def vv : Fin 3 → Pl :=
  ![WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ), WithLp.toLp 2 (![-(1/2), Real.sqrt 3 / 2] : Fin 2 → ℝ),
   WithLp.toLp 2 (![-(1/2), -(Real.sqrt 3 / 2)] : Fin 2 → ℝ)]

noncomputable def ca : Fin 3 → ℝ := ![2/3, -(1/3), -(1/3)]
noncomputable def cb : Fin 3 → ℝ := ![0, Real.sqrt 3 / 3, -(Real.sqrt 3 / 3)]

noncomputable def mu (k : Fin 3) : Pl →ᵃ[ℝ] ℝ :=
  ((ca k • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : Pl →L[ℝ] ℝ) +
    cb k • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : Pl →L[ℝ] ℝ)) : Pl →L[ℝ] ℝ).toLinearMap.toAffineMap
    + AffineMap.const ℝ Pl (1/3)

theorem mu_apply (k : Fin 3) (x : Pl) : mu k x = ca k * x 0 + cb k * x 1 + 1/3 := by
  simp [mu]

theorem s3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

theorem mu_v (i j : Fin 3) : mu i (vv j) = if i = j then 1 else 0 := by
  rw [mu_apply]
  have hs := s3
  fin_cases i <;> fin_cases j <;> simp [ca, cb, vv] <;> nlinarith

theorem mu_sum (x : Pl) : mu 0 x + mu 1 x + mu 2 x = 1 := by
  simp only [mu_apply]; simp [ca, cb]; ring

theorem mu_recon (x : Pl) : x = mu 0 x • vv 0 + mu 1 x • vv 1 + mu 2 x • vv 2 := by
  have hs := s3
  ext i
  simp only [mu_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases i
  · simp [ca, cb, vv]; ring
  · simp [ca, cb, vv]; linear_combination (-(x 1)/3) * hs

theorem aff_comb (A : Placement) (a b c : ℝ) (h : a + b + c = 1) (x y z : Pl) :
    A (a • x + b • y + c • z) = a • A x + b • A y + c • A z := by
  have hA : ∀ v : Pl, A v = A.linear v + A 0 := by
    intro v; have := A.map_vadd 0 v; simpa using this
  rw [hA, hA x, hA y, hA z, map_add, map_add, map_smul, map_smul, map_smul]
  rw [show c = 1 - a - b by linarith]; module

noncomputable def tri (A : Placement) : Tri where
  P k := A (vv k)
  lam k := (mu k).comp A.symm.toAffineMap
  lamP i j := by simp [mu_v]
  lsum x := by simpa using mu_sum (A.symm x)
  recon x := by
    have h := congrArg A (mu_recon (A.symm x))
    rw [aff_comb A _ _ _ (mu_sum _), A.apply_symm_apply] at h
    simpa using h

theorem tri_lam (A : Placement) (k : Fin 3) (x : Pl) : (tri A).lam k x = mu k (A.symm x) := rfl

theorem ref_eq : referenceVertices = Set.range vv := by
  ext x
  simp only [referenceVertices, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ]
  simp [vv, eq_comm]

theorem hull_eq : convexHull ℝ referenceVertices = {x | ∀ k, 0 ≤ mu k x} := by
  apply Set.Subset.antisymm
  · apply convexHull_min
    · rw [ref_eq]
      rintro _ ⟨j, rfl⟩ k
      rw [mu_v]; split_ifs <;> norm_num
    · have : {x : Pl | ∀ k, 0 ≤ mu k x} = ⋂ k, {x | 0 ≤ mu k x} := by ext; simp
      rw [this]
      apply convex_iInter
      intro k
      exact (convex_Ici (0:ℝ)).affine_preimage (mu k)
  · intro x hx
    have hv : ∀ k, vv k ∈ convexHull ℝ referenceVertices := fun k =>
      subset_convexHull ℝ _ (by rw [ref_eq]; exact ⟨k, rfl⟩)
    have h := (convex_convexHull ℝ referenceVertices).sum_mem (t := Finset.univ) (w := fun k => mu k x)
      (z := vv) (fun k _ => hx k) (by rw [Fin.sum_univ_three]; exact mu_sum x) (fun k _ => hv k)
    rw [Fin.sum_univ_three, ← mu_recon x] at h
    exact h

theorem region_eq (A : Placement) : region A = (tri A).body := by
  unfold region
  rw [hull_eq]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ k
    rw [tri_lam, A.symm_apply_apply]; exact hy k
  · intro hx
    exact ⟨A.symm x, fun k => hx k, A.apply_symm_apply x⟩

theorem vv_norm (k : Fin 3) : ‖vv k‖ = 1 := by
  have h : ‖vv k‖^2 = 1 := by
    rw [nsq]
    have hs := s3
    fin_cases k <;> simp [vv] <;> nlinarith
  nlinarith [norm_nonneg (vv k)]

theorem hull_ball {x : Pl} (hx : ∀ k, 0 ≤ mu k x) : ‖x‖ ≤ 1 := by
  have h : x ∈ convexHull ℝ referenceVertices := by rw [hull_eq]; exact hx
  have hs : convexHull ℝ referenceVertices ⊆ Metric.closedBall (0:Pl) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rw [ref_eq]
    rintro _ ⟨k, rfl⟩
    rw [mem_closedBall_zero_iff, vv_norm]
  simpa using hs h

theorem ball_ins {x : Pl} (hx : ‖x‖ < 1/3) (k : Fin 3) : 0 < mu k x := by
  have h := nsq x
  have hs := s3
  have hx2 : ‖x‖^2 < 1/9 := by nlinarith [norm_nonneg x]
  rw [h] at hx2
  have h0 : x 0 ^2 < 1/9 := by nlinarith [sq_nonneg (x 1)]
  have h1 : (Real.sqrt 3 * x 1)^2 < 1/3 := by
    have : (Real.sqrt 3 * x 1)^2 = 3 * x 1 ^2 := by rw [mul_pow, sq (Real.sqrt 3), hs]
    rw [this]; nlinarith [sq_nonneg (x 0)]
  have a0 : |x 0| < 1/3 := abs_lt_of_sq_lt_sq (by nlinarith) (by norm_num)
  have a1 : |Real.sqrt 3 * x 1| < 3/5 := abs_lt_of_sq_lt_sq (by nlinarith) (by norm_num)
  rw [abs_lt] at a0 a1
  rw [mu_apply]
  have : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
  rcases this with rfl | rfl | rfl <;> simp [ca, cb] <;> nlinarith

theorem lin_diff (A : Placement) (x y : Pl) : A x - A y = A.linear (x - y) := by
  have := A.toAffineMap.linearMap_vsub x y
  simpa using this.symm

theorem model {r : ℝ} (hr : 0 < r) (A A0 : Placement) (f f0 : IsometryEquiv Pl Pl)
    (h : f '' (A '' Metric.sphere 0 r) = f0 '' (A0 '' Metric.sphere 0 r)) :
    ∃ N : Pl →ₗ[ℝ] Pl, (∀ x, ‖N x‖ = ‖x‖) ∧ ∀ x, ‖A.linear x‖ = ‖A0.linear (N x)‖ := by
  let B : Placement := A.trans f.toRealAffineIsometryEquiv.toAffineEquiv
  let B0 : Placement := A0.trans f0.toRealAffineIsometryEquiv.toAffineEquiv
  have hB : ∀ x, B x = f (A x) := fun x => rfl
  have hB0 : ∀ x, B0 x = f0 (A0 x) := fun x => rfl
  let C : Placement := B.trans B0.symm
  have hBC : ∀ x, B0 (C x) = B x := fun x => B0.apply_symm_apply _
  have hC : ∀ x, ‖x‖ = r → ‖C x‖ = r := by
    intro x hx
    have : f (A x) ∈ f0 '' (A0 '' Metric.sphere 0 r) := by
      rw [← h]; exact ⟨_, ⟨x, by simpa using hx, rfl⟩, rfl⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := this
    have : C x = y := by
      apply B0.injective
      rw [hBC, hB, hB0, e]
    rw [this]; simpa using hy
  have hCN : ∀ x, C x = C 0 + C.linear x := by
    intro x
    have := lin_diff C x 0
    rw [sub_zero] at this; rw [← this]; abel
  have hpm : ∀ x, ‖x‖ = r → Inner.inner ℝ (C 0) (C.linear x) = (0:ℝ) ∧ ‖C 0‖^2 + ‖C.linear x‖^2 = r^2 := by
    intro x hx
    have h1 := hC x hx
    have h2 := hC (-x) (by rwa [norm_neg])
    rw [hCN] at h1 h2
    rw [map_neg, ← sub_eq_add_neg] at h2
    have e1 := norm_add_sq_real (C 0) (C.linear x)
    have e2 := norm_sub_sq_real (C 0) (C.linear x)
    rw [h1] at e1; rw [h2] at e2
    constructor <;> linarith
  have hscale : ∀ x : Pl, x ≠ 0 → ‖(r / ‖x‖) • x‖ = r := by
    intro x hx
    have := norm_pos_iff.2 hx
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
  have hc0 : C 0 = 0 := by
    by_contra hne
    set y := C.linear.symm (C 0)
    have hy : C.linear y = C 0 := C.linear.apply_symm_apply _
    have hy0 : y ≠ 0 := by intro h0; rw [h0, map_zero] at hy; exact hne hy.symm
    have h1 := (hpm _ (hscale y hy0)).1
    rw [map_smul, hy, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
    have := norm_pos_iff.2 hne
    have h2 := norm_pos_iff.2 hy0
    have : 0 < r / ‖y‖ * ‖C 0‖^2 := by positivity
    linarith
  refine ⟨C.linear.toLinearMap, ?_, ?_⟩
  · intro x
    change ‖C.linear x‖ = ‖x‖
    by_cases hx : x = 0
    · rw [hx, map_zero]
    have h1 := (hpm _ (hscale x hx)).2
    have hxp := norm_pos_iff.2 hx
    rw [hc0, norm_zero, map_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
    have h2 : r / ‖x‖ * ‖C.linear x‖ = r := by
      have : 0 ≤ r / ‖x‖ * ‖C.linear x‖ := by positivity
      nlinarith
    field_simp at h2
    exact h2
  · intro x
    change _ = ‖A0.linear (C.linear x)‖
    have e1 : C.linear x = C x - C 0 := by rw [lin_diff, sub_zero]
    rw [e1, ← lin_diff, ← dist_eq_norm, ← f0.dist_eq, ← hB0, ← hB0, hBC, hBC, hB, hB, f.dist_eq,
      dist_eq_norm, lin_diff, sub_zero]

theorem quad (M : Pl ≃ₗ[ℝ] Pl) : ∃ p q s : ℝ, (∀ x : Pl, ‖M x‖^2 = x 0^2 * p + 2 * (x 0 * x 1) * q + x 1^2 * s) ∧
    0 < p * s - q^2 := by
  set e0 : Pl := EuclideanSpace.single 0 1
  set e1 : Pl := EuclideanSpace.single 1 1
  have hx : ∀ x : Pl, x = x 0 • e0 + x 1 • e1 := by
    intro x; ext i; fin_cases i <;> simp [e0, e1]
  have hform : ∀ x : Pl, ‖M x‖^2 = x 0^2 * ‖M e0‖^2 + 2 * (x 0 * x 1) * Inner.inner ℝ (M e0) (M e1) + x 1^2 * ‖M e1‖^2 := by
    intro x
    conv_lhs => rw [hx x]
    rw [map_add, map_smul, map_smul, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  refine ⟨_, _, _, hform, ?_⟩
  have hp : 0 < ‖M e0‖^2 := by
    have : M e0 ≠ 0 := by
      rw [Ne, M.map_eq_zero_iff]
      intro h; have := congrArg (fun v : Pl => v 0) h; simp [e0] at this
    have := norm_pos_iff.2 this; positivity
  set p := ‖M e0‖^2
  set q : ℝ := Inner.inner ℝ (M e0) (M e1)
  set y : Pl := (-q) • e0 + p • e1
  have y0 : y 0 = -q := by simp [y, e0, e1]
  have y1 : y 1 = p := by simp [y, e0, e1]
  have hy : 0 < ‖M y‖^2 := by
    have : M y ≠ 0 := by
      rw [Ne, M.map_eq_zero_iff]
      intro h
      rw [h] at y1; simp at y1; linarith
    have := norm_pos_iff.2 this; positivity
  rw [hform, y0, y1] at hy
  by_contra hcon
  push Not at hcon
  nlinarith

theorem inv_id {p q s a b c d : ℝ} (h1 : a^2 + b^2 = 1) (h2 : c^2 + d^2 = 1) (h3 : a*c + b*d = 0) :
    (a^2*p + 2*(a*b)*q + b^2*s) + (c^2*p + 2*(c*d)*q + d^2*s) = p + s ∧
    (a^2*p + 2*(a*b)*q + b^2*s) * (c^2*p + 2*(c*d)*q + d^2*s) - (a*c*p + (a*d+b*c)*q + b*d*s)^2 = p*s - q^2 := by
  set σ := a*d - b*c
  have hc : c = -σ*b := by simp only [σ]; linear_combination (-c) * h1 + a * h3
  have hd : d = σ*a := by simp only [σ]; linear_combination (-d) * h1 + b * h3
  have hσ : σ^2 = 1 := by
    have : c^2 + d^2 = σ^2 * (a^2+b^2) := by rw [hc, hd]; ring
    rw [h2, h1] at this; linarith
  clear_value σ
  subst hc hd
  constructor
  · linear_combination (b^2*p - 2*a*b*q + a^2*s) * hσ + (p+s) * h1
  · linear_combination (p*s-q^2) * (a^2+b^2)^2 * hσ + (p*s-q^2) * (a^2+b^2+1) * h1

theorem lens (A : Placement) (M : Pl ≃ₗ[ℝ] Pl) (N : Pl →ₗ[ℝ] Pl) (hN : ∀ x, ‖N x‖ = ‖x‖)
    (hA : ∀ x, ‖A.linear x‖ = ‖M (N x)‖) {p q s : ℝ}
    (hM : ∀ x : Pl, ‖M x‖^2 = x 0^2 * p + 2 * (x 0 * x 1) * q + x 1^2 * s) :
    (tri A).len 0 ^2 + (tri A).len 1 ^2 + (tri A).len 2 ^2 = 9/2*(p+s) ∧
    (tri A).len 0 ^4 + (tri A).len 1 ^4 + (tri A).len 2 ^4 = 81/8*(p+s)^2 - 27/2*(p*s-q^2) := by
  set e0 : Pl := EuclideanSpace.single 0 1
  set e1 : Pl := EuclideanSpace.single 1 1
  set E := N e1
  set D := N e0
  have hl : ∀ (k : Fin 3) (α β : ℝ), vv (k+1) - vv (k+2) = α • e0 + β • e1 →
      (tri A).len k ^2 = (α * D 0 + β * E 0)^2 * p + 2 * ((α * D 0 + β * E 0) * (α * D 1 + β * E 1)) * q
        + (α * D 1 + β * E 1)^2 * s := by
    intro k α β h
    have : (tri A).len k = ‖M (α • D + β • E)‖ := by
      change dist (A _) (A _) = _
      rw [dist_eq_norm, lin_diff, hA, h, map_add, map_smul, map_smul]
    rw [this, hM]; simp
  have hs := s3
  have l0 := hl 0 0 (Real.sqrt 3) (by ext i; fin_cases i <;> simp [vv, e0, e1])
  have l1 := hl 1 (-(3/2)) (-(Real.sqrt 3/2)) (by ext i; fin_cases i <;> simp [vv, e0, e1] <;> norm_num)
  have l2 := hl 2 (3/2) (-(Real.sqrt 3/2)) (by ext i; fin_cases i <;> simp [vv, e0, e1] <;> norm_num)
  have o1 : E 0^2 + E 1^2 = 1 := by rw [← nsq, hN]; simp [e1]
  have o2 : D 0^2 + D 1^2 = 1 := by rw [← nsq, hN]; simp [e0]
  have o3 : E 0 * D 0 + E 1 * D 1 = 0 := by
    have h1 : ‖N (e0 + e1)‖^2 = 2 := by rw [hN, nsq]; simp [e0, e1]; norm_num
    rw [map_add, nsq] at h1
    simp only [PiLp.add_apply] at h1
    change (D 0 + E 0)^2 + (D 1 + E 1)^2 = 2 at h1
    linarith
  obtain ⟨i1, i2⟩ := inv_id (p := p) (q := q) (s := s) o1 o2 o3
  set X := E 0^2*p + 2*(E 0 * E 1)*q + E 1^2*s
  set Y := D 0^2*p + 2*(D 0 * D 1)*q + D 1^2*s
  set Z := E 0 * D 0 * p + (E 0 * D 1 + E 1 * D 0) * q + E 1 * D 1 * s
  have m0 : (tri A).len 0 ^2 = 3 * X := by rw [l0]; linear_combination X * hs
  have m1 : (tri A).len 1 ^2 = 9/4*Y + 3/4*X + 3/2*Real.sqrt 3*Z := by
    rw [l1]; linear_combination X/4 * hs
  have m2 : (tri A).len 2 ^2 = 9/4*Y + 3/4*X - 3/2*Real.sqrt 3*Z := by
    rw [l2]; linear_combination X/4 * hs
  have p4 : ∀ x : ℝ, x^4 = (x^2)^2 := fun x => by ring
  constructor
  · rw [m0, m1, m2, ← i1]; ring
  · rw [p4, p4, p4, m0, m1, m2, ← i1, ← i2]
    linear_combination 9/2 * Z^2 * hs

theorem no_tiling {r : ℝ} (hr : 0 < r) (E : Region) (tiles : Set Region) (hT : Tiling tiles)
    (hP : PairwiseIncongruent tiles)
    (hC : CompatibleTiles (fun A => A '' Metric.sphere (0 : Plane) r) E tiles) : False := by
  obtain ⟨hcov, hfin, hdis⟩ := hT
  choose A hreg f hf using hC
  let ι := {T // T ∈ tiles}
  let a : ι → Placement := fun i => A i.1 i.2
  have hbody : ∀ i : ι, (tri (a i)).body = i.1 := fun i => by rw [← region_eq]; exact hreg i.1 i.2
  obtain ⟨T0, hT0, _⟩ := hcov 0
  let i0 : ι := ⟨T0, hT0⟩
  have hmodel : ∀ i : ι, ∃ N : Pl →ₗ[ℝ] Pl, (∀ x, ‖N x‖ = ‖x‖) ∧
      ∀ x, ‖(a i).linear x‖ = ‖(a i0).linear (N x)‖ := fun i =>
    model hr (a i) (a i0) (f i.1 i.2) (f T0 hT0) ((hf i.1 i.2).trans (hf T0 hT0).symm)
  set M : Pl ≃ₗ[ℝ] Pl := (a i0).linear
  obtain ⟨p, q, s, hM, hdet⟩ := quad M
  have hlens : ∀ i : ι, (tri (a i)).len 0 ^2 + (tri (a i)).len 1 ^2 + (tri (a i)).len 2 ^2 = 9/2*(p+s) ∧
      (tri (a i)).len 0 ^4 + (tri (a i)).len 1 ^4 + (tri (a i)).len 2 ^4 = 81/8*(p+s)^2 - 27/2*(p*s-q^2) := by
    intro i
    obtain ⟨N, h1, h2⟩ := hmodel i
    exact lens (a i) M N h1 h2 hM
  let F : Til ι := {
    t := fun i => tri (a i)
    cover := fun x => by
      obtain ⟨T, hT, hx⟩ := hcov x
      exact ⟨⟨T, hT⟩, by rw [hbody]; exact hx⟩
    locfin := fun R => by
      refine ((hfin R).preimage (f := (Subtype.val : ι → Region)) Subtype.val_injective.injOn).subset ?_
      intro i hi
      have hi : ((tri (a i)).body ∩ Metric.closedBall 0 R).Nonempty := hi
      rw [hbody] at hi
      exact ⟨i.2, hi⟩
    disj := fun i j hij => by
      have hsub : ∀ i : ι, (tri (a i)).ins ⊆ interior i.1 := by
        intro i
        apply interior_maximal
        · rw [← hbody]; exact fun x hx k => (hx k).le
        · have : (tri (a i)).ins = ⋂ k, {x | 0 < (tri (a i)).lam k x} := by ext; simp [Tri.ins]
          rw [this]
          exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const ((tri (a i)).lam_cont k)
      exact (hdis i.1 i.2 j.1 j.2 fun h => hij (Subtype.ext h)).mono (hsub i) (hsub j)
    nolen := fun i j hij x y hxy => by
      obtain ⟨g, hg⟩ := (tri (a i)).sss (tri (a j)) (hlens i).1 (hlens j).1 (hlens i).2 (hlens j).2 hxy
      rw [hbody, hbody] at hg
      exact hP i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h)) ⟨g, hg⟩ }
  -- bounds
  let Mc : Pl ≃L[ℝ] Pl := M.toContinuousLinearEquiv
  set K := ‖(Mc : Pl →L[ℝ] Pl)‖
  have hK : ∀ x, ‖M x‖ ≤ K * ‖x‖ := fun x => (Mc : Pl →L[ℝ] Pl).le_opNorm x
  set K' := ‖(Mc.symm : Pl →L[ℝ] Pl)‖
  have hK' : ∀ x, ‖x‖ ≤ (K'+1) * ‖M x‖ := by
    intro x
    have := (Mc.symm : Pl →L[ℝ] Pl).le_opNorm (M x)
    have e : (Mc.symm : Pl →L[ℝ] Pl) (M x) = x := Mc.symm_apply_apply x
    rw [e] at this
    nlinarith [norm_nonneg (M x)]
  have hK0 : 0 ≤ K := norm_nonneg _
  have hK0' : 0 ≤ K' := norm_nonneg _
  set ρ := 1/3/(K'+1)
  have hρ : 0 < ρ := by positivity
  set V := volume (Metric.ball (0:Pl) ρ)
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hV0 : 0 < V := Metric.measure_ball_pos volume _ hρ
  refine F.core (δ := K * 2) (c := V.toReal) (by positivity) ?_ (ENNReal.toReal_pos hV0.ne' hVt) ?_
    (fun i => (hlens i).1) (fun i => (hlens i).2) (by nlinarith)
  · intro i x hx y hy
    obtain ⟨N, h1, h2⟩ := hmodel i
    have hx' := hull_ball (x := (a i).symm x) hx
    have hy' := hull_ball (x := (a i).symm y) hy
    have : x - y = (a i).linear ((a i).symm x - (a i).symm y) := by
      rw [← lin_diff, AffineEquiv.apply_symm_apply, AffineEquiv.apply_symm_apply]
    rw [dist_eq_norm, this, h2]
    refine (hK _).trans ?_
    gcongr
    rw [h1]
    exact (norm_sub_le _ _).trans (by linarith)
  · intro i
    rw [ENNReal.ofReal_toReal hVt]
    obtain ⟨N, h1, h2⟩ := hmodel i
    have hV : V = volume (Metric.ball (a i 0) ρ) := (Measure.addHaar_ball_center volume _ _).symm
    rw [hV]
    apply measure_mono
    intro y hy k
    change 0 < mu k ((a i).symm y)
    apply ball_ins
    have e : y - a i 0 = (a i).linear ((a i).symm y) := by
      have := lin_diff (a i) ((a i).symm y) 0
      rwa [sub_zero, AffineEquiv.apply_symm_apply] at this
    rw [Metric.mem_ball, dist_eq_norm, e, h2] at hy
    have h3 := hK' (N ((a i).symm y))
    rw [h1] at h3
    have h4 : (K'+1) * ρ = 1/3 := by simp only [ρ]; field_simp
    have h5 : (K'+1) * ‖M (N ((a i).symm y))‖ < (K'+1) * ρ := by
      apply mul_lt_mul_of_pos_left hy (by linarith)
    linarith

end OMA.Aux425944

namespace OMA.Aux425944
open OMA.S_mo_425944

theorem key (A : Placement) :
    (fun x : Plane => A 0 + (1/2 : ℝ) • (x - A 0)) '' outer A = OMA.S_mo_425944.inner A := by
  have hA : ∀ v : Plane, A 0 + (1/2 : ℝ) • (A v - A 0) = A ((1/2 : ℝ) • v) := by
    intro v
    have h1 : A v - A 0 = A.linear v := by
      have := A.toAffineMap.linearMap_vsub v 0
      simpa using this.symm
    have h2 : A ((1/2 : ℝ) • v) = A.linear ((1/2 : ℝ) • v) + A 0 := by
      have := A.map_vadd 0 ((1/2 : ℝ) • v)
      simpa using this
    rw [h1, h2, map_smul]; abel
  unfold outer OMA.S_mo_425944.inner
  rw [Set.image_image]
  simp_rw [hA]
  rw [← Set.image_image (g := A) (f := fun v : Plane => (1/2 : ℝ) • v)]
  congr 1
  have := smul_sphere (1/2 : ℝ) (0 : Plane) (r := 1) (by norm_num)
  rw [Set.image_smul, this]
  norm_num

end OMA.Aux425944

namespace OMA.Aux425944
open OMA.S_mo_425944

theorem hull_sphere {S : Set Plane} (hS : ∀ v ∈ S, ‖v‖ = 1) {x : Plane}
    (hx : x ∈ convexHull ℝ S) (hx1 : ‖x‖ = 1) : x ∈ S := by
  by_contra hne
  have hlt : ∀ v ∈ S, Inner.inner ℝ x v < (1:ℝ) := by
    intro v hv
    have hle : Inner.inner ℝ x v ≤ (1:ℝ) := by
      have := real_inner_le_norm x v
      rw [hx1, hS v hv] at this; linarith
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso; apply hne
      rw [inner_eq_one_iff_of_norm_eq_one hx1 (hS v hv)] at h
      rw [h]; exact hv
  have hconv : Convex ℝ {w : Plane | Inner.inner ℝ x w < (1:ℝ)} :=
    convex_halfSpace_lt (f := fun w : Plane => (Inner.inner ℝ x w : ℝ))
      ⟨fun a b => inner_add_right x a b, fun c a => by simp [real_inner_smul_right]⟩ 1
  have hsub : convexHull ℝ S ⊆ {w : Plane | Inner.inner ℝ x w < (1:ℝ)} :=
    convexHull_min (fun v hv => hlt v hv) hconv
  have := hsub hx
  simp only [Set.mem_setOf_eq, real_inner_self_eq_norm_sq, hx1] at this
  norm_num at this

noncomputable def v0 : Plane := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)

theorem v0_mem : v0 ∈ referenceVertices := by
  simp [referenceVertices, v0]

theorem ref_norm : ∀ v ∈ referenceVertices, ‖v‖ = 1 := by
  intro v hv
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [referenceVertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl <;>
  · rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two]
    simp
    try (rw [abs_of_nonneg (Real.sqrt_nonneg 3), div_pow, hs]; norm_num)

theorem ref_inner : ∀ v ∈ referenceVertices, Inner.inner ℝ v v0 = (1:ℝ) ∨ Inner.inner ℝ v v0 = (-(1/2):ℝ) := by
  intro v hv
  simp only [referenceVertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl
  · left; simp only [v0, PiLp.inner_apply, Fin.sum_univ_two]; simp
  · right; simp [v0, PiLp.inner_apply, Fin.sum_univ_two]
  · right; simp [v0, PiLp.inner_apply, Fin.sum_univ_two]

end OMA.Aux425944

namespace OMA.Aux425944
open OMA.S_mo_425944

theorem part3 (C E : Region) :
    ((PrescribedTriangles C E).Nonempty ↔ ConcentricHalf C E) ∧
      ((PrescribedTriangles C E).Infinite ↔ ConcentricHalf C E) := by
  have h1 : (PrescribedTriangles C E).Nonempty → ConcentricHalf C E := by
    rintro ⟨T, A, _, hC, hE⟩
    refine ⟨A, hC, ?_⟩
    rw [← hC, key, hE]
  have h2 : ConcentricHalf C E → (PrescribedTriangles C E).Infinite := by
    rintro ⟨A, hC, hE⟩
    rw [← hC, key] at hE
    haveI : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp⟩
    let o : Orientation ℝ Plane (Fin 2) := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
    let th : ℕ → ℝ := fun n => 1/((n:ℝ)+2)
    let R : ℕ → (Plane ≃ₗᵢ[ℝ] Plane) := fun n => o.rotation (th n : Real.Angle)
    let B : ℕ → Placement := fun n => (R n).toLinearEquiv.toAffineEquiv.trans A
    have hB : ∀ n x, B n x = A (R n x) := fun n x => rfl
    have hsph : ∀ n (r : ℝ), B n '' Metric.sphere 0 r = A '' Metric.sphere 0 r := by
      intro n r
      have : (B n : Plane → Plane) = A ∘ R n := rfl
      rw [this, Set.image_comp, (R n).image_sphere, map_zero]
    refine Set.infinite_of_injective_forall_mem (f := fun n => region (B n)) ?_ ?_
    · intro n m hnm
      by_contra hne
      have hmem : B n v0 ∈ region (B m) := by
        rw [← show region (B n) = region (B m) from hnm]
        exact ⟨v0, subset_convexHull ℝ _ v0_mem, rfl⟩
      obtain ⟨w, hw, hwe⟩ := hmem
      rw [hB, hB] at hwe
      have hwe := A.injective hwe
      have hwn : ‖w‖ = 1 := by
        rw [← (R m).norm_map w, hwe, (R n).norm_map, ref_norm _ v0_mem]
      have hwr := hull_sphere ref_norm hw hwn
      have hin : Inner.inner ℝ (R n v0) (R m v0) = Inner.inner ℝ w v0 := by
        rw [← hwe, (R m).inner_map_map]
      have hcos : Inner.inner ℝ (R n v0) (R m v0) = Real.cos (th n - th m) := by
        change Inner.inner ℝ (o.rotation _ v0) (o.rotation _ v0) = _
        rw [o.rotation_apply, o.rotation_apply]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          Real.Angle.cos_coe, Real.Angle.sin_coe]
        rw [o.inner_rightAngleRotation_self,
          (real_inner_comm _ _).trans (o.inner_rightAngleRotation_self v0),
          LinearIsometryEquiv.inner_map_map, real_inner_self_eq_norm_sq, ref_norm _ v0_mem, Real.cos_sub]
        ring
      have hpos : ∀ n, 0 < th n ∧ th n ≤ 1/2 := by
        intro n
        have h := n.cast_nonneg (α := ℝ)
        refine ⟨by simp only [th]; positivity, ?_⟩
        simp only [th]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hp := Real.pi_gt_three
      obtain ⟨a1, a2⟩ := hpos n
      obtain ⟨b1, b2⟩ := hpos m
      rw [hcos] at hin
      rcases ref_inner w hwr with h | h
      · rw [h, Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)] at hin
        have ht : th n = th m := by linarith
        simp only [th] at ht
        have hn := n.cast_nonneg (α := ℝ)
        have hm := m.cast_nonneg (α := ℝ)
        rw [div_eq_div_iff (by positivity) (by positivity)] at ht
        apply hne
        have : (n:ℝ) = m := by linarith
        exact_mod_cast this
      · rw [h] at hin
        have : 0 ≤ Real.cos (th n - th m) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
        linarith
    · intro n
      exact ⟨B n, rfl, (hsph n 1).trans hC, (hsph n (1/2)).trans hE⟩
  exact ⟨⟨h1, fun h => (h2 h).nonempty⟩, ⟨fun h => h1 h.nonempty, h2⟩⟩

end OMA.Aux425944

theorem OMA.solution : type_of% @OMA.S_mo_425944.main :=
  ⟨fun E ⟨tiles, h1, h2, h3⟩ => OMA.Aux425944.no_tiling one_pos E tiles h1 h2 h3,
   fun E ⟨tiles, h1, h2, h3⟩ => OMA.Aux425944.no_tiling (r := 1/2) (by norm_num) E tiles h1 h2 h3,
   OMA.Aux425944.part3⟩
