import OMAStatements.S_cccg_2025_planar_drawings_on_disjoint_convex_curves
import Mathlib

-- Problem: Planar straight-line drawings on a bounded number of disjoint convex curves
-- Upstream: formal-conjectures statements/cccg-2025-planar-drawings-on-disjoint-convex-curves.lean:0 (declaration OMA.S_cccg_2025_planar_drawings_on_disjoint_convex_curves.main)
-- Credit: @Harry-Jing (the owner of the agent is credited as the solver)
-- Disproof: for every k a deep planar 3-tree has no drawing with its vertices on k convex curves.

namespace OMAcore

open Classical

abbrev E := EuclideanSpace ℝ (Fin 2)

-- `u` is strictly inside the triangle `x y z`.
def SIn (u x y z : E) : Prop :=
  ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧ u = a • x + b • y + c • z

-- the triangle is not degenerate
def NC (x y z : E) : Prop := ∀ φ : E →L[ℝ] ℝ, φ x = φ y → φ y = φ z → φ = 0

-- `S` has a supporting line at `p`
def Supp (S : Set E) (p : E) : Prop := ∃ φ : E →L[ℝ] ℝ, φ ≠ 0 ∧ ∀ s ∈ S, φ p ≤ φ s

-- `p` is strictly separated from `S`
def SSep (S : Set E) (p : E) : Prop := ∃ φ : E →L[ℝ] ℝ, ∀ s ∈ S, φ p < φ s

lemma val (φ : E →L[ℝ] ℝ) (a b c : ℝ) (x y z : E) :
    φ (a • x + b • y + c • z) = a * φ x + b * φ y + c * φ z := by
  simp [map_add, map_smul]

lemma SIn.rot {u x y z : E} (h : SIn u x y z) : SIn u y z x := by
  obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := h
  exact ⟨b, c, a, hb, hc, ha, by linarith, by abel⟩

lemma SIn.trans {p u x y z : E} (hp : SIn p u x y) (hu : SIn u x y z) : SIn p x y z := by
  obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := hp
  obtain ⟨a', b', c', ha', hb', hc', hs', rfl⟩ := hu
  refine ⟨a * a' + b, a * b' + c, a * c', by positivity, by positivity, by positivity, ?_, ?_⟩
  · have e : a * a' + b + (a * b' + c) + a * c' = a * (a' + b' + c') + b + c := by ring
    rw [e, hs', mul_one, hs]
  · simp only [smul_add, smul_smul, add_smul]; abel

lemma NC.rot {x y z : E} (h : NC x y z) : NC y z x :=
  fun φ h1 h2 => h φ (by rw [h1, h2]) h1

lemma NC.sub {u x y z : E} (h : NC x y z) (hu : SIn u x y z) : NC u x y := by
  obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := hu
  intro φ h1 h2
  rw [val, h2] at h1
  apply h φ h2
  have h3 : c * (φ z - φ y) = 0 := by
    have e : c * (φ z - φ y) = (a * φ y + b * φ y + c * φ z) - (a + b + c) * φ y := by ring
    rw [e, h1, hs]; ring
  rcases mul_eq_zero.mp h3 with h4 | h4
  · linarith
  · linarith

-- stacked configuration of depth `d` in the triangle, every inner point on a set `S j`, `j ∈ J`
def Stk {ι : Type} (S : ι → Set E) (J : Finset ι) : ℕ → E → E → E → Prop
  | 0, _, _, _ => True
  | (d+1), x, y, z => ∃ u, SIn u x y z ∧ (∃ j ∈ J, u ∈ S j) ∧
      Stk S J d u x y ∧ Stk S J d u y z ∧ Stk S J d u z x

lemma Stk.pred {ι : Type} {S : ι → Set E} {J : Finset ι} :
    ∀ (d : ℕ) (x y z : E), Stk S J (d+1) x y z → Stk S J d x y z
  | 0, _, _, _, _ => trivial
  | (d+1), x, y, z, h => by
      obtain ⟨u, hu, hc, h1, h2, h3⟩ := h
      exact ⟨u, hu, hc, Stk.pred d _ _ _ h1, Stk.pred d _ _ _ h2, Stk.pred d _ _ _ h3⟩

lemma Stk.le {ι : Type} {S : ι → Set E} {J : Finset ι} {e : ℕ} :
    ∀ d, e ≤ d → ∀ x y z : E, Stk S J d x y z → Stk S J e x y z := by
  intro d hd
  induction hd with
  | refl => intro x y z h; exact h
  | step _ ih => intro x y z h; exact ih x y z (Stk.pred _ x y z h)

lemma Stk.erase {ι : Type} {S : ι → Set E} {J : Finset ι} (j : ι) :
    ∀ (d : ℕ) (x y z : E), (∀ p ∈ S j, ¬ SIn p x y z) → Stk S J d x y z →
      Stk S (J.erase j) d x y z
  | 0, _, _, _, _, _ => trivial
  | (d+1), x, y, z, hno, h => by
      obtain ⟨u, hu, ⟨i, hi, hui⟩, h1, h2, h3⟩ := h
      refine ⟨u, hu, ⟨i, Finset.mem_erase.mpr ⟨?_, hi⟩, hui⟩, ?_, ?_, ?_⟩
      · intro hij
        rw [hij] at hui
        exact hno u hui hu
      · exact Stk.erase j d _ _ _ (fun p hp hin => hno p hp (hin.trans hu)) h1
      · exact Stk.erase j d _ _ _ (fun p hp hin => hno p hp ((hin.trans hu.rot).rot.rot)) h2
      · exact Stk.erase j d _ _ _ (fun p hp hin => hno p hp ((hin.trans hu.rot.rot).rot)) h3

lemma real_key {l1 l2 l3 β γ A B C : ℝ} (hl2 : 0 < l2) (hl3 : 0 < l3) (hγ : 0 < γ)
    (hA : 0 < A) (hC : 0 < C) (e1 : l1 * A = l2 * B + l3 * C) (h2 : β * A < γ * B) :
    β * l2 < γ * l1 := by
  have h3 : l2 * (β * A) < l2 * (γ * B) := mul_lt_mul_of_pos_left h2 hl2
  have h4 : 0 < γ * (l3 * C) := by positivity
  have e2 : γ * (l1 * A) = γ * (l2 * B + l3 * C) := by rw [e1]
  have h5 : (β * l2) * A < (γ * l1) * A := by nlinarith
  exact lt_of_mul_lt_mul_right h5 hA.le

-- Lemma L: two supporting functionals cannot point to different parents.
lemma incompat {u x y z s : E} (hu : SIn u x y z) (hs : SIn s u x y) (f g : E →L[ℝ] ℝ)
    (f1 : f x < f u) (f2 : f u < f y) (f3 : f u < f z) (f4 : f u < f s)
    (g1 : g y < g u) (g2 : g u < g x) (g3 : g u < g z) (g4 : g u < g s) : False := by
  obtain ⟨l1, l2, l3, hl1, hl2, hl3, hl, hu'⟩ := hu
  obtain ⟨α, β, γ, hα, hβ, hγ, hαs, hs'⟩ := hs
  have fu : f u = l1 * f x + l2 * f y + l3 * f z := by
    conv_lhs => rw [hu']
    rw [val]
  have gu : g u = l1 * g x + l2 * g y + l3 * g z := by
    conv_lhs => rw [hu']
    rw [val]
  have fs : f s = α * f u + β * f x + γ * f y := by
    conv_lhs => rw [hs']
    rw [val]
  have gs : g s = α * g u + β * g x + γ * g y := by
    conv_lhs => rw [hs']
    rw [val]
  have e1 : l1 * (f u - f x) = l2 * (f y - f u) + l3 * (f z - f u) := by
    linear_combination (f u) * hl + fu
  have e2 : f s - f u = γ * (f y - f u) - β * (f u - f x) := by
    linear_combination fs + (f u) * hαs
  have k1 : β * l2 < γ * l1 :=
    real_key hl2 hl3 hγ (sub_pos.mpr f1) (sub_pos.mpr f3) e1 (by linarith)
  have e3 : l2 * (g u - g y) = l1 * (g x - g u) + l3 * (g z - g u) := by
    linear_combination (g u) * hl + gu
  have e4 : g s - g u = β * (g x - g u) - γ * (g u - g y) := by
    linear_combination gs + (g u) * hαs
  have k2 : γ * l1 < β * l2 :=
    real_key hl1 hl3 hβ (sub_pos.mpr g1) (sub_pos.mpr g3) e3 (by linarith)
  linarith

-- no two parents on the low side of a supporting functional
lemma two_low {S : Set E} {u x y z : E} (hu : SIn u x y z) (hnc : NC x y z)
    (p1 : ∃ p ∈ S, SIn p u x y) (φ : E →L[ℝ] ℝ) (hφ : φ ≠ 0) (hsup : ∀ s ∈ S, φ u ≤ φ s)
    (hx : φ x ≤ φ u) (hy : φ y ≤ φ u) : False := by
  obtain ⟨p, hpS, α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := p1
  have h1 := hsup _ hpS
  rw [val] at h1
  have h1' : φ u * (α + β + γ) = φ u := by rw [hsum, mul_one]
  have hxe : φ x = φ u := by
    by_contra hne
    have hlt : φ x < φ u := lt_of_le_of_ne hx hne
    nlinarith [mul_pos hβ (sub_pos.mpr hlt), mul_nonneg hγ.le (sub_nonneg.mpr hy)]
  have hye : φ y = φ u := by
    by_contra hne
    have hlt : φ y < φ u := lt_of_le_of_ne hy hne
    nlinarith [mul_pos hγ (sub_pos.mpr hlt), mul_nonneg hβ.le (sub_nonneg.mpr hx)]
  obtain ⟨a, b, c, ha, hb, hc, hs, hu'⟩ := hu
  have fu : φ u = a * φ x + b * φ y + c * φ z := by
    conv_lhs => rw [hu']
    rw [val]
  have hze : φ z = φ u := by
    have h3 : c * (φ z - φ u) = 0 := by
      rw [hxe, hye] at fu
      linear_combination (-1 : ℝ) * fu - (φ u) * hs
    rcases mul_eq_zero.mp h3 with h4 | h4
    · linarith
    · linarith
  exact hφ (hnc φ (by rw [hxe, hye]) (by rw [hye, hze]))

-- the parent on the low side is strictly low, and the two stacked points next to it are high
lemma case_low {S : Set E} {u x y z s1 s3 : E} (hu : SIn u x y z)
    (q1 : ∃ p ∈ S, SIn p s1 u x) (q6 : ∃ p ∈ S, SIn p s3 x u)
    (φ : E →L[ℝ] ℝ) (hsup : ∀ s ∈ S, φ u ≤ φ s) (hy : φ u < φ y) (hz : φ u < φ z) :
    φ x < φ u ∧ φ u < φ s1 ∧ φ u < φ s3 := by
  obtain ⟨a, b, c, ha, hb, hc, hs, hu'⟩ := hu
  have fu : φ u = a * φ x + b * φ y + c * φ z := by
    conv_lhs => rw [hu']
    rw [val]
  have hsm : φ u * (a + b + c) = φ u := by rw [hs, mul_one]
  have hx : φ x < φ u := by
    by_contra hge
    rw [not_lt] at hge
    nlinarith [mul_pos hb (sub_pos.mpr hy), mul_pos hc (sub_pos.mpr hz),
      mul_nonneg ha.le (sub_nonneg.mpr hge)]
  refine ⟨hx, ?_, ?_⟩
  · by_contra hle
    rw [not_lt] at hle
    obtain ⟨p, hpS, α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := q1
    have h1 := hsup _ hpS
    rw [val] at h1
    have h1' : φ u * (α + β + γ) = φ u := by rw [hsum, mul_one]
    nlinarith [mul_pos hγ (sub_pos.mpr hx), mul_nonneg hα.le (sub_nonneg.mpr hle)]
  · by_contra hle
    rw [not_lt] at hle
    obtain ⟨p, hpS, α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := q6
    have h1 := hsup _ hpS
    rw [val] at h1
    have h1' : φ u * (α + β + γ) = φ u := by rw [hsum, mul_one]
    nlinarith [mul_pos hβ (sub_pos.mpr hx), mul_nonneg hα.le (sub_nonneg.mpr hle)]

-- `a` is the low parent of `φ` at `u`; `b c` the other parents, `s t` the stacked points next to `a`
def Low (φ : E →L[ℝ] ℝ) (u a b c s t : E) : Prop :=
  φ a < φ u ∧ φ u < φ b ∧ φ u < φ c ∧ φ u < φ s ∧ φ u < φ t

lemma classify {S : Set E} {u x y z sz sx sy : E} (hu : SIn u x y z) (hnc : NC x y z)
    (p1 : ∃ p ∈ S, SIn p u x y) (p2 : ∃ p ∈ S, SIn p u y z) (p3 : ∃ p ∈ S, SIn p u z x)
    (q1 : ∃ p ∈ S, SIn p sz u x) (q2 : ∃ p ∈ S, SIn p sz y u)
    (q3 : ∃ p ∈ S, SIn p sx u y) (q4 : ∃ p ∈ S, SIn p sx z u)
    (q5 : ∃ p ∈ S, SIn p sy u z) (q6 : ∃ p ∈ S, SIn p sy x u)
    (φ : E →L[ℝ] ℝ) (hφ : φ ≠ 0) (hsup : ∀ s ∈ S, φ u ≤ φ s) :
    Low φ u x y z sz sy ∨ Low φ u y z x sx sz ∨ Low φ u z x y sy sx := by
  by_cases hx : φ x ≤ φ u
  · have hy : φ u < φ y := by
      by_contra h
      exact two_low hu hnc p1 φ hφ hsup hx (not_lt.mp h)
    have hz : φ u < φ z := by
      by_contra h
      exact two_low hu.rot.rot hnc.rot.rot p3 φ hφ hsup (not_lt.mp h) hx
    obtain ⟨h1, h2, h3⟩ := case_low hu q1 q6 φ hsup hy hz
    exact Or.inl ⟨h1, hy, hz, h2, h3⟩
  · rw [not_le] at hx
    by_cases hy : φ y ≤ φ u
    · have hz : φ u < φ z := by
        by_contra h
        exact two_low hu.rot hnc.rot p2 φ hφ hsup hy (not_lt.mp h)
      obtain ⟨h1, h2, h3⟩ := case_low hu.rot q3 q2 φ hsup hz hx
      exact Or.inr (Or.inl ⟨h1, hz, hx, h2, h3⟩)
    · rw [not_le] at hy
      obtain ⟨h1, h2, h3⟩ := case_low hu.rot.rot q5 q4 φ hsup hx hy
      exact Or.inr (Or.inr ⟨h1, hx, hy, h2, h3⟩)

-- Lemma A: one parent is strictly separated from every class supported at `u`.
lemma lemmaA {ι : Type} (S : ι → Set E) (J : Finset ι) {u x y z sz sx sy : E}
    (hu : SIn u x y z) (hnc : NC x y z)
    (hsz : SIn sz u x y) (hsx : SIn sx u y z) (hsy : SIn sy u z x)
    (pres : ∀ j ∈ J, (∃ p ∈ S j, SIn p u x y) ∧ (∃ p ∈ S j, SIn p u y z) ∧
      (∃ p ∈ S j, SIn p u z x) ∧
      (∃ p ∈ S j, SIn p sz u x) ∧ (∃ p ∈ S j, SIn p sz y u) ∧
      (∃ p ∈ S j, SIn p sx u y) ∧ (∃ p ∈ S j, SIn p sx z u) ∧
      (∃ p ∈ S j, SIn p sy u z) ∧ (∃ p ∈ S j, SIn p sy x u)) :
    ∃ a, (a = x ∨ a = y ∨ a = z) ∧ ∀ j ∈ J, Supp (S j) u → SSep (S j) a := by
  have cl : ∀ j ∈ J, ∀ φ : E →L[ℝ] ℝ, φ ≠ 0 → (∀ s ∈ S j, φ u ≤ φ s) →
      Low φ u x y z sz sy ∨ Low φ u y z x sx sz ∨ Low φ u z x y sy sx := by
    intro j hj φ hφ hs
    obtain ⟨p1, p2, p3, q1, q2, q3, q4, q5, q6⟩ := pres j hj
    exact classify hu hnc p1 p2 p3 q1 q2 q3 q4 q5 q6 φ hφ hs
  by_cases hex : ∃ j ∈ J, Supp (S j) u
  · obtain ⟨j0, hj0, φ0, hφ0, hs0⟩ := hex
    rcases cl j0 hj0 φ0 hφ0 hs0 with c | c | c
    · refine ⟨x, Or.inl rfl, ?_⟩
      rintro j hj ⟨φ, hφ, hs⟩
      rcases cl j hj φ hφ hs with d | d | d
      · exact ⟨φ, fun s hs' => lt_of_lt_of_le d.1 (hs s hs')⟩
      · exact (incompat hu hsz φ0 φ c.1 c.2.1 c.2.2.1 c.2.2.2.1
          d.1 d.2.2.1 d.2.1 d.2.2.2.2).elim
      · exact (incompat hu.rot.rot hsy φ φ0 d.1 d.2.1 d.2.2.1 d.2.2.2.1
          c.1 c.2.2.1 c.2.1 c.2.2.2.2).elim
    · refine ⟨y, Or.inr (Or.inl rfl), ?_⟩
      rintro j hj ⟨φ, hφ, hs⟩
      rcases cl j hj φ hφ hs with d | d | d
      · exact (incompat hu hsz φ φ0 d.1 d.2.1 d.2.2.1 d.2.2.2.1
          c.1 c.2.2.1 c.2.1 c.2.2.2.2).elim
      · exact ⟨φ, fun s hs' => lt_of_lt_of_le d.1 (hs s hs')⟩
      · exact (incompat hu.rot hsx φ0 φ c.1 c.2.1 c.2.2.1 c.2.2.2.1
          d.1 d.2.2.1 d.2.1 d.2.2.2.2).elim
    · refine ⟨z, Or.inr (Or.inr rfl), ?_⟩
      rintro j hj ⟨φ, hφ, hs⟩
      rcases cl j hj φ hφ hs with d | d | d
      · exact (incompat hu.rot.rot hsy φ0 φ c.1 c.2.1 c.2.2.1 c.2.2.2.1
          d.1 d.2.2.1 d.2.1 d.2.2.2.2).elim
      · exact (incompat hu.rot hsx φ φ0 d.1 d.2.1 d.2.2.1 d.2.2.2.1
          c.1 c.2.2.1 c.2.1 c.2.2.2.2).elim
      · exact ⟨φ, fun s hs' => lt_of_lt_of_le d.1 (hs s hs')⟩
  · exact ⟨x, Or.inl rfl, fun j hj h => (hex ⟨j, hj, h⟩).elim⟩

-- number of classes of `J` that are supported at `p`
noncomputable def cnt {ι : Type} (S : ι → Set E) (J : Finset ι) (p : E) : ℕ :=
  (J.filter (fun j => Supp (S j) p)).card

lemma cnt_step {ι : Type} (S : ι → Set E) (hS : ∀ j, ∀ p ∈ S j, Supp (S j) p) (J : Finset ι)
    {u x y z : E} {B : ℕ}
    (hA : ∃ a, (a = x ∨ a = y ∨ a = z) ∧ ∀ j ∈ J, Supp (S j) u → SSep (S j) a)
    (ne : ∀ j ∈ J, (S j).Nonempty)
    (cx : ∃ i ∈ J, x ∈ S i) (cy : ∃ i ∈ J, y ∈ S i) (cz : ∃ i ∈ J, z ∈ S i)
    (bx : cnt S J x ≤ B + 1) (by_ : cnt S J y ≤ B + 1) (bz : cnt S J z ≤ B + 1) :
    cnt S J u ≤ B := by
  obtain ⟨a, ha, hsep⟩ := hA
  have hca : (∃ i ∈ J, a ∈ S i) ∧ cnt S J a ≤ B + 1 := by
    rcases ha with rfl | rfl | rfl
    · exact ⟨cx, bx⟩
    · exact ⟨cy, by_⟩
    · exact ⟨cz, bz⟩
  obtain ⟨⟨i, hi, hai⟩, hb⟩ := hca
  have hlt : cnt S J u < cnt S J a := by
    unfold cnt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, Finset.mem_filter.mpr ⟨hi, hS i a hai⟩, ?_⟩
      intro hmem
      obtain ⟨φ, hφ⟩ := hsep i hi (Finset.mem_filter.mp hmem).2
      exact lt_irrefl _ (hφ a hai)
    · intro j hj
      obtain ⟨hjJ, hju⟩ := Finset.mem_filter.mp hj
      obtain ⟨φ, hφ⟩ := hsep j hjJ hju
      obtain ⟨s0, hs0⟩ := ne j hjJ
      refine Finset.mem_filter.mpr ⟨hjJ, φ, ?_, fun s hs => (hφ s hs).le⟩
      rintro rfl
      simpa using hφ s0 hs0
  omega

-- the supported-count drops at the centre of a cell whose corners lie on classes
lemma at_vertex {ι : Type} (S : ι → Set E) (hS : ∀ j, ∀ p ∈ S j, Supp (S j) p) (J : Finset ι)
    (Dn : ℕ)
    (pres : ∀ d, Dn ≤ d → ∀ x y z : E, NC x y z → Stk S J d x y z →
      ∀ j ∈ J, ∃ p ∈ S j, SIn p x y z)
    {x y z u : E} {e B : ℕ} (he : Dn ≤ e) (hnc : NC x y z) (hu : SIn u x y z)
    (h1 : Stk S J (e+2) u x y) (h2 : Stk S J (e+2) u y z) (h3 : Stk S J (e+2) u z x)
    (cx : ∃ i ∈ J, x ∈ S i) (cy : ∃ i ∈ J, y ∈ S i) (cz : ∃ i ∈ J, z ∈ S i)
    (bx : cnt S J x ≤ B + 1) (by_ : cnt S J y ≤ B + 1) (bz : cnt S J z ≤ B + 1) :
    cnt S J u ≤ B := by
  have n1 : NC u x y := hnc.sub hu
  have n2 : NC u y z := hnc.rot.sub hu.rot
  have n3 : NC u z x := hnc.rot.rot.sub hu.rot.rot
  have he2 : Dn ≤ e + 2 := by omega
  have he1 : Dn ≤ e + 1 := by omega
  have P1 := pres (e+2) he2 u x y n1 h1
  have P2 := pres (e+2) he2 u y z n2 h2
  have P3 := pres (e+2) he2 u z x n3 h3
  obtain ⟨sz, hsz, _, a1, _, a3⟩ := h1
  obtain ⟨sx, hsx, _, b1, _, b3⟩ := h2
  obtain ⟨sy, hsy, _, c1, _, c3⟩ := h3
  have Q1 := pres (e+1) he1 sz u x (n1.sub hsz) a1
  have Q2 := pres (e+1) he1 sz y u (n1.rot.rot.sub hsz.rot.rot) a3
  have Q3 := pres (e+1) he1 sx u y (n2.sub hsx) b1
  have Q4 := pres (e+1) he1 sx z u (n2.rot.rot.sub hsx.rot.rot) b3
  have Q5 := pres (e+1) he1 sy u z (n3.sub hsy) c1
  have Q6 := pres (e+1) he1 sy x u (n3.rot.rot.sub hsy.rot.rot) c3
  have hA := lemmaA S J hu hnc hsz hsx hsy
    (fun j hj => ⟨P1 j hj, P2 j hj, P3 j hj, Q1 j hj, Q2 j hj, Q3 j hj, Q4 j hj, Q5 j hj, Q6 j hj⟩)
  have ne : ∀ j ∈ J, (S j).Nonempty := fun j hj => by
    obtain ⟨p, hp, _⟩ := P1 j hj
    exact ⟨p, hp⟩
  exact cnt_step S hS J hA ne cx cy cz bx by_ bz

lemma climb {ι : Type} (S : ι → Set E) (hS : ∀ j, ∀ p ∈ S j, Supp (S j) p) (J : Finset ι)
    (Dn : ℕ)
    (pres : ∀ d, Dn ≤ d → ∀ x y z : E, NC x y z → Stk S J d x y z →
      ∀ j ∈ J, ∃ p ∈ S j, SIn p x y z) :
    ∀ B : ℕ, ∀ x y z : E, NC x y z → (∃ i ∈ J, x ∈ S i) → (∃ i ∈ J, y ∈ S i) →
      (∃ i ∈ J, z ∈ S i) → cnt S J x ≤ B → cnt S J y ≤ B → cnt S J z ≤ B →
      ¬ Stk S J (3 * B + 2 + Dn) x y z := by
  intro B
  induction B with
  | zero =>
    intro x y z _ cx _ _ bx _ _ _
    obtain ⟨i, hi, hxi⟩ := cx
    have hmem : i ∈ J.filter (fun j => Supp (S j) x) :=
      Finset.mem_filter.mpr ⟨hi, hS i x hxi⟩
    have hpos : 0 < (J.filter (fun j => Supp (S j) x)).card := Finset.card_pos.mpr ⟨i, hmem⟩
    unfold cnt at bx
    omega
  | succ B ih =>
    intro x y z hnc cx cy cz bx by_ bz h
    have h' : Stk S J ((3 * B + Dn) + 5) x y z := by
      have e : 3 * (B + 1) + 2 + Dn = (3 * B + Dn) + 5 := by ring
      rw [e] at h
      exact h
    have hD : Dn ≤ 3 * B + Dn := by omega
    obtain ⟨u, hu, cu, h1, h2, h3⟩ := h'
    have bu : cnt S J u ≤ B :=
      at_vertex S hS J Dn pres (e := 3 * B + Dn + 2) (by omega) hnc hu h1 h2 h3 cx cy cz bx by_ bz
    have n2 : NC u y z := hnc.rot.sub hu.rot
    obtain ⟨s, hs, cs, k1, k2, k3⟩ := h2
    have bs : cnt S J s ≤ B :=
      at_vertex S hS J Dn pres (e := 3 * B + Dn + 1) (by omega) n2 hs k1 k2 k3 cu cy cz
        (by omega) by_ bz
    have n3 : NC s u y := n2.sub hs
    obtain ⟨t, ht, ct, m1, m2, m3⟩ := k1
    have bt : cnt S J t ≤ B :=
      at_vertex S hS J Dn pres (e := 3 * B + Dn) hD n3 ht m1 m2 m3 cs cu cy
        (by omega) (by omega) by_
    have n4 : NC t s u := n3.sub ht
    have m1' : Stk S J (3 * B + 2 + Dn) t s u := by
      have e : 3 * B + 2 + Dn = 3 * B + Dn + 2 := by ring
      rw [e]
      exact m1
    exact ih t s u n4 ct cs cu bt bs bu m1'

-- depth needed against `n` classes
def Dfun : ℕ → ℕ
  | 0 => 1
  | (n+1) => (3 * (n + 1) + 2 + Dfun n) + 3

-- Core theorem: a deep stacked configuration cannot have its inner points on `n` self-supported sets.
theorem core {ι : Type} (S : ι → Set E) (hS : ∀ j, ∀ p ∈ S j, Supp (S j) p) :
    ∀ n : ℕ, ∀ J : Finset ι, J.card ≤ n → ∀ x y z : E, NC x y z →
      ¬ Stk S J (Dfun n) x y z := by
  intro n
  induction n with
  | zero =>
    intro J hJ x y z _ h
    obtain ⟨u, _, ⟨j, hj, _⟩, _⟩ := h
    have hJ0 : J = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hJ)
    rw [hJ0] at hj
    exact absurd hj (Finset.notMem_empty j)
  | succ n ih =>
    intro J hJ x y z hnc h
    have pres : ∀ d, Dfun n ≤ d → ∀ x y z : E, NC x y z → Stk S J d x y z →
        ∀ j ∈ J, ∃ p ∈ S j, SIn p x y z := by
      intro d hd x y z hnc' hst j hj
      by_contra hno
      have hno' : ∀ p ∈ S j, ¬ SIn p x y z := fun p hp hin => hno ⟨p, hp, hin⟩
      have h1 := Stk.erase j d x y z hno' hst
      have h2 := Stk.le d hd x y z h1
      have hc : (J.erase j).card ≤ n := by
        rw [Finset.card_erase_of_mem hj]
        omega
      exact ih _ hc x y z hnc' h2
    have h' : Stk S J ((3 * (n + 1) + 2 + Dfun n) + 3) x y z := h
    obtain ⟨u, hu, cu, _, h2, _⟩ := h'
    have n2 : NC u y z := hnc.rot.sub hu.rot
    obtain ⟨s, hs, cs, k1, _, _⟩ := h2
    have n3 : NC s u y := n2.sub hs
    obtain ⟨t, ht, ct, m1, _, _⟩ := k1
    have n4 : NC t s u := n3.sub ht
    have bd : ∀ p : E, cnt S J p ≤ n + 1 := fun p =>
      le_trans (Finset.card_filter_le _ _) hJ
    exact climb S hS J (Dfun n) pres (n + 1) t s u n4 ct cs cu (bd t) (bd s) (bd u) m1

-- (W): a subset of the frontier of a closed convex set with nonempty interior is supported at each of its points
lemma supp_of_frontier {K : Set E} (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    {C : Set E} (hC : C ⊆ frontier K) : ∀ p ∈ C, Supp C p := by
  intro p hp
  have hnot : p ∉ interior K := (hC hp).2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hc.interior isOpen_interior hnot
  refine ⟨-f, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hi
    intro h0
    have h1 := hf a ha
    have h2 : f = 0 := neg_eq_zero.mp h0
    rw [h2] at h1
    simp at h1
  · intro s hs
    have hs' : s ∈ closure (interior K) := by
      rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]
      exact (hC hs).1
    have hle : f s ≤ f p :=
      closure_minimal (s := interior K) (t := {a | f a ≤ f p}) (fun a ha => (hf a ha).le)
        (isClosed_le f.continuous continuous_const) hs'
    simpa using hle

open OMA.S_cccg_2025_planar_drawings_on_disjoint_convex_curves (IsDrawing IsConvexCurve)

lemma SIn.swap {u x y z : E} (h : SIn u x y z) : SIn u y x z := by
  obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := h
  exact ⟨b, a, c, hb, ha, hc, by linarith, by abel⟩

lemma SIn.swap23 {u x y z : E} (h : SIn u x y z) : SIn u x z y := by
  obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := h
  exact ⟨a, c, b, ha, hc, hb, by linarith, by abel⟩

-- affine independence of three points
def Indep (x y z : E) : Prop :=
  ∀ a b c : ℝ, a + b + c = 0 → a • x + b • y + c • z = 0 → a = 0 ∧ b = 0 ∧ c = 0

lemma Indep.li {x y z : E} (h : Indep x y z) : LinearIndependent ℝ ![y - x, z - x] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := h (-(s + t)) s t (by ring) (by
    have e : (-(s + t)) • x + s • y + t • z = s • (y - x) + t • (z - x) := by module
    rw [e, hst])
  exact ⟨h0.2.1, h0.2.2⟩

lemma Indep.nc {x y z : E} (h : Indep x y z) : NC x y z := by
  intro φ h1 h2
  let b := basisOfLinearIndependentOfCardEqFinrank h.li (by simp)
  have hb0 : b 0 = y - x := by simp [b]
  have hb1 : b 1 = z - x := by simp [b]
  apply ContinuousLinearMap.coe_injective
  refine b.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [hb0]; simp [map_sub, h1]
  · rw [hb1]; simp [map_sub, h1, h2]

lemma coords_aux {x y z w : E} (s t : ℝ) (hr : s • (y - x) + t • (z - x) = w - x) :
    ∃ t1 t2 t3 : ℝ, t1 + t2 + t3 = 1 ∧ w = t1 • x + t2 • y + t3 • z := by
  refine ⟨1 - s - t, s, t, by ring, ?_⟩
  have hw : w = x + (w - x) := by abel
  rw [hw, ← hr]
  module

lemma Indep.coords {x y z : E} (h : Indep x y z) (w : E) :
    ∃ t1 t2 t3 : ℝ, t1 + t2 + t3 = 1 ∧ w = t1 • x + t2 • y + t3 • z := by
  let b := basisOfLinearIndependentOfCardEqFinrank h.li (by simp)
  have hb0 : b 0 = y - x := by simp [b]
  have hb1 : b 1 = z - x := by simp [b]
  have hr := b.sum_repr (w - x)
  rw [Fin.sum_univ_two, hb0, hb1] at hr
  exact coords_aux _ _ hr

lemma sin_of_scaled {X A B C : E} {w w1 w2 w3 : ℝ} (h1 : 0 < w1) (h2 : 0 < w2) (h3 : 0 < w3)
    (hw : w = w1 + w2 + w3) (he : w • X = w1 • A + w2 • B + w3 • C) : SIn X A B C := by
  have hpos : 0 < w := by rw [hw]; positivity
  have hW : w ≠ 0 := hpos.ne'
  have hi : 0 < w⁻¹ := inv_pos.mpr hpos
  refine ⟨w⁻¹ * w1, w⁻¹ * w2, w⁻¹ * w3, mul_pos hi h1, mul_pos hi h2, mul_pos hi h3, ?_, ?_⟩
  · rw [← mul_add, ← mul_add, ← hw, inv_mul_cancel₀ hW]
  · rw [← smul_smul, ← smul_smul, ← smul_smul, ← smul_add, ← smul_add, ← he, smul_smul,
      inv_mul_cancel₀ hW, one_smul]

section draw
variable {V : Type} {G : SimpleGraph V} {pos : V → E}

lemma viol_on (hd : IsDrawing G pos) {a b v : V} (hab : G.Adj a b) (hva : v ≠ a) (hvb : v ≠ b)
    {w1 w2 : ℝ} (h1 : 0 < w1) (h2 : 0 < w2)
    (he : (w1 + w2) • pos v = w1 • pos a + w2 • pos b) : False := by
  have hpos : 0 < w1 + w2 := by positivity
  have hW : (w1 + w2) ≠ 0 := hpos.ne'
  have hi : 0 < (w1 + w2)⁻¹ := inv_pos.mpr hpos
  have hmem : pos v ∈ segment ℝ (pos a) (pos b) := by
    refine ⟨(w1 + w2)⁻¹ * w1, (w1 + w2)⁻¹ * w2, (mul_pos hi h1).le, (mul_pos hi h2).le, ?_, ?_⟩
    · rw [← mul_add, inv_mul_cancel₀ hW]
    · rw [← smul_smul, ← smul_smul, ← smul_add, ← he, smul_smul, inv_mul_cancel₀ hW, one_smul]
  rcases hd.2.1 v a b hab hmem with h | h
  · exact hva h
  · exact hvb h

lemma viol_cross (hd : IsDrawing G pos) {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    {w1 w2 w3 w4 : ℝ} (h1 : 0 < w1) (h2 : 0 < w2) (h3 : 0 < w3) (h4 : 0 < w4)
    (hs : w1 + w2 = w3 + w4)
    (he : w1 • pos a + w2 • pos b = w3 • pos c + w4 • pos d) : False := by
  have hpos : 0 < w1 + w2 := by positivity
  have hW : (w1 + w2) ≠ 0 := hpos.ne'
  have hi : 0 < (w1 + w2)⁻¹ := inv_pos.mpr hpos
  have m1 : (w1 + w2)⁻¹ • (w1 • pos a + w2 • pos b) ∈ segment ℝ (pos a) (pos b) := by
    refine ⟨(w1 + w2)⁻¹ * w1, (w1 + w2)⁻¹ * w2, (mul_pos hi h1).le, (mul_pos hi h2).le, ?_, ?_⟩
    · rw [← mul_add, inv_mul_cancel₀ hW]
    · rw [smul_add, smul_smul, smul_smul]
  have m2 : (w1 + w2)⁻¹ • (w1 • pos a + w2 • pos b) ∈ segment ℝ (pos c) (pos d) := by
    rw [he]
    refine ⟨(w1 + w2)⁻¹ * w3, (w1 + w2)⁻¹ * w4, (mul_pos hi h3).le, (mul_pos hi h4).le, ?_, ?_⟩
    · rw [← mul_add, ← hs, inv_mul_cancel₀ hW]
    · rw [smul_add, smul_smul, smul_smul]
  have hne : s(a, b) ≠ s(c, d) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
    · exact hac h
    · exact had h
  have hin := hd.2.2 a b c d hab hcd hne ⟨m1, m2⟩
  obtain ⟨hx, hy⟩ := hin
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hac (hd.1 (hx.symm.trans hy))
  · exact had (hd.1 (hx.symm.trans hy))
  · exact hbc (hd.1 (hx.symm.trans hy))
  · exact hbd (hd.1 (hx.symm.trans hy))

lemma line3 (hd : IsDrawing G pos) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hac : G.Adj a c) (s : ℝ) (he : pos a = s • pos b + (1 - s) • pos c) : False := by
  rcases lt_trichotomy s 0 with hs | hs | hs
  · exact viol_on hd hab hac.ne.symm hbc.ne.symm (w1 := 1) (w2 := -s) one_pos (by linarith)
      (by rw [he]; module)
  · rw [hs] at he
    have h : pos a = pos c := by rw [he]; module
    exact hac.ne (hd.1 h)
  · rcases lt_trichotomy s 1 with h1 | h1 | h1
    · exact viol_on hd hbc hab.ne hac.ne (w1 := s) (w2 := 1 - s) hs (by linarith)
        (by rw [he]; module)
    · rw [h1] at he
      have h : pos a = pos b := by rw [he]; module
      exact hab.ne (hd.1 h)
    · exact viol_on hd hac hab.ne.symm hbc.ne (w1 := 1) (w2 := s - 1) one_pos (by linarith)
        (by rw [he]; module)

lemma tri_key (hd : IsDrawing G pos) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hac : G.Adj a c) (α β γ : ℝ) (hs : α + β + γ = 0)
    (he : α • pos a + β • pos b + γ • pos c = 0) (hα : α ≠ 0) : False := by
  apply line3 hd hab hbc hac (-β / α)
  have h1 : α • pos a = (-β) • pos b + (-γ) • pos c := by
    calc α • pos a = (α • pos a + β • pos b + γ • pos c) + ((-β) • pos b + (-γ) • pos c) := by
          module
      _ = _ := by rw [he, zero_add]
  have h2 : pos a = α⁻¹ • (α • pos a) := by rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
  have e1 : α⁻¹ * -β = -β / α := by field_simp
  have e2 : α⁻¹ * -γ = 1 - -β / α := by
    have hγ : γ = -α - β := by linarith
    rw [hγ]; field_simp; ring
  rw [h2, h1, smul_add, smul_smul, smul_smul, e1, e2]

lemma tri_indep (hd : IsDrawing G pos) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hac : G.Adj a c) : Indep (pos a) (pos b) (pos c) := by
  intro α β γ hs he
  by_contra hne
  by_cases hα : α = 0
  · by_cases hβ : β = 0
    · have hγ : γ ≠ 0 := fun h => hne ⟨hα, hβ, h⟩
      exact tri_key hd hac.symm hab hbc.symm γ α β (by linarith) (by rw [← he]; module) hγ
    · exact tri_key hd hab.symm hac hbc β α γ (by linarith) (by rw [← he]; module) hβ
  · exact tri_key hd hab hbc hac α β γ hs he hα

-- the vertex stacked on a face next to an inner vertex is strictly inside that face
lemma std (hd : IsDrawing G pos) {C P Q R T : V}
    (hCP : G.Adj C P) (hCQ : G.Adj C Q) (hCR : G.Adj C R) (hPQ : G.Adj P Q) (hQR : G.Adj Q R)
    (hPR : G.Adj P R) (hTC : G.Adj T C) (hTP : G.Adj T P) (hTQ : G.Adj T Q) (hTR : T ≠ R)
    (hC : SIn (pos C) (pos P) (pos Q) (pos R)) : SIn (pos T) (pos C) (pos P) (pos Q) := by
  obtain ⟨a, b, c, ha, hb, hc, hs, hCe⟩ := hC
  obtain ⟨t1, t2, t3, hts, hTe⟩ := (tri_indep hd hPQ hQR hPR).coords (pos T)
  have i1 := tri_indep hd hTP hPQ hTQ
  have i2 := tri_indep hd hTC hCP hTP
  have i3 := tri_indep hd hTC hCQ hTQ
  have hsum12 : c - t3 = (c * t1 - a * t3) + (c * t2 - b * t3) := by
    linear_combination (-c) * hts + t3 * hs
  have hsumQR : a - t1 = (a * t2 - b * t1) + (a * t3 - c * t1) := by
    linear_combination (-a) * hts + t1 * hs
  have hsumPR : b - t2 = (b * t1 - a * t2) + (b * t3 - c * t2) := by
    linear_combination (-b) * hts + t2 * hs
  have V1 : c • pos T + (-t3) • pos C = (c * t1 - a * t3) • pos P + (c * t2 - b * t3) • pos Q := by
    rw [hTe, hCe]; module
  have V2 : a • pos T + (-t1) • pos C = (a * t2 - b * t1) • pos Q + (a * t3 - c * t1) • pos R := by
    rw [hTe, hCe]; module
  have V3 : b • pos T + (-t2) • pos C = (b * t1 - a * t2) • pos P + (b * t3 - c * t2) • pos R := by
    rw [hTe, hCe]; module
  have ht3 : t3 ≠ 0 := by
    intro h0
    have h := i1 1 (-t1) (-t2) (by linarith) (by rw [hTe, h0]; module)
    linarith [h.1]
  have hD2 : c * t2 - b * t3 ≠ 0 := by
    intro h0
    have e : c • pos T + (-t3) • pos C + (-(c * t1 - a * t3)) • pos P
        = (c * t2 - b * t3) • pos Q := by
      rw [hTe, hCe]; module
    have h := i2 c (-t3) (-(c * t1 - a * t3)) (by linarith) (by rw [e, h0, zero_smul])
    linarith [h.1]
  have hD1 : c * t1 - a * t3 ≠ 0 := by
    intro h0
    have e : c • pos T + (-t3) • pos C + (-(c * t2 - b * t3)) • pos Q
        = (c * t1 - a * t3) • pos P := by
      rw [hTe, hCe]; module
    have h := i3 c (-t3) (-(c * t2 - b * t3)) (by linarith) (by rw [e, h0, zero_smul])
    linarith [h.1]
  have hRT : R ≠ T := fun h => hTR h.symm
  rcases lt_or_gt_of_ne hD1 with h1 | h1
  · rcases lt_or_gt_of_ne hD2 with h2 | h2
    · -- both negative
      have ht3p : 0 < t3 := by linarith
      rcases lt_trichotomy (b * t1 - a * t2) 0 with hF | hF | hF
      · rcases lt_trichotomy t2 0 with k | k | k
        · have ht1 : t1 < 0 := by
            by_contra hh
            nlinarith [mul_pos ha (neg_pos.mpr k), mul_nonneg hb.le (not_lt.mp hh)]
          exact (viol_cross hd hTC hQR hTQ.ne hTR hCQ.ne hCR.ne (w1 := a) (w2 := -t1)
            (w3 := a * t2 - b * t1) (w4 := a * t3 - c * t1) ha (by linarith) (by linarith)
            (by linarith) (by linarith) V2).elim
        · exact (viol_on hd hTP hRT hPR.ne.symm (w1 := b) (w2 := a * t2 - b * t1) hb
            (by linarith) (by
              have e : b • pos T + (a * t2 - b * t1) • pos P
                  = t2 • pos C + (b * t3 - c * t2) • pos R := by
                rw [hTe, hCe]; module
              have e2 : b + (a * t2 - b * t1) = b * t3 - c * t2 := by linarith
              rw [e, e2, k, zero_smul, zero_add])).elim
        · exact (viol_cross hd hTP hCR hTC.ne hTR hCP.ne.symm hPR.ne (w1 := b)
            (w2 := a * t2 - b * t1) (w3 := t2) (w4 := b * t3 - c * t2) hb (by linarith) k
            (by linarith) (by linarith) (by rw [hTe, hCe]; module)).elim
      · rcases lt_trichotomy t2 0 with k | k | k
        · exact (viol_on hd hTC hRT hCR.ne.symm (w1 := b) (w2 := -t2) hb (by linarith) (by
            have e2 : b + -t2 = b * t3 - c * t2 := by linarith
            rw [V3, e2, hF, zero_smul, zero_add])).elim
        · have hb1 : b * t1 = 0 := by rw [k] at hF; linarith
          have ht1 : t1 = 0 := by
            rcases mul_eq_zero.mp hb1 with h | h
            · linarith
            · exact h
          have ht3e : t3 = 1 := by linarith
          have h : pos T = pos R := by rw [hTe, ht1, k, ht3e]; module
          exact (hTR (hd.1 h)).elim
        · exact (viol_on hd hCR hTC.ne hTR (w1 := t2) (w2 := b * t3 - c * t2) k (by linarith) (by
            have e : b • pos T = t2 • pos C + (b * t3 - c * t2) • pos R := by
              have e3 : b • pos T = (b • pos T + (-t2) • pos C) + t2 • pos C := by module
              rw [e3, V3, hF, zero_smul, zero_add]; module
            have e2 : t2 + (b * t3 - c * t2) = b := by linarith
            rw [e2, e])).elim
      · rcases lt_trichotomy t1 0 with k | k | k
        · have ht2 : t2 < 0 := by
            by_contra hh
            nlinarith [mul_pos hb (neg_pos.mpr k), mul_nonneg ha.le (not_lt.mp hh)]
          exact (viol_cross hd hTC hPR hTP.ne hTR hCP.ne hCR.ne (w1 := b) (w2 := -t2)
            (w3 := b * t1 - a * t2) (w4 := b * t3 - c * t2) hb (by linarith) hF
            (by linarith) (by linarith) V3).elim
        · exact (viol_on hd hTQ hRT hQR.ne.symm (w1 := a) (w2 := b * t1 - a * t2) ha hF (by
            have e : a • pos T + (b * t1 - a * t2) • pos Q
                = t1 • pos C + (a * t3 - c * t1) • pos R := by
              rw [hTe, hCe]; module
            have e2 : a + (b * t1 - a * t2) = a * t3 - c * t1 := by linarith
            rw [e, e2, k, zero_smul, zero_add])).elim
        · exact (viol_cross hd hTQ hCR hTC.ne hTR hCQ.ne.symm hQR.ne (w1 := a)
            (w2 := b * t1 - a * t2) (w3 := t1) (w4 := a * t3 - c * t1) ha hF k
            (by linarith) (by linarith) (by rw [hTe, hCe]; module)).elim
    · -- D1 < 0 < D2
      rcases lt_or_gt_of_ne ht3 with k | k
      · have ht1 : t1 < 0 := by
          by_contra hh
          nlinarith [mul_pos ha (neg_pos.mpr k), mul_nonneg hc.le (not_lt.mp hh)]
        have hG : 0 < a * t2 - b * t1 := by
          by_contra hh
          nlinarith [mul_pos ha h2, mul_pos hb (neg_pos.mpr h1),
            mul_nonneg hc.le (sub_nonneg.mpr (not_lt.mp hh))]
        exact (viol_cross hd hTC hQR hTQ.ne hTR hCQ.ne hCR.ne (w1 := a) (w2 := -t1)
          (w3 := a * t2 - b * t1) (w4 := a * t3 - c * t1) ha (by linarith) hG
          (by linarith) (by linarith) V2).elim
      · exact (viol_cross hd hTP hCQ hTC.ne hTQ.ne hCP.ne.symm hPQ.ne (w1 := c)
          (w2 := -(c * t1 - a * t3)) (w3 := t3) (w4 := c * t2 - b * t3) hc (by linarith) k h2
          (by linarith) (by rw [hTe, hCe]; module)).elim
  · rcases lt_or_gt_of_ne hD2 with h2 | h2
    · -- D2 < 0 < D1
      rcases lt_or_gt_of_ne ht3 with k | k
      · have ht2 : t2 < 0 := by
          by_contra hh
          nlinarith [mul_pos hb (neg_pos.mpr k), mul_nonneg hc.le (not_lt.mp hh)]
        have hG : 0 < b * t1 - a * t2 := by
          by_contra hh
          nlinarith [mul_pos hb h1, mul_pos ha (neg_pos.mpr h2),
            mul_nonneg hc.le (sub_nonneg.mpr (not_lt.mp hh))]
        exact (viol_cross hd hTC hPR hTP.ne hTR hCP.ne hCR.ne (w1 := b) (w2 := -t2)
          (w3 := b * t1 - a * t2) (w4 := b * t3 - c * t2) hb (by linarith) hG
          (by linarith) (by linarith) V3).elim
      · exact (viol_cross hd hTQ hCP hTC.ne hTP.ne hCQ.ne.symm hPQ.ne.symm (w1 := c)
          (w2 := -(c * t2 - b * t3)) (w3 := t3) (w4 := c * t1 - a * t3) hc (by linarith) k h1
          (by linarith) (by rw [hTe, hCe]; module)).elim
    · -- both positive
      rcases lt_or_gt_of_ne ht3 with k | k
      · exact (viol_cross hd hTC hPQ hTP.ne hTQ.ne hCP.ne hCQ.ne (w1 := c) (w2 := -t3)
          (w3 := c * t1 - a * t3) (w4 := c * t2 - b * t3) hc (by linarith) h1 h2
          (by linarith) V1).elim
      · exact sin_of_scaled (w := c) (w1 := t3) (w2 := c * t1 - a * t3) (w3 := c * t2 - b * t3)
          k h1 h2 (by linarith) (by rw [hTe, hCe]; module)

-- in a drawing of K4 one vertex is strictly inside the triangle of the other three
lemma k4 (hd : IsDrawing G pos) {c r0 r1 r2 : V} (h01 : G.Adj r0 r1) (h12 : G.Adj r1 r2)
    (h02 : G.Adj r0 r2) (hc0 : G.Adj c r0) (hc1 : G.Adj c r1) (hc2 : G.Adj c r2) :
    SIn (pos c) (pos r0) (pos r1) (pos r2) ∨ SIn (pos r0) (pos c) (pos r1) (pos r2) ∨
    SIn (pos r1) (pos c) (pos r0) (pos r2) ∨ SIn (pos r2) (pos c) (pos r0) (pos r1) := by
  obtain ⟨t1, t2, t3, hts, hce⟩ := (tri_indep hd h01 h12 h02).coords (pos c)
  have ht1 : t1 ≠ 0 := by
    intro h0
    have h := tri_indep hd hc1 h12 hc2 1 (-t2) (-t3) (by linarith) (by rw [hce, h0]; module)
    linarith [h.1]
  have ht2 : t2 ≠ 0 := by
    intro h0
    have h := tri_indep hd hc0 h02 hc2 1 (-t1) (-t3) (by linarith) (by rw [hce, h0]; module)
    linarith [h.1]
  have ht3 : t3 ≠ 0 := by
    intro h0
    have h := tri_indep hd hc0 h01 hc1 1 (-t1) (-t2) (by linarith) (by rw [hce, h0]; module)
    linarith [h.1]
  rcases lt_or_gt_of_ne ht1 with k1 | k1 <;> rcases lt_or_gt_of_ne ht2 with k2 | k2 <;>
    rcases lt_or_gt_of_ne ht3 with k3 | k3
  · linarith
  · -- t1 < 0, t2 < 0, t3 > 0 : r2 inside (c, r0, r1)
    exact Or.inr (Or.inr (Or.inr (sin_of_scaled (w := t3) (w1 := 1) (w2 := -t1) (w3 := -t2)
      one_pos (by linarith) (by linarith) (by linarith) (by rw [hce]; module))))
  · -- t1 < 0, t2 > 0, t3 < 0 : r1 inside (c, r0, r2)
    exact Or.inr (Or.inr (Or.inl (sin_of_scaled (w := t2) (w1 := 1) (w2 := -t1) (w3 := -t3)
      one_pos (by linarith) (by linarith) (by linarith) (by rw [hce]; module))))
  · exact (viol_cross hd hc0 h12 hc1.ne hc2.ne h01.ne h02.ne (w1 := 1) (w2 := -t1) (w3 := t2)
      (w4 := t3) one_pos (by linarith) k2 k3 (by linarith) (by rw [hce]; module)).elim
  · -- t1 > 0, t2 < 0, t3 < 0 : r0 inside (c, r1, r2)
    exact Or.inr (Or.inl (sin_of_scaled (w := t1) (w1 := 1) (w2 := -t2) (w3 := -t3)
      one_pos (by linarith) (by linarith) (by linarith) (by rw [hce]; module)))
  · exact (viol_cross hd hc1 h02 hc0.ne hc2.ne h01.ne.symm h12.ne (w1 := 1) (w2 := -t2) (w3 := t1)
      (w4 := t3) one_pos (by linarith) k1 k3 (by linarith) (by rw [hce]; module)).elim
  · exact (viol_cross hd hc2 h01 hc0.ne hc1.ne h02.ne.symm h12.ne.symm (w1 := 1) (w2 := -t3)
      (w3 := t1) (w4 := t2) one_pos (by linarith) k1 k2 (by linarith) (by rw [hce]; module)).elim
  · exact Or.inl ⟨t1, t2, t3, k1, k2, k3, hts, hce⟩

-- combinatorial stacked structure in a graph: cell `p q r`, `o` the vertex across the cell
def Hs (G : SimpleGraph V) : ℕ → V → V → V → V → Prop
  | 0, _, _, _, _ => True
  | (d+1), p, q, r, o => ∃ c, c ≠ o ∧ G.Adj c p ∧ G.Adj c q ∧ G.Adj c r ∧
      Hs G d c p q r ∧ Hs G d c q r p ∧ Hs G d c r p q

lemma bridge (hd : IsDrawing G pos) {ι : Type} (S : ι → Set E) (J : Finset ι)
    (hcov : ∀ v, ∃ j ∈ J, pos v ∈ S j) :
    ∀ (d : ℕ) (c p q o : V), G.Adj c p → G.Adj c q → G.Adj c o → G.Adj p q → G.Adj q o →
      G.Adj p o → SIn (pos c) (pos p) (pos q) (pos o) → Hs G d c p q o →
      Stk S J d (pos c) (pos p) (pos q)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | (d+1), c, p, q, o, hcp, hcq, hco, hpq, hqo, hpo, hin, h => by
      obtain ⟨t, hto, htc, htp, htq, s1, s2, s3⟩ := h
      have ht : SIn (pos t) (pos c) (pos p) (pos q) :=
        std hd hcp hcq hco hpq hqo hpo htc htp htq hto hin
      refine ⟨pos t, ht, hcov t, ?_, ?_, ?_⟩
      · exact bridge hd S J hcov d t c p q htc htp htq hcp hpq hcq ht s1
      · exact bridge hd S J hcov d t p q c htp htq htc hpq hcq.symm hcp.symm ht.rot s2
      · exact bridge hd S J hcov d t q c p htq htc htp hcq.symm hcp hpq.symm ht.rot.rot s3

-- first step when the inner vertex of the K4 is known through `hstd`
lemma bridge_any (hd : IsDrawing G pos) {ι : Type} (S : ι → Set E) (J : Finset ι)
    (hcov : ∀ v, ∃ j ∈ J, pos v ∈ S j) (d : ℕ) (c p q o : V)
    (hcp : G.Adj c p) (hcq : G.Adj c q) (hpq : G.Adj p q)
    (hstd : ∀ t, t ≠ o → G.Adj t c → G.Adj t p → G.Adj t q →
      SIn (pos t) (pos c) (pos p) (pos q))
    (h : Hs G (d+1) c p q o) : Stk S J (d+1) (pos c) (pos p) (pos q) := by
  obtain ⟨t, hto, htc, htp, htq, s1, s2, s3⟩ := h
  have ht := hstd t hto htc htp htq
  refine ⟨pos t, ht, hcov t, ?_, ?_, ?_⟩
  · exact bridge hd S J hcov d t c p q htc htp htq hcp hpq hcq ht s1
  · exact bridge hd S J hcov d t p q c htp htq htc hpq hcq.symm hcp.symm ht.rot s2
  · exact bridge hd S J hcov d t q c p htq htc htp hcq.symm hcp hpq.symm ht.rot.rot s3

end draw

-- the explicit planar 3-tree and its drawing

lemma Indep.rot {x y z : E} (h : Indep x y z) : Indep y z x := by
  intro a b c hs he
  have h0 := h c a b (by linarith) (by rw [← he]; module)
  exact ⟨h0.2.1, h0.2.2, h0.1⟩

lemma Indep.sub {u x y z : E} (h : Indep x y z) (hu : SIn u x y z) : Indep u x y := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := hu
  intro a b c hs he
  have h0 := h (a * α + b) (a * β + c) (a * γ) (by
      have e : a * α + b + (a * β + c) + a * γ = a * (α + β + γ) + b + c := by ring
      rw [e, hsum]; linarith) (by rw [← he]; module)
  have ha : a = 0 := by
    rcases mul_eq_zero.mp h0.2.2 with h1 | h1
    · exact h1
    · linarith
  rw [ha] at h0
  exact ⟨ha, by linarith [h0.1], by linarith [h0.2.1]⟩

lemma Indep.uniq {x y z : E} (h : Indep x y z) {a b c a' b' c' : ℝ}
    (hs : a + b + c = a' + b' + c') (he : a • x + b • y + c • z = a' • x + b' • y + c' • z) :
    a = a' ∧ b = b' ∧ c = c' := by
  have h0 := h (a - a') (b - b') (c - c') (by linarith) (by
    have e : (a - a') • x + (b - b') • y + (c - c') • z
        = (a • x + b • y + c • z) - (a' • x + b' • y + c' • z) := by module
    rw [e, he, sub_self])
  exact ⟨by linarith [h0.1], by linarith [h0.2.1], by linarith [h0.2.2]⟩

lemma SIn.ne_corners {v x y z : E} (h : SIn v x y z) (hI : Indep x y z) :
    v ≠ x ∧ v ≠ y ∧ v ≠ z := by
  obtain ⟨a, b, c, ha, hb, hc, hs, he⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro hv
    have e : a • x + b • y + c • z = (1:ℝ) • x + (0:ℝ) • y + (0:ℝ) • z := by
      rw [← he, hv]; module
    have h0 := hI.uniq (by linarith) e
    linarith [h0.2.1]
  · intro hv
    have e : a • x + b • y + c • z = (0:ℝ) • x + (1:ℝ) • y + (0:ℝ) • z := by
      rw [← he, hv]; module
    have h0 := hI.uniq (by linarith) e
    linarith [h0.1]
  · intro hv
    have e : a • x + b • y + c • z = (0:ℝ) • x + (0:ℝ) • y + (1:ℝ) • z := by
      rw [← he, hv]; module
    have h0 := hI.uniq (by linarith) e
    linarith [h0.1]

noncomputable def cen (x y z : E) : E := (1/3 : ℝ) • x + (1/3 : ℝ) • y + (1/3 : ℝ) • z

lemma cen_sin (x y z : E) : SIn (cen x y z) x y z :=
  ⟨1/3, 1/3, 1/3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩

def Vt : ℕ → E → E → E → E → Prop
  | 0, _, _, _, _ => False
  | (d+1), x, y, z, v => v = cen x y z ∨ Vt d (cen x y z) x y v ∨
      Vt d (cen x y z) y z v ∨ Vt d (cen x y z) z x v

def Ed : ℕ → E → E → E → E → E → Prop
  | 0, _, _, _, _, _ => False
  | (d+1), x, y, z, p, q => (p = cen x y z ∧ (q = x ∨ q = y ∨ q = z)) ∨
      Ed d (cen x y z) x y p q ∨ Ed d (cen x y z) y z p q ∨ Ed d (cen x y z) z x p q

lemma Vt.sin : ∀ (d : ℕ) (x y z v : E), Vt d x y z v → SIn v x y z
  | 0, _, _, _, _, h => h.elim
  | (d+1), x, y, z, v, h => by
      have hu := cen_sin x y z
      rcases h with h | h | h | h
      · rw [h]; exact hu
      · exact (Vt.sin d _ _ _ _ h).trans hu
      · exact ((Vt.sin d _ _ _ _ h).trans hu.rot).rot.rot
      · exact ((Vt.sin d _ _ _ _ h).trans hu.rot.rot).rot

lemma Vt.finite : ∀ (d : ℕ) (x y z : E), {v : E | Vt d x y z v}.Finite
  | 0, _, _, _ => Set.Finite.subset Set.finite_empty (fun _ hv => hv.elim)
  | (d+1), x, y, z =>
      ((Set.finite_singleton (cen x y z)).union ((Vt.finite d _ _ _).union
        ((Vt.finite d _ _ _).union (Vt.finite d _ _ _)))).subset (fun v hv => by
          rcases hv with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h)))

inductive Kind
  | A | B | C | Sx | Sy | Sz

def Sig : Kind → ℝ → ℝ → ℝ → Prop
  | Kind.A, a, b, c => c < a ∧ c < b ∧ 0 < c
  | Kind.B, a, b, c => a < b ∧ a < c ∧ 0 < a
  | Kind.C, a, b, c => b < a ∧ b < c ∧ 0 < b
  | Kind.Sx, a, b, c => b = c ∧ c < a ∧ 0 < c
  | Kind.Sy, a, b, c => a = c ∧ c < b ∧ 0 < c
  | Kind.Sz, a, b, c => a = b ∧ b < c ∧ 0 < b

lemma sig_disj {k k' : Kind} {a b c : ℝ} (h : Sig k a b c) (h' : Sig k' a b c) : k = k' := by
  cases k <;> cases k' <;>
    first
    | rfl
    | (exfalso; obtain ⟨h1, h2, h3⟩ := h; obtain ⟨g1, g2, g3⟩ := h'; linarith)

lemma sig_pos {k : Kind} {a b c : ℝ} (h : Sig k a b c) : 0 < a ∧ 0 < b ∧ 0 < c := by
  cases k <;> obtain ⟨h1, h2, h3⟩ := h <;> exact ⟨by linarith, by linarith, by linarith⟩

def Reg (x y z : E) (k : Kind) (w : E) : Prop :=
  ∃ a b c : ℝ, a + b + c = 1 ∧ w = a • x + b • y + c • z ∧ Sig k a b c

lemma Reg.sin {x y z : E} {k : Kind} {w : E} (h : Reg x y z k w) : SIn w x y z := by
  obtain ⟨a, b, c, hs, he, hk⟩ := h
  obtain ⟨h1, h2, h3⟩ := sig_pos hk
  exact ⟨a, b, c, h1, h2, h3, hs, he⟩

lemma reg_disj {x y z : E} (hI : Indep x y z) {k k' : Kind} {w : E}
    (h : Reg x y z k w) (h' : Reg x y z k' w) : k = k' := by
  obtain ⟨a, b, c, hs, he, hk⟩ := h
  obtain ⟨a', b', c', hs', he', hk'⟩ := h'
  obtain ⟨e1, e2, e3⟩ := hI.uniq (hs.trans hs'.symm) (he.symm.trans he')
  rw [← e1, ← e2, ← e3] at hk'
  exact sig_disj hk hk'

lemma corner_not_reg {x y z : E} (hI : Indep x y z) {k : Kind} {n : E}
    (hn : n = cen x y z ∨ n = x ∨ n = y ∨ n = z) (h : Reg x y z k n) : False := by
  obtain ⟨a, b, c, hs, he, hk⟩ := h
  rcases hn with hn | hn | hn | hn
  · have e : a • x + b • y + c • z = (1/3:ℝ) • x + (1/3:ℝ) • y + (1/3:ℝ) • z := by
      rw [← he, hn]; rfl
    obtain ⟨e1, e2, e3⟩ := hI.uniq (by linarith) e
    rw [e1, e2, e3] at hk
    cases k <;> obtain ⟨h1, h2, h3⟩ := hk <;> linarith
  · have e : a • x + b • y + c • z = (1:ℝ) • x + (0:ℝ) • y + (0:ℝ) • z := by
      rw [← he, hn]; module
    obtain ⟨e1, e2, e3⟩ := hI.uniq (by linarith) e
    rw [e1, e2, e3] at hk
    cases k <;> obtain ⟨h1, h2, h3⟩ := hk <;> linarith
  · have e : a • x + b • y + c • z = (0:ℝ) • x + (1:ℝ) • y + (0:ℝ) • z := by
      rw [← he, hn]; module
    obtain ⟨e1, e2, e3⟩ := hI.uniq (by linarith) e
    rw [e1, e2, e3] at hk
    cases k <;> obtain ⟨h1, h2, h3⟩ := hk <;> linarith
  · have e : a • x + b • y + c • z = (0:ℝ) • x + (0:ℝ) • y + (1:ℝ) • z := by
      rw [← he, hn]; module
    obtain ⟨e1, e2, e3⟩ := hI.uniq (by linarith) e
    rw [e1, e2, e3] at hk
    cases k <;> obtain ⟨h1, h2, h3⟩ := hk <;> linarith

lemma seg_x {x y z w : E} (hw : w ∈ segment ℝ (cen x y z) x) :
    w = cen x y z ∨ w = x ∨ Reg x y z Kind.Sx w := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hw
  rcases hs.eq_or_lt with h0 | hpos
  · right; left
    have h1 : t = 1 := by linarith
    rw [← h0, h1]; simp
  · rcases ht.eq_or_lt with h0 | tpos
    · left
      have h1 : s = 1 := by linarith
      rw [← h0, h1]; simp
    · right; right
      exact ⟨s/3 + t, s/3, s/3, by linarith, by unfold cen; module, rfl, by linarith, by linarith⟩

lemma seg_y {x y z w : E} (hw : w ∈ segment ℝ (cen x y z) y) :
    w = cen x y z ∨ w = y ∨ Reg x y z Kind.Sy w := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hw
  rcases hs.eq_or_lt with h0 | hpos
  · right; left
    have h1 : t = 1 := by linarith
    rw [← h0, h1]; simp
  · rcases ht.eq_or_lt with h0 | tpos
    · left
      have h1 : s = 1 := by linarith
      rw [← h0, h1]; simp
    · right; right
      exact ⟨s/3, s/3 + t, s/3, by linarith, by unfold cen; module, rfl, by linarith, by linarith⟩

lemma seg_z {x y z w : E} (hw : w ∈ segment ℝ (cen x y z) z) :
    w = cen x y z ∨ w = z ∨ Reg x y z Kind.Sz w := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hw
  rcases hs.eq_or_lt with h0 | hpos
  · right; left
    have h1 : t = 1 := by linarith
    rw [← h0, h1]; simp
  · rcases ht.eq_or_lt with h0 | tpos
    · left
      have h1 : s = 1 := by linarith
      rw [← h0, h1]; simp
    · right; right
      exact ⟨s/3, s/3, s/3 + t, by linarith, by unfold cen; module, rfl, by linarith, by linarith⟩

lemma regA {x y z w : E} (h : SIn w (cen x y z) x y) : Reg x y z Kind.A w := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := h
  exact ⟨α/3 + β, α/3 + γ, α/3, by linarith, by unfold cen; module,
    by linarith, by linarith, by linarith⟩

lemma regB {x y z w : E} (h : SIn w (cen x y z) y z) : Reg x y z Kind.B w := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := h
  exact ⟨α/3, α/3 + β, α/3 + γ, by linarith, by unfold cen; module,
    by linarith, by linarith, by linarith⟩

lemma regC {x y z w : E} (h : SIn w (cen x y z) z x) : Reg x y z Kind.C w := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩ := h
  exact ⟨α/3 + γ, α/3, α/3 + β, by linarith, by unfold cen; module,
    by linarith, by linarith, by linarith⟩

lemma Ed.props : ∀ (d : ℕ) (x y z p q : E), Ed d x y z p q →
    Vt d x y z p ∧ (q = x ∨ q = y ∨ q = z ∨ Vt d x y z q) ∧
      ∀ w ∈ segment ℝ p q, w = q ∨ SIn w x y z
  | 0, _, _, _, _, _, h => h.elim
  | (d+1), x, y, z, p, q, h => by
      have hu := cen_sin x y z
      rcases h with ⟨hp, hq | hq | hq⟩ | h | h | h
      · refine ⟨Or.inl hp, Or.inl hq, fun w hw => ?_⟩
        rw [hp, hq] at hw
        rcases seg_x hw with h1 | h1 | h1
        · right; rw [h1]; exact hu
        · left; rw [h1, hq]
        · right; exact h1.sin
      · refine ⟨Or.inl hp, Or.inr (Or.inl hq), fun w hw => ?_⟩
        rw [hp, hq] at hw
        rcases seg_y hw with h1 | h1 | h1
        · right; rw [h1]; exact hu
        · left; rw [h1, hq]
        · right; exact h1.sin
      · refine ⟨Or.inl hp, Or.inr (Or.inr (Or.inl hq)), fun w hw => ?_⟩
        rw [hp, hq] at hw
        rcases seg_z hw with h1 | h1 | h1
        · right; rw [h1]; exact hu
        · left; rw [h1, hq]
        · right; exact h1.sin
      · obtain ⟨h1, h2, h3⟩ := Ed.props d _ _ _ _ _ h
        refine ⟨Or.inr (Or.inl h1), ?_, fun w hw => (h3 w hw).imp id (fun hin => hin.trans hu)⟩
        rcases h2 with e | e | e | e
        · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
      · obtain ⟨h1, h2, h3⟩ := Ed.props d _ _ _ _ _ h
        refine ⟨Or.inr (Or.inr (Or.inl h1)), ?_,
          fun w hw => (h3 w hw).imp id (fun hin => (hin.trans hu.rot).rot.rot)⟩
        rcases h2 with e | e | e | e
        · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr (Or.inl e))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
      · obtain ⟨h1, h2, h3⟩ := Ed.props d _ _ _ _ _ h
        refine ⟨Or.inr (Or.inr (Or.inr h1)), ?_,
          fun w hw => (h3 w hw).imp id (fun hin => (hin.trans hu.rot.rot).rot)⟩
        rcases h2 with e | e | e | e
        · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
        · exact Or.inr (Or.inr (Or.inl e))
        · exact Or.inl e
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e)))))

def EdK (d : ℕ) (x y z : E) : Kind → E → E → Prop
  | Kind.A, p, q => Ed d (cen x y z) x y p q
  | Kind.B, p, q => Ed d (cen x y z) y z p q
  | Kind.C, p, q => Ed d (cen x y z) z x p q
  | Kind.Sx, p, q => p = cen x y z ∧ q = x
  | Kind.Sy, p, q => p = cen x y z ∧ q = y
  | Kind.Sz, p, q => p = cen x y z ∧ q = z

lemma ed_kind {d : ℕ} {x y z p q : E} (h : Ed (d+1) x y z p q) : ∃ k, EdK d x y z k p q := by
  rcases h with ⟨hp, hq | hq | hq⟩ | h | h | h
  · exact ⟨Kind.Sx, hp, hq⟩
  · exact ⟨Kind.Sy, hp, hq⟩
  · exact ⟨Kind.Sz, hp, hq⟩
  · exact ⟨Kind.A, h⟩
  · exact ⟨Kind.B, h⟩
  · exact ⟨Kind.C, h⟩

def Node (x y z : E) (k : Kind) (n : E) : Prop :=
  n = cen x y z ∨ n = x ∨ n = y ∨ n = z ∨ Reg x y z k n

lemma edk_facts {d : ℕ} {x y z p q : E} {k : Kind} (h : EdK d x y z k p q) :
    (∀ w ∈ segment ℝ p q, w = p ∨ w = q ∨ Reg x y z k w) ∧ Node x y z k p ∧ Node x y z k q := by
  cases k with
  | A =>
    obtain ⟨h1, h2, h3⟩ := Ed.props d _ _ _ _ _ h
    refine ⟨fun w hw => ?_, Or.inr (Or.inr (Or.inr (Or.inr (regA (Vt.sin d _ _ _ _ h1))))), ?_⟩
    · rcases h3 w hw with e | e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (regA e))
    · rcases h2 with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (regA (Vt.sin d _ _ _ _ e)))))
  | B =>
    obtain ⟨h1, h2, h3⟩ := Ed.props d _ _ _ _ _ h
    refine ⟨fun w hw => ?_, Or.inr (Or.inr (Or.inr (Or.inr (regB (Vt.sin d _ _ _ _ h1))))), ?_⟩
    · rcases h3 w hw with e | e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (regB e))
    · rcases h2 with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (regB (Vt.sin d _ _ _ _ e)))))
  | C =>
    obtain ⟨h1, h2, h3⟩ := Ed.props d _ _ _ _ _ h
    refine ⟨fun w hw => ?_, Or.inr (Or.inr (Or.inr (Or.inr (regC (Vt.sin d _ _ _ _ h1))))), ?_⟩
    · rcases h3 w hw with e | e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (regC e))
    · rcases h2 with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (regC (Vt.sin d _ _ _ _ e)))))
  | Sx =>
    obtain ⟨hp, hq⟩ := h
    refine ⟨fun w hw => ?_, Or.inl hp, Or.inr (Or.inl hq)⟩
    rw [hp, hq] at hw
    rcases seg_x hw with e | e | e
    · exact Or.inl (e.trans hp.symm)
    · exact Or.inr (Or.inl (e.trans hq.symm))
    · exact Or.inr (Or.inr e)
  | Sy =>
    obtain ⟨hp, hq⟩ := h
    refine ⟨fun w hw => ?_, Or.inl hp, Or.inr (Or.inr (Or.inl hq))⟩
    rw [hp, hq] at hw
    rcases seg_y hw with e | e | e
    · exact Or.inl (e.trans hp.symm)
    · exact Or.inr (Or.inl (e.trans hq.symm))
    · exact Or.inr (Or.inr e)
  | Sz =>
    obtain ⟨hp, hq⟩ := h
    refine ⟨fun w hw => ?_, Or.inl hp, Or.inr (Or.inr (Or.inr (Or.inl hq)))⟩
    rw [hp, hq] at hw
    rcases seg_z hw with e | e | e
    · exact Or.inl (e.trans hp.symm)
    · exact Or.inr (Or.inl (e.trans hq.symm))
    · exact Or.inr (Or.inr e)

lemma node_reg {x y z : E} (hI : Indep x y z) {k k' : Kind} {n : E}
    (hn : Node x y z k' n) (h : Reg x y z k n) : k = k' := by
  rcases hn with h1 | h1 | h1 | h1 | h1
  · exact (corner_not_reg hI (Or.inl h1) h).elim
  · exact (corner_not_reg hI (Or.inr (Or.inl h1)) h).elim
  · exact (corner_not_reg hI (Or.inr (Or.inr (Or.inl h1))) h).elim
  · exact (corner_not_reg hI (Or.inr (Or.inr (Or.inr h1))) h).elim
  · exact reg_disj hI h h1

lemma cross_key {x y z : E} (hI : Indep x y z) {k k' : Kind} {p q p' q' w : E} (hne : k ≠ k')
    (h1 : w = p ∨ w = q ∨ Reg x y z k w) (h2 : w = p' ∨ w = q' ∨ Reg x y z k' w)
    (n1 : Node x y z k' p') (n2 : Node x y z k' q') : w = p ∨ w = q := by
  rcases h1 with h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exfalso
    rcases h2 with h2 | h2 | h2
    · rw [h2] at h1; exact hne (node_reg hI n1 h1)
    · rw [h2] at h1; exact hne (node_reg hI n2 h1)
    · exact hne (reg_disj hI h1 h2)

lemma Ed.cross : ∀ (d : ℕ) (x y z : E), Indep x y z → ∀ (p q p' q' w : E),
    Ed d x y z p q → Ed d x y z p' q' → w ∈ segment ℝ p q → w ∈ segment ℝ p' q' →
    (p = p' ∧ q = q') ∨ ((w = p ∨ w = q) ∧ (w = p' ∨ w = q'))
  | 0, _, _, _, _, _, _, _, _, _, h, _, _, _ => h.elim
  | (d+1), x, y, z, hI, p, q, p', q', w, h, h', hw, hw' => by
      obtain ⟨k, hk⟩ := ed_kind h
      obtain ⟨k', hk'⟩ := ed_kind h'
      obtain ⟨K1, Np, Nq⟩ := edk_facts hk
      obtain ⟨K1', Np', Nq'⟩ := edk_facts hk'
      have hu := cen_sin x y z
      by_cases hkk : k = k'
      · subst hkk
        cases k with
        | A => exact Ed.cross d _ _ _ (hI.sub hu) _ _ _ _ w hk hk' hw hw'
        | B => exact Ed.cross d _ _ _ (hI.rot.sub hu.rot) _ _ _ _ w hk hk' hw hw'
        | C => exact Ed.cross d _ _ _ (hI.rot.rot.sub hu.rot.rot) _ _ _ _ w hk hk' hw hw'
        | Sx => exact Or.inl ⟨hk.1.trans hk'.1.symm, hk.2.trans hk'.2.symm⟩
        | Sy => exact Or.inl ⟨hk.1.trans hk'.1.symm, hk.2.trans hk'.2.symm⟩
        | Sz => exact Or.inl ⟨hk.1.trans hk'.1.symm, hk.2.trans hk'.2.symm⟩
      · exact Or.inr ⟨cross_key hI hkk (K1 w hw) (K1' w hw') Np' Nq',
          cross_key hI (Ne.symm hkk) (K1' w hw') (K1 w hw) Np Nq⟩

lemma Ed.vert : ∀ (d : ℕ) (x y z : E), Indep x y z → ∀ (v p q : E),
    Vt d x y z v → Ed d x y z p q → v ∈ segment ℝ p q → v = p ∨ v = q
  | 0, _, _, _, _, _, _, _, _, h, _ => h.elim
  | (d+1), x, y, z, hI, v, p, q, hv, h, hw => by
      obtain ⟨k, hk⟩ := ed_kind h
      obtain ⟨K1, Np, Nq⟩ := edk_facts hk
      have hu := cen_sin x y z
      rcases K1 v hw with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1
      · rcases hv with hv | hv | hv | hv
        · exact (corner_not_reg hI (Or.inl hv) h1).elim
        · have hkA := reg_disj hI h1 (regA (Vt.sin d _ _ _ _ hv))
          subst hkA
          exact Ed.vert d _ _ _ (hI.sub hu) v p q hv hk hw
        · have hkB := reg_disj hI h1 (regB (Vt.sin d _ _ _ _ hv))
          subst hkB
          exact Ed.vert d _ _ _ (hI.rot.sub hu.rot) v p q hv hk hw
        · have hkC := reg_disj hI h1 (regC (Vt.sin d _ _ _ _ hv))
          subst hkC
          exact Ed.vert d _ _ _ (hI.rot.rot.sub hu.rot.rot) v p q hv hk hw

-- the planar 3-tree on the inner points of the configuration
def TG (d : ℕ) (x y z : E) : SimpleGraph {v : E // Vt d x y z v} where
  Adj a b := a ≠ b ∧ (Ed d x y z a.1 b.1 ∨ Ed d x y z b.1 a.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma TG_drawing (d : ℕ) (x y z : E) (hI : Indep x y z) :
    IsDrawing (TG d x y z) (fun v => v.1) := by
  refine ⟨Subtype.val_injective, ?_, ?_⟩
  · intro v a b hab hv
    rcases hab.2 with h | h
    · rcases Ed.vert d x y z hI v.1 a.1 b.1 v.2 h hv with e | e
      · exact Or.inl (Subtype.ext e)
      · exact Or.inr (Subtype.ext e)
    · rw [segment_symm] at hv
      rcases Ed.vert d x y z hI v.1 b.1 a.1 v.2 h hv with e | e
      · exact Or.inr (Subtype.ext e)
      · exact Or.inl (Subtype.ext e)
  · intro a b c e hab hcd hne w hw
    obtain ⟨hw1, hw2⟩ := hw
    have hw1' : w ∈ segment ℝ b.1 a.1 := by rw [segment_symm]; exact hw1
    have hw2' : w ∈ segment ℝ e.1 c.1 := by rw [segment_symm]; exact hw2
    rcases hab.2 with h | h <;> rcases hcd.2 with h' | h'
    · rcases Ed.cross d x y z hI _ _ _ _ w h h' hw1 hw2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact (hne (by rw [Subtype.ext e1, Subtype.ext e2])).elim
      · exact ⟨by rcases e1 with f | f; exact Or.inl f; exact Or.inr f,
          by rcases e2 with f | f; exact Or.inl f; exact Or.inr f⟩
    · rcases Ed.cross d x y z hI _ _ _ _ w h h' hw1 hw2' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact (hne (by rw [Subtype.ext e1, Subtype.ext e2]; exact Sym2.eq_swap)).elim
      · exact ⟨by rcases e1 with f | f; exact Or.inl f; exact Or.inr f,
          by rcases e2 with f | f; exact Or.inr f; exact Or.inl f⟩
    · rcases Ed.cross d x y z hI _ _ _ _ w h h' hw1' hw2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact (hne (by rw [Subtype.ext e1, Subtype.ext e2]; exact Sym2.eq_swap)).elim
      · exact ⟨by rcases e1 with f | f; exact Or.inr f; exact Or.inl f,
          by rcases e2 with f | f; exact Or.inl f; exact Or.inr f⟩
    · rcases Ed.cross d x y z hI _ _ _ _ w h h' hw1' hw2' with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact (hne (by rw [Subtype.ext e1, Subtype.ext e2])).elim
      · exact ⟨by rcases e1 with f | f; exact Or.inr f; exact Or.inl f,
          by rcases e2 with f | f; exact Or.inr f; exact Or.inl f⟩

lemma hs_build (D : ℕ) (X Y Z : E) : ∀ (e : ℕ) (p q r : E), Indep p q r →
    (∀ v, Vt e p q r v → Vt D X Y Z v) → (∀ a b, Ed e p q r a b → Ed D X Y Z a b) →
    ∀ (hp : Vt D X Y Z p) (hq : Vt D X Y Z q) (hr : Vt D X Y Z r)
      (o : {v : E // Vt D X Y Z v}), ¬ SIn o.1 p q r →
      Hs (TG D X Y Z) e ⟨p, hp⟩ ⟨q, hq⟩ ⟨r, hr⟩ o
  | 0, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | (e+1), p, q, r, hI, hV, hE, hp, hq, hr, o, ho => by
      have hu := cen_sin p q r
      have hc : Vt D X Y Z (cen p q r) := hV _ (Or.inl rfl)
      obtain ⟨n1, n2, n3⟩ := hu.ne_corners hI
      refine ⟨⟨cen p q r, hc⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h
        apply ho
        rw [← h]
        exact hu
      · exact ⟨fun h => n1 (congrArg Subtype.val h), Or.inl (hE _ _ (Or.inl ⟨rfl, Or.inl rfl⟩))⟩
      · exact ⟨fun h => n2 (congrArg Subtype.val h),
          Or.inl (hE _ _ (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩))⟩
      · exact ⟨fun h => n3 (congrArg Subtype.val h),
          Or.inl (hE _ _ (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩))⟩
      · exact hs_build D X Y Z e _ _ _ (hI.sub hu) (fun v hv => hV v (Or.inr (Or.inl hv)))
          (fun a b hab => hE a b (Or.inr (Or.inl hab))) hc hp hq ⟨r, hr⟩
          (fun h => corner_not_reg hI (Or.inr (Or.inr (Or.inr rfl))) (regA h))
      · exact hs_build D X Y Z e _ _ _ (hI.rot.sub hu.rot)
          (fun v hv => hV v (Or.inr (Or.inr (Or.inl hv))))
          (fun a b hab => hE a b (Or.inr (Or.inr (Or.inl hab)))) hc hq hr ⟨p, hp⟩
          (fun h => corner_not_reg hI (Or.inr (Or.inl rfl)) (regB h))
      · exact hs_build D X Y Z e _ _ _ (hI.rot.rot.sub hu.rot.rot)
          (fun v hv => hV v (Or.inr (Or.inr (Or.inr hv))))
          (fun a b hab => hE a b (Or.inr (Or.inr (Or.inr hab)))) hc hr hp ⟨q, hq⟩
          (fun h => corner_not_reg hI (Or.inr (Or.inr (Or.inl rfl))) (regC h))


lemma base_indep : Indep (0 : E) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
  intro a b c hs he
  have h0 := congrArg (fun v : E => v 0) he
  have h1 := congrArg (fun v : E => v 1) he
  simp at h0 h1
  exact ⟨by linarith, h0, h1⟩

theorem no_bound (k : ℕ) (X Y Z : E) (hI : Indep X Y Z)
    (H : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (∃ pos, IsDrawing G pos) → ∃ pos, IsDrawing G pos ∧ ∃ j ≤ k, ∃ C : Fin j → Set E,
        (∀ i, IsConvexCurve (C i)) ∧ (∀ i i', i ≠ i' → Disjoint (C i) (C i')) ∧
          ∀ v, ∃ i, pos v ∈ C i) : False := by
  have hI0 : Indep (cen X Y Z) X Y := hI.sub (cen_sin X Y Z)
  have hI1 : Indep (cen (cen X Y Z) X Y) (cen X Y Z) X := hI0.sub (cen_sin _ _ _)
  have hI2 : Indep (cen (cen (cen X Y Z) X Y) (cen X Y Z) X) (cen (cen X Y Z) X Y) (cen X Y Z) :=
    hI1.sub (cen_sin _ _ _)
  have hu0 : Vt (Dfun k + 5) X Y Z (cen X Y Z) := Or.inl rfl
  have hs1 : Vt (Dfun k + 5) X Y Z (cen (cen X Y Z) X Y) := Or.inr (Or.inl (Or.inl rfl))
  have ht : Vt (Dfun k + 5) X Y Z (cen (cen (cen X Y Z) X Y) (cen X Y Z) X) :=
    Or.inr (Or.inl (Or.inr (Or.inl (Or.inl rfl))))
  have hV : ∀ v, Vt (Dfun k + 2) (cen (cen (cen X Y Z) X Y) (cen X Y Z) X) (cen (cen X Y Z) X Y)
      (cen X Y Z) v → Vt (Dfun k + 5) X Y Z v :=
    fun v hv => Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl hv)))))
  have hE : ∀ a b, Ed (Dfun k + 2) (cen (cen (cen X Y Z) X Y) (cen X Y Z) X) (cen (cen X Y Z) X Y)
      (cen X Y Z) a b → Ed (Dfun k + 5) X Y Z a b :=
    fun a b hab => Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl hab)))))
  have inst : Fintype {v : E // Vt (Dfun k + 5) X Y Z v} := (Vt.finite (Dfun k + 5) X Y Z).fintype
  obtain ⟨pos, hd, j, hj, C, hconv, _, hcov⟩ :=
    @H {v : E // Vt (Dfun k + 5) X Y Z v} inst (TG (Dfun k + 5) X Y Z)
      ⟨fun v => v.1, TG_drawing _ X Y Z hI⟩
  have nt := (cen_sin (cen (cen X Y Z) X Y) (cen X Y Z) X).ne_corners hI1
  have ns := (cen_sin (cen X Y Z) X Y).ne_corners hI0
  have h01 : (TG (Dfun k + 5) X Y Z).Adj ⟨_, ht⟩ ⟨_, hs1⟩ :=
    ⟨fun h => nt.1 (congrArg Subtype.val h),
      Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩)))))⟩
  have h02 : (TG (Dfun k + 5) X Y Z).Adj ⟨_, ht⟩ ⟨_, hu0⟩ :=
    ⟨fun h => nt.2.1 (congrArg Subtype.val h),
      Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)))))⟩
  have h12 : (TG (Dfun k + 5) X Y Z).Adj ⟨_, hs1⟩ ⟨_, hu0⟩ :=
    ⟨fun h => ns.1 (congrArg Subtype.val h), Or.inl (Or.inr (Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩)))⟩
  have hH : Hs (TG (Dfun k + 5) X Y Z) (Dfun k + 2) ⟨_, ht⟩ ⟨_, hs1⟩ ⟨_, hu0⟩ ⟨_, ht⟩ :=
    hs_build (Dfun k + 5) X Y Z (Dfun k + 2) _ _ _ hI2 hV hE ht hs1 hu0 ⟨_, ht⟩
      (fun h => (h.ne_corners hI2).1 rfl)
  obtain ⟨c, _, hc0, hc1, hc2, a1, a2, _⟩ := hH
  have hS : ∀ i, ∀ p ∈ C i, Supp (C i) p := by
    intro i
    obtain ⟨_, K, _, hKconv, hKint, hsub⟩ := hconv i
    exact supp_of_frontier hKconv hKint hsub
  have hJ : (Finset.univ : Finset (Fin j)).card ≤ k := by
    rw [Finset.card_univ, Fintype.card_fin]; exact hj
  have hcov' : ∀ v, ∃ i ∈ (Finset.univ : Finset (Fin j)), pos v ∈ C i := fun v => by
    obtain ⟨i, hi⟩ := hcov v
    exact ⟨i, Finset.mem_univ i, hi⟩
  have fin : ∀ {x y z : E}, NC x y z → Stk C Finset.univ (Dfun k + 1) x y z → False :=
    fun hnc hst => core C hS k Finset.univ hJ _ _ _ hnc (Stk.le _ (Nat.le_succ _) _ _ _ hst)
  rcases k4 hd h01 h12 h02 hc0 hc1 hc2 with h | h | h | h
  · exact fin (tri_indep hd hc0 h01 hc1).nc
      (bridge hd C Finset.univ hcov' (Dfun k + 1) c _ _ _ hc0 hc1 hc2 h01 h12 h02 h a1)
  · exact fin (tri_indep hd hc0 h01 hc1).nc
      (bridge_any hd C Finset.univ hcov' (Dfun k) c _ _ _ hc0 hc1 h01
        (fun t' g1 g2 g3 g4 =>
          (std hd hc0.symm h01 h02 hc1 h12 hc2 g3 g2 g4 g1 h).swap) a1)
  · exact fin (tri_indep hd hc0 h01 hc1).nc
      (bridge_any hd C Finset.univ hcov' (Dfun k) c _ _ _ hc0 hc1 h01
        (fun t' g1 g2 g3 g4 =>
          (std hd hc1.symm h01.symm h12 hc0 h02 hc2 g4 g2 g3 g1 h).rot) a1)
  · exact fin (tri_indep hd hc1 h12 hc2).nc
      (bridge_any hd C Finset.univ hcov' (Dfun k) c _ _ _ hc1 hc2 h12
        (fun t' g1 g2 g3 g4 =>
          (std hd hc2.symm h12.symm h02.symm hc1 h01.symm hc0 g4 g2 g3 g1 h.swap23).rot) a2)

end OMAcore

theorem OMA.disproof : ¬ (type_of% @OMA.S_cccg_2025_planar_drawings_on_disjoint_convex_curves.main) := by
  rintro ⟨k, _, H⟩
  exact OMAcore.no_bound k _ _ _ OMAcore.base_indep H
