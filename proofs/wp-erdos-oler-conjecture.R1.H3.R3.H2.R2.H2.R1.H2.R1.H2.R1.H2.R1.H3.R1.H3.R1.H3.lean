import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
# Erdős–Oler: the penalty excludes a fan with a point of degree eight

Only the finite list of triangles is used. Every directed edge of a triangle gets a charge;
the two charges of an inner edge add up to something nonnegative, and the charge of a
boundary edge is paid by its length. The triangles away from the point of degree eight are
bounded one by one, those around it in pairs.

The estimates follow drdedge/erdos-oler-lean and Wang, Yue and Zeng, arXiv:2612.21789v1
(withdrawn). The finite form was prepared with AI assistance (Claude Code).
-/

namespace FanCharge
open Finset

section Darts
variable {n : ℕ}

def Gd (F : Finset (Fin n × Fin n × Fin n)) (x y z : Fin n) : Prop :=
  (x, y, z) ∈ F ∨ (y, z, x) ∈ F ∨ (z, x, y) ∈ F

lemma Gd.rot {F : Finset (Fin n × Fin n × Fin n)} {x y z : Fin n} (h : Gd F x y z) :
    Gd F y z x := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

variable {F : Finset (Fin n × Fin n × Fin n)}
  (hN : ∀ x y : Fin n, #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} ≤ 1)
  (hne : ∀ x y z, Gd F x y z → x ≠ y)

include hN in
lemma same {x y : Fin n} {t t' : Fin n × Fin n × Fin n} (h : t ∈ F) (h' : t' ∈ F)
    (e : (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)])
    (e' : (x, y) ∈ [(t'.1, t'.2.1), (t'.2.1, t'.2.2), (t'.2.2, t'.1)]) : t = t' :=
  Finset.card_le_one.mp (hN x y) _ (mem_filter.mpr ⟨h, e⟩) _ (mem_filter.mpr ⟨h', e'⟩)

include hN hne in
lemma uniq {x y z z' : Fin n} (h : Gd F x y z) (h' : Gd F x y z') : z = z' := by
  have a := hne _ _ _ h
  have b := hne _ _ _ h.rot
  have c := hne _ _ _ h.rot.rot
  rcases h with h | h | h <;> rcases h' with h' | h' | h' <;>
    have e := same hN (x := x) (y := y) h h' (by simp) (by simp) <;>
    simp only [Prod.mk.injEq] at e <;> grind

/-- A sum over the directed edges, each with the third corner of its triangle. -/
lemma dart_sum (φ : Fin n → Fin n → Fin n → ℝ) [DecidablePred fun e : Fin n × Fin n × Fin n =>
      Gd F e.1 e.2.1 e.2.2]
    (hN : ∀ x y : Fin n, #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} ≤ 1)
    (hne : ∀ x y z, Gd F x y z → x ≠ y) :
    ∑ t ∈ F, (φ t.1 t.2.1 t.2.2 + φ t.2.1 t.2.2 t.1 + φ t.2.2 t.1 t.2.1) =
      ∑ e ∈ univ.filter (fun e : Fin n × Fin n × Fin n => Gd F e.1 e.2.1 e.2.2),
        φ e.1 e.2.1 e.2.2 := by
  classical
  let r : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n := fun t => (t.2.1, t.2.2, t.1)
  let r' : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n := fun t => (t.2.2, t.1, t.2.1)
  have ir : Function.Injective r := fun a b h => by
    simp only [r, Prod.mk.injEq] at h; exact Prod.ext h.2.2 (Prod.ext h.1 h.2.1)
  have ir' : Function.Injective r' := fun a b h => by
    simp only [r', Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.2.2 h.1)
  have d1 : Disjoint F (F.image r) := by
    rw [Finset.disjoint_left]
    rintro t h h'
    obtain ⟨⟨a, b, c⟩, hs, rfl⟩ := mem_image.mp h'
    have e := same hN (x := a) (y := b) hs h (by simp) (by simp [r])
    simp only [r, Prod.mk.injEq] at e
    exact hne a b c (Or.inl hs) e.1
  have d2 : Disjoint (F ∪ F.image r) (F.image r') := by
    rw [Finset.disjoint_left]
    rintro t h h'
    obtain ⟨⟨a, b, c⟩, hs, rfl⟩ := mem_image.mp h'
    rcases mem_union.mp h with h | h
    · have e := same hN (x := a) (y := b) hs h (by simp) (by simp [r'])
      simp only [r', Prod.mk.injEq] at e
      exact hne a b c (Or.inl hs) e.2.1.symm
    · obtain ⟨⟨a', b', c'⟩, hs', e'⟩ := mem_image.mp h
      simp only [r, r', Prod.mk.injEq] at e'
      have e := same hN (x := a) (y := b) hs hs' (by simp) (by simp [e'.2.1, e'.2.2])
      simp only [Prod.mk.injEq] at e
      exact hne a b c (Or.inl hs) (e.1.trans e'.2.2)
  have hu : univ.filter (fun e : Fin n × Fin n × Fin n => Gd F e.1 e.2.1 e.2.2) =
      (F ∪ F.image r) ∪ F.image r' := by
    ext ⟨x, y, z⟩
    rw [mem_filter]
    simp only [mem_univ, true_and, mem_union, mem_image, r, r', Prod.mk.injEq, Prod.exists]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨_, _, _, h, rfl, rfl, rfl⟩
      · exact Or.inl (Or.inr ⟨_, _, _, h, rfl, rfl, rfl⟩)
    · rintro ((h | ⟨a, b, c, h, rfl, rfl, rfl⟩) | ⟨a, b, c, h, rfl, rfl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  rw [hu, sum_union d2, sum_union d1, sum_image ir.injOn, sum_image ir'.injOn, sum_add_distrib,
    sum_add_distrib]

/-- Charges that cancel along inner edges are paid by the boundary. -/
theorem pairing {m : ℕ} [NeZero m] (c : ZMod m → Fin n) (φ : Fin n → Fin n → Fin n → ℝ)
    (l : Fin n → Fin n → ℝ) [DecidablePred fun e : Fin n × Fin n × Fin n => Gd F e.1 e.2.1 e.2.2]
    (hN : ∀ x y : Fin n, #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} ≤ 1)
    (hne : ∀ x y z, Gd F x y z → x ≠ y)
    (hl : ∀ i, 0 ≤ l (c i) (c (i + 1)))
    (h1 : ∀ x y z t, Gd F x y z → Gd F y x t → 0 ≤ φ x y z + φ y x t)
    (h2 : ∀ x y z, Gd F x y z → (∀ t, ¬ Gd F y x t) → -l x y ≤ φ x y z)
    (hb : ∀ x y z, Gd F x y z → (∀ t, ¬ Gd F y x t) → ∃ i, x = c i ∧ y = c (i + 1)) :
    -∑ i, l (c i) (c (i + 1)) ≤
      ∑ e ∈ univ.filter (fun e : Fin n × Fin n × Fin n => Gd F e.1 e.2.1 e.2.2),
        φ e.1 e.2.1 e.2.2 := by
  classical
  set D := univ.filter (fun e : Fin n × Fin n × Fin n => Gd F e.1 e.2.1 e.2.2) with hD
  have mD : ∀ {e}, e ∈ D ↔ Gd F e.1 e.2.1 e.2.2 := by simp [hD]
  let o : Fin n → Fin n → Fin n := fun x y => if h : ∃ t, Gd F x y t then h.choose else x
  have ho : ∀ {x y t}, Gd F x y t → o x y = t := fun {x y t} h => by
    have h' : ∃ t, Gd F x y t := ⟨t, h⟩
    simp only [o, dif_pos h']
    exact uniq hN hne h'.choose_spec h
  let P : Fin n × Fin n × Fin n → Prop := fun e => ∃ t, Gd F e.2.1 e.1 t
  let R : Fin n × Fin n × Fin n → Fin n × Fin n × Fin n := fun e => (e.2.1, e.1, o e.2.1 e.1)
  have hR : ∀ e ∈ D.filter P, R e ∈ D.filter P := fun e he => by
    obtain ⟨he, t, ht⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mD.mpr ?_, e.2.2, mD.mp he⟩
    change Gd F e.2.1 e.1 (o e.2.1 e.1)
    rwa [ho ht]
  have hRR : ∀ e ∈ D.filter P, R (R e) = e := fun e he => by
    have := ho (mD.mp (mem_filter.mp he).1)
    change (e.1, e.2.1, o e.1 e.2.1) = e
    rw [this]
  have s1 : 0 ≤ ∑ e ∈ D.filter P, φ e.1 e.2.1 e.2.2 := by
    have h := Finset.sum_nbij' (s := D.filter P) (t := D.filter P) (f := fun e => φ e.1 e.2.1 e.2.2)
      (g := fun e => φ (R e).1 (R e).2.1 (R e).2.2) R R hR hR hRR hRR
      (fun e he => by rw [hRR e he])
    have h' : 0 ≤ ∑ e ∈ D.filter P, (φ e.1 e.2.1 e.2.2 + φ (R e).1 (R e).2.1 (R e).2.2) :=
      sum_nonneg fun e he => h1 _ _ _ _ (mD.mp (mem_filter.mp he).1)
        (mD.mp (mem_filter.mp (hR e he)).1)
    rw [sum_add_distrib] at h'
    linarith
  let I : Fin n × Fin n × Fin n → ZMod m := fun e =>
    if h : ∃ i, e.1 = c i ∧ e.2.1 = c (i + 1) then h.choose else 0
  have hI : ∀ e ∈ D.filter (¬ P ·), e.1 = c (I e) ∧ e.2.1 = c (I e + 1) := fun e he => by
    obtain ⟨he, hp⟩ := mem_filter.mp he
    have h := hb _ _ _ (mD.mp he) fun t ht => hp ⟨t, ht⟩
    simp only [I, dif_pos h]
    exact h.choose_spec
  have s2 : -∑ i, l (c i) (c (i + 1)) ≤ ∑ e ∈ D.filter (¬ P ·), φ e.1 e.2.1 e.2.2 := by
    have inj : Set.InjOn I (D.filter (¬ P ·) : Set (Fin n × Fin n × Fin n)) := by
      intro e he e' he' h
      have a := hI e he
      have b := hI e' he'
      have x1 : e.1 = e'.1 := by rw [a.1, b.1, h]
      have x2 : e.2.1 = e'.2.1 := by rw [a.2, b.2, h]
      have g1 := mD.mp (mem_filter.mp (mem_coe.mp he)).1
      have g2 := mD.mp (mem_filter.mp (mem_coe.mp he')).1
      rw [← x1, ← x2] at g2
      exact Prod.ext x1 (Prod.ext x2 (uniq hN hne g1 g2))
    have h := sum_image (f := fun i => l (c i) (c (i + 1))) inj
    have h' : ∑ i ∈ (D.filter (¬ P ·)).image I, l (c i) (c (i + 1)) ≤
        ∑ i, l (c i) (c (i + 1)) := sum_le_univ_sum_of_nonneg hl
    have h'' : ∑ e ∈ D.filter (¬ P ·), -φ e.1 e.2.1 e.2.2 ≤
        ∑ e ∈ D.filter (¬ P ·), l (c (I e)) (c (I e + 1)) := sum_le_sum fun e he => by
      obtain ⟨a, b⟩ := hI e he
      rw [← a, ← b]
      have := h2 _ _ _ (mD.mp (mem_filter.mp he).1) fun t ht => (mem_filter.mp he).2 ⟨t, ht⟩
      linarith
    rw [sum_neg_distrib] at h''
    linarith
  rw [← sum_filter_add_sum_filter_not D P]
  linarith

/-- The triangles at a point, listed around it. -/
lemma star_sum (Y : Fin n → Fin n → Fin n → ℝ) (hY : ∀ x y z, Y x y z = Y y z x) (X : Fin n)
    (v : Fin 8 → Fin n) (S : Finset (Fin 8)) (hv : v.Injective)
    (hN : ∀ x y : Fin n, #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} ≤ 1)
    (hne : ∀ x y z, Gd F x y z → x ≠ y)
    (star : ∀ i ∈ S, Gd F X (v i) (v (i + 1)))
    (all : ∀ y z, Gd F X y z → ∃ i ∈ S, y = v i ∧ z = v (i + 1)) :
    ∑ t ∈ F, Y t.1 t.2.1 t.2.2 =
      ∑ t ∈ F with t.1 ≠ X ∧ t.2.1 ≠ X ∧ t.2.2 ≠ X, Y t.1 t.2.1 t.2.2 +
        ∑ i ∈ S, Y X (v i) (v (i + 1)) := by
  classical
  rw [← sum_filter_add_sum_filter_not F fun t => t.1 ≠ X ∧ t.2.1 ≠ X ∧ t.2.2 ≠ X]
  congr 1
  symm
  let T : Fin 8 → Fin n × Fin n × Fin n := fun i =>
    if (X, v i, v (i + 1)) ∈ F then (X, v i, v (i + 1))
    else if (v i, v (i + 1), X) ∈ F then (v i, v (i + 1), X) else (v (i + 1), X, v i)
  have hT : ∀ i ∈ S, T i ∈ F ∧ (T i = (X, v i, v (i + 1)) ∨ T i = (v i, v (i + 1), X) ∨
      T i = (v (i + 1), X, v i)) := fun i hi => by
    simp only [T]
    split_ifs with h h'
    · exact ⟨h, Or.inl rfl⟩
    · exact ⟨h', Or.inr (Or.inl rfl)⟩
    · exact ⟨((star i hi).resolve_left h).resolve_left h', Or.inr (Or.inr rfl)⟩
  refine sum_nbij T (fun i hi => ?_) (fun i hi j hj h => ?_) (fun t ht => ?_) (fun i hi => ?_)
  · obtain ⟨h1, h2⟩ := hT i hi
    refine mem_filter.mpr ⟨h1, ?_⟩
    rcases h2 with h | h | h <;> rw [h] <;> simp
  · have a := star i hi
    have b := star j hj
    have a1 := hne _ _ _ a
    have a2 := hne _ _ _ a.rot
    have a3 := hne _ _ _ a.rot.rot
    have b1 := hne _ _ _ b
    have b2 := hne _ _ _ b.rot
    have b3 := hne _ _ _ b.rot.rot
    apply hv
    rcases (hT i hi).2 with h1 | h1 | h1 <;> rcases (hT j hj).2 with h2 | h2 | h2 <;>
      rw [h1, h2] at h <;> simp only [Prod.mk.injEq] at h <;> grind
  · obtain ⟨hF, h⟩ := mem_filter.mp (mem_coe.mp ht)
    clear ht
    obtain ⟨a, b, c⟩ := t
    have key : ∀ y z, Gd F X y z → (X, y) ∈ [(a, b), (b, c), (c, a)] → ∃ i ∈ S, T i = (a, b, c) := by
      intro y z hg he
      obtain ⟨i, hi, rfl, rfl⟩ := all y z hg
      refine ⟨i, hi, ?_⟩
      obtain ⟨h1, h2⟩ := hT i hi
      refine same hN (x := X) (y := v i) h1 hF ?_ he
      rcases h2 with h2 | h2 | h2 <;> rw [h2] <;> simp
    by_cases h1 : a = X
    · subst h1; exact key b c (Or.inl hF) (by simp)
    by_cases h2 : b = X
    · subst h2; exact key c a (Or.inr (Or.inr hF)) (by simp)
    by_cases h3 : c = X
    · subst h3; exact key a b (Or.inr (Or.inl hF)) (by simp)
    · exact (h ⟨h1, h2, h3⟩).elim
  · rcases (hT i hi).2 with h | h | h <;> rw [h]
    · exact hY _ _ _
    · exact (hY _ _ _).symm
end Darts

section Estimates
open Real
def LL (x y z a : ℝ) : Prop :=
  1 ≤ x ∧ 0 < a ∧ x = y + z - 2 * √(y * z) * cos (a * π / 180) ∧ x < 4 * sin (a * π / 180) ^ 2
def VV (x y z a b d : ℝ) : Prop := LL x y z a ∧ LL y z x b ∧ LL z x y d ∧ a + b + d = 180
noncomputable def BB (x y z : ℝ) : ℝ := 100 * (√(4 * y * z - (y + z - x) ^ 2) / √3 - 1)
lemma LL.swap {x y z a : ℝ} (h : LL x y z a) : LL x z y a := by
  unfold LL at *; rw [mul_comm z y, add_comm z y]; exact h
lemma VV.rot {x y z a b d : ℝ} (h : VV x y z a b d) : VV y z x b d a :=
  ⟨h.2.1, h.2.2.1, h.1, by linarith [h.2.2.2]⟩
lemma VV.swap {x y z a b d : ℝ} (h : VV x y z a b d) : VV y x z b a d :=
  ⟨h.2.1.swap, h.1.swap, h.2.2.1.swap, by linarith [h.2.2.2]⟩
lemma BB_rot (x y z : ℝ) : BB x y z = BB y z x := by unfold BB; congr 4; ring
lemma BB_swap (x y z : ℝ) : BB x y z = BB y x z := by unfold BB; congr 4; ring
/-- A long boundary edge pays for its charge. -/
lemma pay {d p : ℝ} (hd : 1 ≤ d) (hp : |p| ≤ 45 * min 1 (max (d ^ 2 - 2) 0)) :
    0 ≤ 15 * min (d ^ 2 - 1) 1 ∧ -(100 * (d - 1)) ≤ p - 15 * min (d ^ 2 - 1) 1 := by
  have h := (abs_le.mp hp).1
  constructor
  · have : 0 ≤ min (d ^ 2 - 1) 1 := le_min (by nlinarith) zero_le_one
    linarith
  · rcases le_total (d ^ 2) 2 with h2 | h2
    · rw [max_eq_right (by linarith), min_eq_right (by norm_num)] at h
      have := min_le_left (d ^ 2 - 1) 1
      nlinarith
    · have h1 : 7 / 5 ≤ d := by nlinarith
      have := min_le_right (d ^ 2 - 1) 1
      rw [max_eq_left (by linarith)] at h
      rcases le_total (d ^ 2) 3 with h3 | h3
      · have := min_le_right 1 (d ^ 2 - 2)
        have : d ≤ 9 / 5 := by nlinarith
        nlinarith
      · have := min_le_left 1 (d ^ 2 - 2)
        have : 17 / 10 ≤ d := by nlinarith
        linarith
end Estimates
end FanCharge

namespace FanCharge
open Finset Real
section Main
variable {n : ℕ} (F : Finset (Fin n × Fin n × Fin n)) (d : Fin n → Fin n → ℝ)
  (g : Fin n → Fin n → Fin n → ℝ) (p : ℝ → ℝ → ℝ) (X : Fin n) (v : Fin 8 → Fin n) (f : Fin n → ℝ)
def Pd (x y z : Fin n) : ℝ := p (d x y ^ 2) (g z x y)
noncomputable def Hd (x y : Fin n) : ℝ := 15 * min (d x y ^ 2 - 1) 1
def FS (x y z : Fin n) : ℝ := f x * (60 - g x y z) + f y * (60 - g y z x) + f z * (60 - g z x y)
/-- The charge of a directed edge. -/
noncomputable def CHG (x y z : Fin n) : ℝ :=
  if x = X then (if y = v 0 ∨ y = v 4 then Pd d g p x y z else 0)
  else if y = X then (if x = v 0 ∨ x = v 4 then Pd d g p x y z else 0)
  else if z = X then Pd d g p x y z -
    (if x = v 1 ∨ x = v 2 ∨ x = v 5 ∨ x = v 6 then Hd d x y else 0)
  else (1 - max (f x + f y - 2 * f z) 0) * Hd d x y + Pd d g p x y z
theorem core {m : ℕ} [NeZero m] (c : ZMod m → Fin n) (H : ℝ)
    (hs : ∀ x y, d x y = d y x) (h0 : ∀ x y, 0 ≤ d x y) (hx : ∀ x, d x x = 0)
    (edges : ∀ x y : Fin n,
      #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} ≤ 1 ∧
      #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} +
        #{i | y = c i ∧ x = c (i + 1)} =
      #{t ∈ F | (y, x) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} +
        #{i | x = c i ∧ y = c (i + 1)})
    (face : ∀ x y z, Gd F x y z →
      VV (d y z ^ 2) (d z x ^ 2) (d x y ^ 2) (g x y z) (g y z x) (g z x y))
    (one : ∀ i, 1 ≤ d (c i) (c (i + 1)))
    (link : ∀ i, d (c i) (c (i + 1)) - 1 ≤ 2 * (2 - √3) * H)
    (area : ∑ t ∈ F, BB (d t.1 t.2.1 ^ 2) (d t.2.1 t.2.2 ^ 2) (d t.2.2 t.1 ^ 2) +
      100 * ∑ i, (d (c i) (c (i + 1)) - 1) + 200 * (√3 - 1) * H < 200)
    (S : Finset (Fin 8)) (inj : v.Injective) (star : ∀ i ∈ S, Gd F X (v i) (v (i + 1)))
    (all : ∀ y z, Gd F X y z → ∃ i ∈ S, y = v i ∧ z = v (i + 1))
    (rim : ∀ i ∈ S, ∀ z, Gd F (v (i + 1)) (v i) z →
      f (v i) + f (v (i + 1)) - 2 * f z ≤ if i ∈ [0, 3, 4, 7] then 1 else 0)
    (tri : ∀ x y z, x ≠ X → y ≠ X → z ≠ X → Gd F x y z → f x + f y - 2 * f z ≤ 2 ∧
      ∀ t, t ≠ X → Gd F y x t → f x + f y - f z - f t ≤ 1)
    (sum : 200 ≤ ∑ t ∈ F, FS g f t.1 t.2.1 t.2.2 + 140 * H)
    (bound : ∀ x y z, Gd F x y z → |Pd d g p x y z| ≤ 45 * min 1 (max (d x y ^ 2 - 2) 0))
    (ppair : ∀ x y z t, Gd F x y z → Gd F y x t → 0 ≤ Pd d g p x y z + Pd d g p y x t)
    (pface : ∀ x y z, Gd F x y z → f y + f z - 2 * f x ≤ 2 → f z + f x - 2 * f y ≤ 2 →
      f x + f y - 2 * f z ≤ 2 → FS g f x y z +
        ((1 - max (f x + f y - 2 * f z) 0) * Hd d x y + Pd d g p x y z) +
        ((1 - max (f y + f z - 2 * f x) 0) * Hd d y z + Pd d g p y z x) +
        ((1 - max (f z + f x - 2 * f y) 0) * Hd d z x + Pd d g p z x y) ≤
          BB (d x y ^ 2) (d y z ^ 2) (d z x ^ 2))
    (J : ℝ) (hJ : J = 0 ∨ ∃ x y z, Gd F x y z ∧ (∀ t, ¬ Gd F y x t) ∧ J = d x y - 1 ∧
      CHG d g p X v f x y z = 0)
    (hstar : ∑ i ∈ S, (FS g f X (v i) (v (i + 1)) + CHG d g p X v f X (v i) (v (i + 1)) +
        CHG d g p X v f (v i) (v (i + 1)) X + CHG d g p X v f (v (i + 1)) X (v i)) ≤
      ∑ i ∈ S, BB (d X (v i) ^ 2) (d (v i) (v (i + 1)) ^ 2) (d (v (i + 1)) X ^ 2) + 110 * J) :
    False := by
  classical
  have hN := fun x y => (edges x y).1
  have d1 : ∀ x y z, Gd F x y z → 1 ≤ d x y := fun x y z h => by
    have := (face x y z h).2.2.1.1
    have := h0 x y
    nlinarith
  have hne : ∀ x y z, Gd F x y z → x ≠ y := by
    rintro x y z h rfl
    have := d1 _ _ _ h
    rw [hx] at this; linarith
  have hHs : ∀ x y, Hd d x y = Hd d y x := fun x y => by unfold Hd; rw [hs]
  have hP : ∀ x y z, Gd F x y z → 0 ≤ Hd d x y ∧
      -(100 * (d x y - 1)) ≤ Pd d g p x y z - Hd d x y := fun x y z h =>
    pay (d1 x y z h) (bound x y z h)
  -- the edge opposite `X`
  have half : ∀ x y t, x ≠ X → y ≠ X → t ≠ X → Gd F x y X → Gd F y x t →
      0 ≤ CHG d g p X v f x y X + CHG d g p X v f y x t := by
    intro x y t nx ny nt h h'
    obtain ⟨i, hi, rfl, rfl⟩ := all _ _ h.rot.rot
    have hr := rim i hi t h'
    have hp := ppair _ _ _ _ h h'
    have hh := (hP _ _ _ h).1
    unfold CHG
    rw [if_neg nx, if_neg ny, if_pos rfl, if_neg ny, if_neg nx, if_neg nt, hHs (v (i + 1)) (v i),
      add_comm (f (v (i + 1))) (f (v i))]
    have e : (v i = v 1 ∨ v i = v 2 ∨ v i = v 5 ∨ v i = v 6) ↔ ¬ i ∈ [0, 3, 4, 7] := by
      rw [inj.eq_iff, inj.eq_iff, inj.eq_iff, inj.eq_iff]
      exact (by decide : ∀ i : Fin 8, (i = 1 ∨ i = 2 ∨ i = 5 ∨ i = 6) ↔ ¬ i ∈ [0, 3, 4, 7]) i
    by_cases hi' : i ∈ [0, 3, 4, 7]
    · rw [if_pos hi'] at hr
      rw [if_neg fun h => e.mp h hi']
      have : max (f (v i) + f (v (i + 1)) - 2 * f t) 0 ≤ 1 := max_le hr zero_le_one
      have := mul_nonneg (sub_nonneg.mpr this) hh
      linarith
    · rw [if_neg hi'] at hr
      rw [if_pos (e.mpr hi'), max_eq_right hr]
      linarith
  have c1 : ∀ x y z t, Gd F x y z → Gd F y x t →
      0 ≤ CHG d g p X v f x y z + CHG d g p X v f y x t := by
    intro x y z t h h'
    have hp := ppair _ _ _ _ h h'
    have nxy := hne _ _ _ h
    by_cases h1 : x = X
    · have h2 : y ≠ X := fun h => nxy (h1.trans h.symm)
      unfold CHG
      rw [if_pos h1, if_neg h2, if_pos h1]
      split_ifs <;> linarith
    by_cases h2 : y = X
    · unfold CHG
      rw [if_neg h1, if_pos h2, if_pos h2]
      split_ifs <;> linarith
    by_cases h3 : z = X
    · by_cases h4 : t = X
      · subst h3; subst h4
        obtain ⟨i, -, a, b⟩ := all _ _ h.rot.rot
        obtain ⟨j, -, a', b'⟩ := all _ _ h'.rot.rot
        have e1 := inj (b.symm.trans a')
        have e2 := inj (a.symm.trans b')
        rw [← e1] at e2
        exact ((by decide : ∀ i : Fin 8, i ≠ i + 1 + 1) i e2).elim
      · subst h3; exact half x y t h1 h2 h4 h h'
    by_cases h4 : t = X
    · subst h4; rw [add_comm]; exact half y x z h2 h1 h3 h' h
    · have a := tri x y z h1 h2 h3 h
      have b := (tri y x t h2 h1 h4 h').1
      have e := a.2 t h4 h'
      have hh := (hP _ _ _ h).1
      unfold CHG
      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h2, if_neg h1, if_neg h4, hHs y x]
      have : max (f x + f y - 2 * f z) 0 + max (f y + f x - 2 * f t) 0 ≤ 2 := by
        rcases max_cases (f x + f y - 2 * f z) 0 with ⟨q, -⟩ | ⟨q, -⟩ <;>
        rcases max_cases (f y + f x - 2 * f t) 0 with ⟨q', -⟩ | ⟨q', -⟩ <;> rw [q, q'] <;>
        linarith [a.1]
      have := mul_nonneg (sub_nonneg.mpr this) hh
      linarith
  have c2 : ∀ x y z, Gd F x y z → -(100 * (d x y - 1)) ≤ CHG d g p X v f x y z := by
    intro x y z h
    obtain ⟨a, b⟩ := hP _ _ _ h
    have := d1 _ _ _ h
    unfold CHG
    split_ifs with h1 h2 h3 h4 h5 h6 <;> try linarith
    have q : max (f x + f y - 2 * f z) 0 ≤ 2 := max_le (tri x y z h1 h3 h5 h).1 (by norm_num)
    have := mul_nonneg (sub_nonneg.mpr q) a
    linarith
  have hb : ∀ x y z, Gd F x y z → (∀ t, ¬ Gd F y x t) → ∃ i, x = c i ∧ y = c (i + 1) := by
    intro x y z h h'
    have a : 0 < #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} := by
      rw [Finset.card_pos]
      rcases h with h | h | h
      · exact ⟨_, mem_filter.mpr ⟨h, by simp⟩⟩
      · exact ⟨_, mem_filter.mpr ⟨h, by simp⟩⟩
      · exact ⟨_, mem_filter.mpr ⟨h, by simp⟩⟩
    have b : #{t ∈ F | (y, x) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨a, b, e⟩ ht hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h' _ (Or.inl ht)
      · exact h' _ (Or.inr (Or.inr ht))
      · exact h' _ (Or.inr (Or.inl ht))
    have e := (edges x y).2
    rw [b] at e
    have : 0 < #{i | x = c i ∧ y = c (i + 1)} := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp this
    exact ⟨i, (mem_filter.mp hi).2⟩
  have d1' : ∀ i, 0 ≤ 100 * (d (c i) (c (i + 1)) - 1) := fun i => by linarith [one i]
  have paid : 100 * J - 100 * ∑ i, (d (c i) (c (i + 1)) - 1) ≤
      ∑ e ∈ univ.filter (fun e : Fin n × Fin n × Fin n => Gd F e.1 e.2.1 e.2.2),
        CHG d g p X v f e.1 e.2.1 e.2.2 := by
    rcases hJ with rfl | ⟨a, b, e, h, h', rfl, hz⟩
    · have := pairing c (CHG d g p X v f) (fun x y => 100 * (d x y - 1)) hN hne d1' c1
        (fun x y z h _ => c2 x y z h) hb
      rw [← Finset.mul_sum] at this
      linarith
    · have := pairing c (fun x y z => CHG d g p X v f x y z -
          if (x, y, z) = (a, b, e) then 100 * (d a b - 1) else 0) (fun x y => 100 * (d x y - 1))
        hN hne d1' (fun x y z t k k' => by
          rw [if_neg, if_neg]
          · have := c1 x y z t k k'; linarith
          · intro q
            simp only [Prod.mk.injEq] at q
            obtain ⟨rfl, rfl, rfl⟩ := q
            exact h' _ k
          · intro q
            simp only [Prod.mk.injEq] at q
            obtain ⟨rfl, rfl, rfl⟩ := q
            exact h' _ k')
        (fun x y z k _ => by
          by_cases q : (x, y, z) = (a, b, e)
          · rw [if_pos q]
            simp only [Prod.mk.injEq] at q
            obtain ⟨rfl, rfl, rfl⟩ := q
            rw [hz]; linarith
          · rw [if_neg q]
            have := c2 x y z k; linarith) hb
      rw [← Finset.mul_sum] at this
      have e2 : ∑ q ∈ univ.filter (fun e : Fin n × Fin n × Fin n => Gd F e.1 e.2.1 e.2.2),
          (if (q.1, q.2.1, q.2.2) = (a, b, e) then 100 * (d a b - 1) else 0) =
          100 * (d a b - 1) := by
        have hm : (a, b, e) ∈ univ.filter
            (fun e : Fin n × Fin n × Fin n => Gd F e.1 e.2.1 e.2.2) :=
          mem_filter.mpr ⟨mem_univ _, h⟩
        rw [Finset.sum_eq_single_of_mem (a, b, e) hm fun q _ hq => if_neg hq]
        exact if_pos rfl
      have e3 := this.trans_eq (Finset.sum_sub_distrib _ _)
      linarith
  rw [← dart_sum (CHG d g p X v f) hN hne] at paid
  have total : ∑ t ∈ F, (FS g f t.1 t.2.1 t.2.2 + CHG d g p X v f t.1 t.2.1 t.2.2 +
      CHG d g p X v f t.2.1 t.2.2 t.1 + CHG d g p X v f t.2.2 t.1 t.2.1 -
      BB (d t.1 t.2.1 ^ 2) (d t.2.1 t.2.2 ^ 2) (d t.2.2 t.1 ^ 2)) ≤ 110 * J := by
    rw [star_sum (F := F) (fun x y z => FS g f x y z + CHG d g p X v f x y z +
      CHG d g p X v f y z x + CHG d g p X v f z x y -
      BB (d x y ^ 2) (d y z ^ 2) (d z x ^ 2)) (fun x y z => by
        rw [BB_rot (d x y ^ 2)]
        unfold FS; ring) X v S inj hN hne star all]
    have a : ∑ t ∈ F with t.1 ≠ X ∧ t.2.1 ≠ X ∧ t.2.2 ≠ X,
        (FS g f t.1 t.2.1 t.2.2 + CHG d g p X v f t.1 t.2.1 t.2.2 +
        CHG d g p X v f t.2.1 t.2.2 t.1 + CHG d g p X v f t.2.2 t.1 t.2.1 -
        BB (d t.1 t.2.1 ^ 2) (d t.2.1 t.2.2 ^ 2) (d t.2.2 t.1 ^ 2)) ≤ 0 := by
      refine Finset.sum_nonpos fun t ht => ?_
      obtain ⟨ht, a, b, e⟩ := mem_filter.mp ht
      have h : Gd F t.1 t.2.1 t.2.2 := Or.inl ht
      have := pface _ _ _ h (tri _ _ _ b e a h.rot).1 (tri _ _ _ e a b h.rot.rot).1
        (tri _ _ _ a b e h).1
      unfold CHG
      rw [if_neg a, if_neg b, if_neg e, if_neg b, if_neg e, if_neg a, if_neg e, if_neg a, if_neg b]
      linarith
    have b : ∑ i ∈ S, (FS g f X (v i) (v (i + 1)) + CHG d g p X v f X (v i) (v (i + 1)) +
        CHG d g p X v f (v i) (v (i + 1)) X + CHG d g p X v f (v (i + 1)) X (v i) -
        BB (d X (v i) ^ 2) (d (v i) (v (i + 1)) ^ 2) (d (v (i + 1)) X ^ 2)) ≤ 110 * J := by
      rw [Finset.sum_sub_distrib]; linarith
    exact (add_le_add a b).trans (by rw [zero_add])
  have e : ∑ t ∈ F, (FS g f t.1 t.2.1 t.2.2 + CHG d g p X v f t.1 t.2.1 t.2.2 +
      CHG d g p X v f t.2.1 t.2.2 t.1 + CHG d g p X v f t.2.2 t.1 t.2.1 -
      BB (d t.1 t.2.1 ^ 2) (d t.2.1 t.2.2 ^ 2) (d t.2.2 t.1 ^ 2)) =
      ∑ t ∈ F, FS g f t.1 t.2.1 t.2.2 + ∑ t ∈ F, (CHG d g p X v f t.1 t.2.1 t.2.2 +
        CHG d g p X v f t.2.1 t.2.2 t.1 + CHG d g p X v f t.2.2 t.1 t.2.1) -
        ∑ t ∈ F, BB (d t.1 t.2.1 ^ 2) (d t.2.1 t.2.2 ^ 2) (d t.2.2 t.1 ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [e] at total
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : 0 ≤ √3 := Real.sqrt_nonneg 3
  have l3 : 1.732 ≤ √3 := by nlinarith
  have u3 : √3 ≤ 1.7321 := by nlinarith
  have H0 : 0 ≤ H := by
    have a := link 0
    have b := d1' 0
    by_contra hc
    push Not at hc
    nlinarith
  have hJ' : J ≤ 2 * (2 - √3) * H := by
    rcases hJ with rfl | ⟨a, b, e, h, h', rfl, -⟩
    · exact mul_nonneg (by linarith) H0
    · obtain ⟨i, rfl, rfl⟩ := hb _ _ _ h h'
      exact link i
  nlinarith
end Main
end FanCharge

namespace FanCharge
open Finset Real
section Star
variable {n : ℕ} (F : Finset (Fin n × Fin n × Fin n)) (d : Fin n → Fin n → ℝ)
  (g : Fin n → Fin n → Fin n → ℝ) (p : ℝ → ℝ → ℝ) (X : Fin n) (v : Fin 8 → Fin n) (f : Fin n → ℝ)
/-- The estimate for two triangles with a common side, or one with a free side. -/
def PairEst : Prop := ∀ u v z m n e : ℝ, VV u v z m n e → ∀ b d D : ℝ,
  ((∃ x y a, VV x y z a b d ∧ d + e ≤ 180 ∧ D = BB x y z - p x a + 15 * min (x - 1) 1) ∨
    b = 60 ∧ d = 120 ∧ D = 110 * (√z - 1)) →
  5 / 3 * (e - 60) + (if min d e > 60 then 2 / 3 else 0) * (b + m - 120) + p v n + p u m ≤
    D + BB u v z
noncomputable def pick (a b : ℝ) : ℝ := if min a b > 60 then 1 else 5 / 3
lemma pick_or (a b : ℝ) : pick a b = 1 ∨ pick a b = 5 / 3 := by unfold pick; split_ifs <;> simp
variable (hs : ∀ x y, d x y = d y x) (h0 : ∀ x y, 0 ≤ d x y)
  (face : ∀ x y z, Gd F x y z →
    VV (d y z ^ 2) (d z x ^ 2) (d x y ^ 2) (g x y z) (g y z x) (g z x y))
  (pair : ∀ x y z t, Gd F x y z → Gd F y x t → g z x y + g t y x ≤ 180) (est : PairEst p)
include hs face pair est in
lemma fwd {a b e : Fin n} (h : Gd F X a b) (h' : Gd F X b e) (fX : f X = 5 / 3) (fa : f a = 0)
    (fb : f b = pick (g e X b) (g a b X)) (fe : f e = 5 / 3) :
    FS g f X a b + FS g f X b e + Pd d g p X a b + Pd d g p a b X + Pd d g p b e X - Hd d b e ≤
      BB (d X a ^ 2) (d a b ^ 2) (d b X ^ 2) + BB (d X b ^ 2) (d b e ^ 2) (d e X ^ 2) := by
  have v1 := face _ _ _ h
  have v2 := face _ _ _ h'
  have s1 := v1.2.2.2
  have s2 := v2.2.2.2
  rw [hs X b] at v2
  have k := est _ _ _ _ _ _ v1.rot.rot _ _ _ (Or.inl ⟨_, _, _, v2, pair _ _ _ _ h' h.rot.rot, rfl⟩)
  rw [← BB_rot (d b X ^ 2), hs b X] at k
  unfold FS Pd Hd
  rw [fX, fa, fb, fe]
  unfold pick
  rw [hs b X]
  split_ifs at k ⊢ <;> linarith
include hs face pair est in
lemma bwd {a b e : Fin n} (h : Gd F X a b) (h' : Gd F X b e) (fX : f X = 5 / 3) (fa : f a = 5 / 3)
    (fb : f b = pick (g a b X) (g e X b)) (fe : f e = 0) :
    FS g f X a b + FS g f X b e + Pd d g p a b X - Hd d a b + Pd d g p b e X + Pd d g p e X b ≤
      BB (d X a ^ 2) (d a b ^ 2) (d b X ^ 2) + BB (d X b ^ 2) (d b e ^ 2) (d e X ^ 2) := by
  have v1 := face _ _ _ h
  have v2 := face _ _ _ h'
  have s1 := v1.2.2.2
  have s2 := v2.2.2.2
  rw [hs b X] at v1
  have k := est _ _ _ _ _ _ v2.swap _ _ _ (Or.inl ⟨_, _, _, v1.rot.swap.rot.rot,
    by linarith [pair _ _ _ _ h' h.rot.rot], rfl⟩)
  have b1 : BB (d a b ^ 2) (d X a ^ 2) (d X b ^ 2) = BB (d X a ^ 2) (d a b ^ 2) (d X b ^ 2) :=
    BB_swap _ _ _
  have b2 : BB (d e X ^ 2) (d b e ^ 2) (d X b ^ 2) = BB (d X b ^ 2) (d b e ^ 2) (d e X ^ 2) := by
    rw [BB_swap, ← BB_rot]
  rw [b1, b2] at k
  unfold FS Pd Hd
  rw [fX, fa, fb, fe]
  unfold pick
  rw [hs b X]
  split_ifs at k ⊢ <;> linarith
include h0 face est in
lemma fwd1 {a b : Fin n} (h : Gd F X a b) (fX : f X = 5 / 3) (fa : f a = 0)
    (fb : f b = pick 120 (g a b X)) :
    FS g f X a b + Pd d g p X a b + Pd d g p a b X ≤
      BB (d X a ^ 2) (d a b ^ 2) (d b X ^ 2) + 110 * (d b X - 1) := by
  have v1 := face _ _ _ h
  have s1 := v1.2.2.2
  have k := est _ _ _ _ _ _ v1.rot.rot _ _ _ (Or.inr ⟨rfl, rfl, rfl⟩)
  rw [Real.sqrt_sq (h0 _ _)] at k
  unfold FS Pd
  rw [fX, fa, fb]
  unfold pick
  split_ifs at k ⊢ <;> linarith
include h0 face est in
lemma bwd1 {b e : Fin n} (h : Gd F X b e) (fX : f X = 5 / 3)
    (fb : f b = pick 120 (g e X b)) (fe : f e = 0) :
    FS g f X b e + Pd d g p b e X + Pd d g p e X b ≤
      BB (d X b ^ 2) (d b e ^ 2) (d e X ^ 2) + 110 * (d X b - 1) := by
  have v1 := face _ _ _ h
  have s1 := v1.2.2.2
  have k := est _ _ _ _ _ _ v1.swap _ _ _ (Or.inr ⟨rfl, rfl, rfl⟩)
  have b2 : BB (d e X ^ 2) (d b e ^ 2) (d X b ^ 2) = BB (d X b ^ 2) (d b e ^ 2) (d e X ^ 2) := by
    rw [BB_swap, ← BB_rot]
  rw [Real.sqrt_sq (h0 _ _), b2] at k
  unfold FS Pd
  rw [fX, fb, fe]
  unfold pick
  split_ifs at k ⊢ <;> linarith
/-- The charges in one triangle at `X`. -/
lemma star3 (inj : v.Injective) (i : Fin 8) (hi : v i ≠ X) (hj : v (i + 1) ≠ X) :
    CHG d g p X v f X (v i) (v (i + 1)) + CHG d g p X v f (v i) (v (i + 1)) X +
      CHG d g p X v f (v (i + 1)) X (v i) =
    (if i = 0 ∨ i = 4 then Pd d g p X (v i) (v (i + 1)) else 0) +
      (Pd d g p (v i) (v (i + 1)) X -
        if i = 1 ∨ i = 2 ∨ i = 5 ∨ i = 6 then Hd d (v i) (v (i + 1)) else 0) +
      (if i + 1 = 0 ∨ i + 1 = 4 then Pd d g p (v (i + 1)) X (v i) else 0) := by
  unfold CHG
  simp only [if_neg hi, if_neg hj, if_true, inj.eq_iff]
end Star
end FanCharge
open FanCharge Finset Real in
theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro m n _ q c F g H N M G d L V B ⟨edges, face, pair, lk, area⟩
    ⟨X, v, S, inj, shape, star, all, fam⟩ ⟨p, cert⟩
  have hs : ∀ x y, d x y = d y x := fun x y => dist_comm _ _
  have h0 : ∀ x y, 0 ≤ d x y := fun x y => dist_nonneg
  have face' : ∀ x y z, Gd F x y z →
    VV (d y z ^ 2) (d z x ^ 2) (d x y ^ 2) (g x y z) (g y z x) (g z x y) := face
  have d1 : ∀ x y z, Gd F x y z → x ≠ y := by
    rintro x y z h rfl
    have h1 := (face' _ _ _ h).2.2.1.1
    have h2 : d x x = 0 := dist_self _
    rw [h2] at h1; norm_num at h1
  have est : PairEst p := fun u v z m n e h => (cert u v z m n e h).2.2.2
  have nx : ∀ i ∈ S, v i ≠ X ∧ v (i + 1) ≠ X := fun i hi =>
    ⟨(d1 _ _ _ (star i hi)).symm, d1 _ _ _ (Gd.rot (Gd.rot (star i hi)))⟩
  have fin : ∀ a : Fin 4 → ℝ, (∀ i, a i = 1 ∨ a i = 5 / 3) →
      (∀ f : Fin n → ℝ, f X = 5 / 3 → (∀ i ∈ S,
        f (v i) = (![0, a 0, 5 / 3, a 1, 0, a 2, 5 / 3, a 3] : Fin 8 → ℝ) i ∧
        f (v (i + 1)) = (![0, a 0, 5 / 3, a 1, 0, a 2, 5 / 3, a 3] : Fin 8 → ℝ) (i + 1)) →
        ∃ J, (J = 0 ∨ ∃ x y z, Gd F x y z ∧ (∀ t, ¬ Gd F y x t) ∧ J = d x y - 1 ∧
          CHG d g p X v f x y z = 0) ∧
        ∑ i ∈ S, (FS g f X (v i) (v (i + 1)) + (CHG d g p X v f X (v i) (v (i + 1)) +
          CHG d g p X v f (v i) (v (i + 1)) X + CHG d g p X v f (v (i + 1)) X (v i))) ≤
        ∑ i ∈ S, BB (d X (v i) ^ 2) (d (v i) (v (i + 1)) ^ 2) (d (v (i + 1)) X ^ 2) + 110 * J) →
      False := by
    intro a ha hJ
    obtain ⟨f, fX, rim, tri, sum⟩ := fam a ha
    obtain ⟨J, hJ, hst⟩ := hJ f fX fun i hi => ⟨(rim i hi).1, (rim i hi).2.1⟩
    refine core F d g p X v f c H hs h0 (fun x => dist_self _) edges face' (fun i => (lk i).1)
      (fun i => (lk i).2) area S inj star all (fun i hi z hz => ?_) tri sum
      (fun x y z h => (cert _ _ _ _ _ _ (face' _ _ _ h).rot.rot).1)
      (fun x y z t h h' => ?_) (fun x y z h a1 a2 a3 => ?_) J hJ
      (le_of_eq_of_le (Finset.sum_congr rfl fun i _ => by ring) hst)
    · rw [(rim i hi).1, (rim i hi).2.1]
      exact (rim i hi).2.2 z hz
    · have w := face' _ _ _ h'
      rw [hs y x] at w
      have := (cert _ _ _ _ _ _ (face' _ _ _ h).rot.rot).2.1 _ _ _ _ _ w (pair _ _ _ _ h h')
      unfold Pd
      rwa [hs y x]
    · have := (cert _ _ _ _ _ _ (face' _ _ _ h)).2.2.1 _ _ _ a1 a2 a3
      rw [BB_rot]
      change _ ≤ BB _ _ _ at this
      unfold FS Pd Hd
      linarith
  have K : ((0 : Fin 8) + 1 = 1) ∧ ((1 : Fin 8) + 1 = 2) ∧ ((2 : Fin 8) + 1 = 3) ∧
    ((3 : Fin 8) + 1 = 4) ∧ ((4 : Fin 8) + 1 = 5) ∧ ((5 : Fin 8) + 1 = 6) ∧
    ((6 : Fin 8) + 1 = 7) ∧ ((7 : Fin 8) + 1 = 0) := by decide
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7⟩ := K
  have base : 0 ∈ S ∧ 1 ∈ S ∧ 2 ∈ S ∧ 3 ∈ S := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at shape
    rcases shape with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨m0, m1, m2, m3⟩ := base
  have t0 : Gd F X (v 0) (v 1) := star 0 m0
  have t1 : Gd F X (v 1) (v 2) := star 1 m1
  have t2 : Gd F X (v 2) (v 3) := star 2 m2
  have t3 : Gd F X (v 3) (v 4) := star 3 m3
  let A0 := pick (g (v 2) X (v 1)) (g (v 0) (v 1) X)
  let A1 := pick (g (v 2) (v 3) X) (g (v 4) X (v 3))
  have four : ∀ (f : Fin n → ℝ) (a2 a3 : ℝ), f X = 5 / 3 → (∀ i ∈ S,
        f (v i) = (![0, A0, 5 / 3, A1, 0, a2, 5 / 3, a3] : Fin 8 → ℝ) i ∧
        f (v (i + 1)) = (![0, A0, 5 / 3, A1, 0, a2, 5 / 3, a3] : Fin 8 → ℝ) (i + 1)) →
      ∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 8)), (FS g f X (v i) (v (i + 1)) +
        (CHG d g p X v f X (v i) (v (i + 1)) + CHG d g p X v f (v i) (v (i + 1)) X +
          CHG d g p X v f (v (i + 1)) X (v i))) ≤
      ∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 8)),
        BB (d X (v i) ^ 2) (d (v i) (v (i + 1)) ^ 2) (d (v (i + 1)) X ^ 2) := by
    intro f a2 a3 fX hf
    have e1 := fwd F d g p X f hs face' pair est t0 t1 fX (hf 0 m0).1 (hf 0 m0).2 (hf 1 m1).2
    have e2 := bwd F d g p X f hs face' pair est t2 t3 fX (hf 2 m2).1 (hf 2 m2).2 (hf 3 m3).2
    have s4 : ∀ φ : Fin 8 → ℝ, ∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 8)), φ i =
        φ 0 + (φ 1 + (φ 2 + φ 3)) := fun φ => by
      rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    have c0 := star3 d g p X v f inj 0 (nx 0 m0).1 (nx 0 m0).2
    have c1 := star3 d g p X v f inj 1 (nx 1 m1).1 (nx 1 m1).2
    have c2 := star3 d g p X v f inj 2 (nx 2 m2).1 (nx 2 m2).2
    have c3 := star3 d g p X v f inj 3 (nx 3 m3).1 (nx 3 m3).2
    rw [s4, s4, c0, c1, c2, c3]
    simp only [k0, k1, k2, k3, Fin.reduceEq, or_self, or_false, false_or, true_or, or_true, if_true,
      if_false]
    linarith
  simp only [List.mem_cons, List.not_mem_nil, or_false] at shape
  rcases shape with rfl | rfl | rfl | rfl
  · have t4 : Gd F X (v 4) (v 5) := star 4 (mem_univ _)
    have t5 : Gd F X (v 5) (v 6) := star 5 (mem_univ _)
    have t6 : Gd F X (v 6) (v 7) := star 6 (mem_univ _)
    have t7 : Gd F X (v 7) (v 0) := star 7 (mem_univ _)
    refine fin ![A0, A1, pick (g (v 6) X (v 5)) (g (v 4) (v 5) X),
      pick (g (v 6) (v 7) X) (g (v 0) X (v 7))] (fun i => ?_) fun f fX hf => ⟨0, Or.inl rfl, ?_⟩
    · fin_cases i <;> exact pick_or _ _
    have h4 := four f _ _ fX hf
    have e1 := fwd F d g p X f hs face' pair est t4 t5 fX (hf 4 (mem_univ _)).1
      (hf 4 (mem_univ _)).2 (hf 5 (mem_univ _)).2
    have e2 := bwd F d g p X f hs face' pair est t6 t7 fX (hf 6 (mem_univ _)).1
      (hf 6 (mem_univ _)).2 (hf 7 (mem_univ _)).2
    have s8 : ∀ φ : Fin 8 → ℝ, ∑ i, φ i = ∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 8)), φ i +
        (φ 4 + (φ 5 + (φ 6 + φ 7))) := fun φ => by
      rw [Fin.sum_univ_eight, sum_insert (by decide), sum_insert (by decide),
        sum_insert (by decide), sum_singleton]; ring
    have c0 := star3 d g p X v f inj 4 (nx 4 (mem_univ _)).1 (nx 4 (mem_univ _)).2
    have c1 := star3 d g p X v f inj 5 (nx 5 (mem_univ _)).1 (nx 5 (mem_univ _)).2
    have c2 := star3 d g p X v f inj 6 (nx 6 (mem_univ _)).1 (nx 6 (mem_univ _)).2
    have c3 := star3 d g p X v f inj 7 (nx 7 (mem_univ _)).1 (nx 7 (mem_univ _)).2
    rw [s8, s8, c0, c1, c2, c3]
    simp only [k4, k5, k6, k7, Fin.reduceEq, or_self, or_false, false_or, true_or, or_true, if_true,
      if_false]
    linarith
  · refine fin ![A0, A1, 1, 1] (fun i => ?_) fun f fX hf => ⟨0, Or.inl rfl, ?_⟩
    · fin_cases i
      · exact pick_or _ _
      · exact pick_or _ _
      · exact Or.inl rfl
      · exact Or.inl rfl
    have h4 := four f _ _ fX hf
    linarith
  · have m4 : (4 : Fin 8) ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) := by decide
    have t4 : Gd F X (v 4) (v 5) := star 4 m4
    refine fin ![A0, A1, pick 120 (g (v 4) (v 5) X), 1] (fun i => ?_) fun f fX hf =>
      ⟨d (v 5) X - 1, Or.inr ⟨v 5, X, v 4, t4.rot.rot, fun t ht => ?_, rfl, ?_⟩, ?_⟩
    · fin_cases i
      · exact pick_or _ _
      · exact pick_or _ _
      · exact pick_or _ _
      · exact Or.inl rfl
    · obtain ⟨i, hi, h, -⟩ := all _ _ ht
      rw [← inj h] at hi
      exact absurd hi (by decide)
    · have h5 : v 5 ≠ X := (nx 4 m4).2
      have h6 : ¬ (v 5 = v 0 ∨ v 5 = v 4) := by
        rintro (h | h)
        · exact absurd (inj h) (by decide)
        · exact absurd (inj h) (by decide)
      unfold CHG
      rw [if_neg h5, if_pos rfl, if_neg h6]
    have h4 := four f _ _ fX hf
    have e1 := fwd1 F d g p X f h0 face' est t4 fX (hf 4 m4).1 (hf 4 m4).2
    have s5 : ∀ φ : Fin 8 → ℝ, ∑ i ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)), φ i =
        ∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 8)), φ i + φ 4 := fun φ => by
      rw [show ({0, 1, 2, 3, 4} : Finset (Fin 8)) = insert 4 {0, 1, 2, 3} by decide,
        sum_insert (by decide), add_comm]
    have c0 := star3 d g p X v f inj 4 (nx 4 m4).1 (nx 4 m4).2
    rw [s5, s5, c0]
    simp only [k4, Fin.reduceEq, or_self, or_false, false_or, true_or, or_true, if_true,
      if_false]
    linarith
  · have m7 : (7 : Fin 8) ∈ ({0, 1, 2, 3, 7} : Finset (Fin 8)) := by decide
    have t7 : Gd F X (v 7) (v 0) := star 7 m7
    refine fin ![A0, A1, 1, pick 120 (g (v 0) X (v 7))] (fun i => ?_) fun f fX hf =>
      ⟨d X (v 7) - 1, Or.inr ⟨X, v 7, v 0, t7, fun t ht => ?_, rfl, ?_⟩, ?_⟩
    · fin_cases i
      · exact pick_or _ _
      · exact pick_or _ _
      · exact Or.inl rfl
      · exact pick_or _ _
    · obtain ⟨i, hi, -, h⟩ := all _ _ ht.rot
      have h := inj h
      exact (by decide : ∀ i ∈ ({0, 1, 2, 3, 7} : Finset (Fin 8)), 7 ≠ i + 1) i hi h
    · have h6 : ¬ (v 7 = v 0 ∨ v 7 = v 4) := by
        rintro (h | h)
        · exact absurd (inj h) (by decide)
        · exact absurd (inj h) (by decide)
      unfold CHG
      rw [if_pos rfl, if_neg h6]
    have h4 := four f _ _ fX hf
    have e1 := bwd1 F d g p X f h0 face' est t7 fX (hf 7 m7).1 (hf 7 m7).2
    have s5 : ∀ φ : Fin 8 → ℝ, ∑ i ∈ ({0, 1, 2, 3, 7} : Finset (Fin 8)), φ i =
        ∑ i ∈ ({0, 1, 2, 3} : Finset (Fin 8)), φ i + φ 7 := fun φ => by
      rw [show ({0, 1, 2, 3, 7} : Finset (Fin 8)) = insert 7 {0, 1, 2, 3} by decide,
        sum_insert (by decide), add_comm]
    have c0 := star3 d g p X v f inj 7 (nx 7 m7).1 (nx 7 m7).2
    rw [s5, s5, c0]
    simp only [k7, Fin.reduceEq, or_self, or_false, false_or, true_or, or_true, if_true,
      if_false]
    linarith
