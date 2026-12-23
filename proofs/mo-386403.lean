import OMAStatements.S_mo_386403
import Mathlib
namespace OMA.P_mo_386403
open OMA.S_mo_386403

def V : Set Plane := {(1, 2), (2, 1), (2, -1), (1, -2), (-1, -2), (-2, -1), (-2, 1), (-1, 2)}

lemma memV {p : Plane} (hp : p ∈ V) :
    p = (1, 2) ∨ p = (2, 1) ∨ p = (2, -1) ∨ p = (1, -2) ∨ p = (-1, -2) ∨ p = (-2, -1) ∨
      p = (-2, 1) ∨ p = (-1, 2) := by
  simpa [V] using hp

lemma circ {p : Plane} (hp : p ∈ V) : p.1 ^ 2 + p.2 ^ 2 = 5 := by
  rcases memV hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

def D : Set Plane := {y | y.1 ^ 2 + y.2 ^ 2 ≤ 5}

lemma convexD : Convex ℝ D := by
  intro x hx y hy a b ha hb hab
  simp only [D, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at *
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg ha hb, sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2),
    mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg (x.1 - y.1)) (sq_nonneg (x.2 - y.2)))]

lemma hullD : convexHull ℝ V ⊆ D :=
  convexHull_min (fun p hp => le_of_eq (circ hp)) convexD

lemma extreme : (convexHull ℝ V).extremePoints ℝ = V := by
  apply Set.Subset.antisymm extremePoints_convexHull_subset
  intro x hx
  rw [mem_extremePoints]
  refine ⟨subset_convexHull ℝ V hx, fun x₁ h₁ x₂ h₂ hseg => ?_⟩
  obtain ⟨a, b, ha, hb, hab, hx'⟩ := hseg
  have c1 := hullD h₁
  have c2 := hullD h₂
  have c0 := circ hx
  simp only [D, Set.mem_ofPred_eq] at c1 c2
  have e1 : x.1 = a * x₁.1 + b * x₂.1 := by rw [← hx']; simp
  have e2 : x.2 = a * x₁.2 + b * x₂.2 := by rw [← hx']; simp
  have hb' : b = 1 - a := by linarith
  subst hb'
  have key : a * (1 - a) * ((x₁.1 - x₂.1) ^ 2 + (x₁.2 - x₂.2) ^ 2) ≤ 0 := by
    rw [e1, e2] at c0
    nlinarith
  have hab' : 0 < a * (1 - a) := mul_pos ha hb
  have hz : (x₁.1 - x₂.1) ^ 2 + (x₁.2 - x₂.2) ^ 2 ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith
  have d1 : x₁.1 = x₂.1 := by nlinarith [sq_nonneg (x₁.1 - x₂.1), sq_nonneg (x₁.2 - x₂.2)]
  have d2 : x₁.2 = x₂.2 := by nlinarith [sq_nonneg (x₁.1 - x₂.1), sq_nonneg (x₁.2 - x₂.2)]
  have f1 : x₁ = x := Prod.ext (by rw [e1, ← d1]; ring) (by rw [e2, ← d2]; ring)
  have f2 : x₂ = x := Prod.ext (by rw [e1, ← d1]; ring) (by rw [e2, ← d2]; ring)
  exact ⟨f1, f2⟩

lemma noncol {p q r : Plane} (hp : p ∈ V) (hq : q ∈ V) (hr : r ∈ V)
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) : ¬ Collinear ℝ ({p, q, r} : Set Plane) := by
  rw [collinear_iff_of_mem (p₀ := p) (by simp)]
  rintro ⟨v, hv⟩
  obtain ⟨a, ha⟩ := hv q (by simp)
  obtain ⟨b, hb⟩ := hv r (by simp)
  have cp := circ hp
  have cq := circ hq
  have cr := circ hr
  have q1 : q.1 = a * v.1 + p.1 := by rw [ha]; simp
  have q2 : q.2 = a * v.2 + p.2 := by rw [ha]; simp
  have r1 : r.1 = b * v.1 + p.1 := by rw [hb]; simp
  have r2 : r.2 = b * v.2 + p.2 := by rw [hb]; simp
  rw [q1, q2] at cq
  rw [r1, r2] at cr
  have ha0 : a ≠ 0 := by
    rintro rfl; apply hpq; exact Prod.ext (by rw [q1]; ring) (by rw [q2]; ring)
  have hb0 : b ≠ 0 := by
    rintro rfl; apply hpr; exact Prod.ext (by rw [r1]; ring) (by rw [r2]; ring)
  have hab : a ≠ b := by
    rintro rfl; apply hqr; exact Prod.ext (by rw [q1, r1]) (by rw [q2, r2])
  set N := v.1 ^ 2 + v.2 ^ 2
  have ea : a * (2 * (p.1 * v.1 + p.2 * v.2) + a * N) = 0 := by
    simp only [N]; linear_combination cq - cp
  have eb : b * (2 * (p.1 * v.1 + p.2 * v.2) + b * N) = 0 := by
    simp only [N]; linear_combination cr - cp
  have ea' := (mul_eq_zero.mp ea).resolve_left ha0
  have eb' := (mul_eq_zero.mp eb).resolve_left hb0
  have hN : (a - b) * N = 0 := by linear_combination ea' - eb'
  have hN0 : N = 0 := (mul_eq_zero.mp hN).resolve_left (sub_ne_zero.mpr hab)
  have v1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  have v2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  apply hpq
  exact Prod.ext (by rw [q1, v1]; ring) (by rw [q2, v2]; ring)

def Rot : Plane ≃ₗ[ℝ] Plane where
  toFun p := (-p.2, p.1)
  invFun p := (p.2, -p.1)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp
  left_inv p := by simp
  right_inv p := by simp

def Swp : Plane ≃ₗ[ℝ] Plane where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp
  left_inv p := by simp
  right_inv p := by simp

lemma image_eq (g : Plane ≃ₗ[ℝ] Plane) (h1 : ∀ p ∈ V, g p ∈ V) (h2 : ∀ p ∈ V, g.symm p ∈ V) :
    g '' V = V := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩; exact h1 p hp
  · intro p hp; exact ⟨g.symm p, h2 p hp, by simp⟩

lemma sym_trans {g h : Plane ≃ₗ[ℝ] Plane} (hg : Symmetry V g) (hh : Symmetry V h) :
    Symmetry V (g.trans h) := by
  refine ⟨fun p q => by simp only [LinearEquiv.trans_apply]; rw [hh.1, hg.1], ?_⟩
  show (⇑h ∘ ⇑g) '' V = V
  rw [Set.image_comp, hg.2, hh.2]

lemma sym_symm {g : Plane ≃ₗ[ℝ] Plane} (hg : Symmetry V g) : Symmetry V g.symm := by
  refine ⟨fun p q => by rw [← hg.1]; simp, ?_⟩
  conv_lhs => rw [← hg.2]
  rw [← Set.image_comp]
  simp

lemma symRot : Symmetry V Rot := by
  refine ⟨fun p q => by
    show sqDist (-p.2, p.1) (-q.2, q.1) = sqDist p q
    simp only [sqDist]; ring, image_eq _ ?_ ?_⟩
  · intro p hp
    rcases memV hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Rot, V]
  · intro p hp
    rcases memV hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Rot, V, LinearEquiv.symm_apply_eq]

lemma symSwp : Symmetry V Swp := by
  refine ⟨fun p q => by
    show sqDist (p.2, p.1) (q.2, q.1) = sqDist p q
    simp only [sqDist]; ring, image_eq _ ?_ ?_⟩
  · intro p hp
    rcases memV hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Swp, V]
  · intro p hp
    rcases memV hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Swp, V, LinearEquiv.symm_apply_eq]

lemma symRefl : Symmetry V (LinearEquiv.refl ℝ Plane) := ⟨fun _ _ => rfl, by show id '' V = V; exact Set.image_id V⟩

lemma from_base (p : Plane) (hp : p ∈ V) :
    ∃ g : Plane ≃ₗ[ℝ] Plane, Symmetry V g ∧ g (1, 2) = p := by
  have R2 := sym_trans symRot symRot
  have R3 := sym_trans R2 symRot
  rcases memV hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, symRefl, rfl⟩
  · exact ⟨_, symSwp, by simp [Swp]⟩
  · exact ⟨_, R3, by simp [Rot]⟩
  · exact ⟨_, sym_trans symRot symSwp, by simp [Rot, Swp]⟩
  · exact ⟨_, R2, by simp [Rot]⟩
  · exact ⟨_, sym_trans R2 symSwp, by simp [Rot, Swp]⟩
  · exact ⟨_, symRot, by simp [Rot]⟩
  · exact ⟨_, sym_trans R3 symSwp, by simp [Rot, Swp]⟩

end OMA.P_mo_386403

open OMA.S_mo_386403 OMA.P_mo_386403 in
/-- The octagon with vertices (±1,±2),(±2,±1): all on the circle of radius √5, so every vertex is
extreme and no three are collinear; D₄ (generated by the quarter turn and the swap) acts
transitively, the quarter turn has no invariant line, and edges have squared lengths 2 and 4. -/
theorem OMA.solution : type_of% @OMA.S_mo_386403.main := by
  refine ⟨V, ?_, extreme, ?_, fun p hp q hq r hr h1 h2 h3 => noncol hp hq hr h1 h2 h3, ?_, ?_, ?_⟩
  · simp [V]
  · have hne : V.Nonempty := ⟨(1, 2), by simp [V]⟩
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ Plane Plane hne, Submodule.eq_top_iff']
    intro z
    have m1 : ((2, 1) : Plane) -ᵥ (1, 2) ∈ vectorSpan ℝ V :=
      vsub_mem_vectorSpan ℝ (by simp [V]) (by simp [V])
    have m2 : ((-1, 2) : Plane) -ᵥ (1, 2) ∈ vectorSpan ℝ V :=
      vsub_mem_vectorSpan ℝ (by norm_num [V]) (by simp [V])
    have : z = (-z.2) • (((2, 1) : Plane) -ᵥ (1, 2)) +
        ((-z.2 - z.1) / 2) • (((-1, 2) : Plane) -ᵥ (1, 2)) := by
      ext <;> simp <;> ring
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ m1) (Submodule.smul_mem _ _ m2)
  · intro p hp q hq
    obtain ⟨g, hg, hgp⟩ := from_base p hp
    obtain ⟨h, hh, hhq⟩ := from_base q hq
    refine ⟨g.symm.trans h, sym_trans (sym_symm hg) hh, ?_⟩
    simp [← hgp, hhq]
  · intro W hW
    by_cases hb : W = ⊥
    · exact Or.inl hb
    right
    obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    have hRx := hW Rot symRot x hxW
    have hN : x.1 ^ 2 + x.2 ^ 2 ≠ 0 := by
      intro h
      apply hx0
      have a1 : x.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
      have a2 : x.2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
      exact Prod.ext a1 a2
    rw [Submodule.eq_top_iff']
    intro z
    have : z = ((z.1 * x.1 + z.2 * x.2) / (x.1 ^ 2 + x.2 ^ 2)) • x +
        ((z.2 * x.1 - z.1 * x.2) / (x.1 ^ 2 + x.2 ^ 2)) • Rot x := by
      ext <;> simp [Rot] <;> field_simp <;> ring
    rw [this]
    exact W.add_mem (W.smul_mem _ hxW) (W.smul_mem _ hRx)
  · refine ⟨(1, 2), (2, 1), (2, 1), (2, -1), ?_, ?_, by norm_num [sqDist]⟩
    · refine ⟨by simp [V], by simp [V], by norm_num, LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ, 3,
        ?_, ?_, ?_⟩
      · intro h; have := LinearMap.congr_fun h (1, 0); norm_num at this
      · intro z hz
        rcases memV hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · ext z
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hz, hf⟩
          rcases memV hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try norm_num at hf) <;> (try simp)
        · rintro (rfl | rfl) <;> norm_num [V]
    · refine ⟨by simp [V], by norm_num [V], by norm_num, LinearMap.fst ℝ ℝ ℝ, 2, ?_, ?_, ?_⟩
      · intro h; have := LinearMap.congr_fun h (1, 0); norm_num at this
      · intro z hz
        rcases memV hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      · ext z
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hz, hf⟩
          rcases memV hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try norm_num at hf) <;> (try simp)
        · rintro (rfl | rfl) <;> norm_num [V]
