import OMAStatements.S_mo_303026
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.S_mo_303026

private def mix (p q : Point) (t : ℝ) : Point :=
  ((1-t)*p.1 + t*q.1, (1-t)*p.2 + t*q.2)

private theorem mix_pos (x y t : ℝ) (hx : 0 < x) (hy : 0 < y)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < (1-t)*x + t*y := by
  rcases ht with ⟨h0, h1⟩
  rcases eq_or_lt_of_le h0 with rfl | h
  · simpa using hx
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr h1) hx.le) (mul_pos h hy)

private theorem mix_inside (p q : Point) (hp : Interior p) (hq : Interior q)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Interior (mix p q t) := by
  rcases hp with ⟨hp₁, hp₂, hp₃, hp₄, hp₅⟩
  rcases hq with ⟨hq₁, hq₂, hq₃, hq₄, hq₅⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [mix]
    linarith only [mix_pos _ _ t hp₁ hq₁ ht]
  · dsimp [mix]
    linarith only [mix_pos _ _ t hp₂ hq₂ ht]
  · dsimp [mix]
    linarith only [mix_pos _ _ t hp₃ hq₃ ht]
  · dsimp [mix]
    linarith only [mix_pos _ _ t hp₄ hq₄ ht]
  · dsimp [mix]
    linarith only [mix_pos _ _ t hp₅ hq₅ ht]

private theorem a_bounds : (28 : ℝ)/100 < a ∧ a < 30/100 := by
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hlo : (5 : ℝ)/3 < Real.sqrt 3 := by
    by_contra! h
    have hs' := mul_le_mul h h hpos.le (by norm_num : 0 ≤ (5 : ℝ)/3)
    nlinarith
  have hhi : Real.sqrt 3 < (25 : ℝ)/14 := by
    by_contra! h
    have hs' := mul_le_mul h h (by norm_num : 0 ≤ (25 : ℝ)/14) hpos.le
    nlinarith
  rw [a]
  constructor
  · apply (lt_div_iff₀ (by positivity)).2
    linarith
  · apply (div_lt_iff₀ (by positivity)).2
    linarith

/-- Five rational points just inside the vertices, in hundredths. -/
private def witness : Fin 5 → ℤ × ℤ :=
  ![(2, -1), (29, -48), (71, -48), (98, -1), (50, 27)]

private noncomputable def embed (p : ℤ × ℤ) : Point :=
  ((p.1 : ℝ)/100, (p.2 : ℝ)/100)

private theorem witness_inside (n : Fin 5) : Interior (embed (witness n)) := by
  obtain ⟨ha, ha'⟩ := a_bounds
  fin_cases n <;> norm_num [Interior, embed, witness]
  all_goals (repeat' apply And.intro) <;> linarith

private theorem place_embed (v : Tile) (p : ℤ × ℤ) :
    place v (1 : ℝ) (embed p) = embed (place v (100 : ℤ) p) := by
  cases hv : v.2.2 <;> simp [place, embed, hv] <;> constructor <;> ring

private theorem distance_embed (p q : ℤ × ℤ) :
    distanceSq (embed p) (embed q) = ((distanceSq p q : ℤ) : ℝ) / 10000 := by
  simp only [distanceSq, embed, Int.cast_add, Int.cast_sub, Int.cast_pow]
  ring

private noncomputable def anchor (v : Tile) : Point := place v 1 (embed (witness 0))

/-- Integer tests for distances strictly below one and strictly above three halves. -/
private def Edge (v w : Tile) : Prop :=
  (∃ i j : Fin 5,
    distanceSq (place v 100 (witness i)) (place w 100 (witness j)) < 10000) ∧
  (∃ i j : Fin 5,
    22500 < distanceSq (place v 100 (witness i)) (place w 100 (witness j)))

private instance (v w : Tile) : Decidable (Edge v w) := by
  unfold Edge
  infer_instance

private theorem edge_ne (f : Point → Fin 7) (hm : Monochromatic f)
    {r : ℝ} (hr₁ : 1 ≤ r) (hr₂ : r ≤ 3/2)
    (hd : ∀ p q, distanceSq p q = r^2 → f p ≠ f q)
    {v w : Tile} (he : Edge v w) : f (anchor v) ≠ f (anchor w) := by
  rcases he with ⟨⟨i, j, hij⟩, ⟨k, l, hkl⟩⟩
  let p := embed (witness i)
  let q := embed (witness j)
  let p' := embed (witness k)
  let q' := embed (witness l)
  let d : ℝ → ℝ := fun t => distanceSq (place v 1 (mix p p' t)) (place w 1 (mix q q' t))
  have hc : Continuous d := by
    unfold d
    cases hv : v.2.2 <;> cases hw : w.2.2 <;>
      simp [distanceSq, place, mix, hv, hw] <;> fun_prop
  have d₀ : d 0 < 1 := by
    have h : ((distanceSq (place v 100 (witness i)) (place w 100 (witness j)) : ℤ) : ℝ)
        < 10000 := by exact_mod_cast hij
    simp [d, mix, p, q, place_embed, distance_embed]
    linarith
  have d₁ : (9 : ℝ)/4 < d 1 := by
    have h : (22500 : ℝ) <
        (distanceSq (place v 100 (witness k)) (place w 100 (witness l)) : ℤ) := by
      exact_mod_cast hkl
    simp [d, mix, p', q', place_embed, distance_embed]
    linarith
  have hr : r^2 ∈ Set.Icc (d 0) (d 1) := by
    constructor
    · have hs := mul_nonneg (sub_nonneg.mpr hr₁) (show 0 ≤ r+1 by linarith)
      nlinarith
    · have hs := mul_nonneg (sub_nonneg.mpr hr₂) (show 0 ≤ 3/2+r by linarith)
      nlinarith
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc (by norm_num) hc.continuousOn hr
  have hp : Interior (mix p p' t) :=
    mix_inside _ _ (witness_inside _) (witness_inside _) t ht
  have hq : Interior (mix q q' t) :=
    mix_inside _ _ (witness_inside _) (witness_inside _) t ht
  have huv := hd _ _ heq
  rwa [hm v _ _ hp (witness_inside 0), hm w _ _ hq (witness_inside 0)] at huv

private def vA : Tile := (0, 0, false)
private def vB : Tile := (0, 2, false)
private def vC : Tile := (2, 0, true)

private def leftClique : Fin 6 → Tile :=
  ![(0, 0, true), (0, 1, false), (0, 1, true),
    (1, 0, true), (1, 1, false), (1, 1, true)]

private def rightClique : Fin 6 → Tile :=
  ![(0, 1, false), (1, 0, true), (1, 1, false),
    (1, 1, true), (1, 2, false), (2, 1, true)]

/-- Six distinct colors leave at most one choice for common neighbors. -/
private theorem forced_eq (c : Fin 6 → Fin 7) (u v : Fin 7)
    (hc : Function.Injective c) (hu : ∀ i, u ≠ c i) (hv : ∀ i, v ≠ c i) : u = v := by
  by_contra huv
  let g : Fin 6 ⊕ Bool → Fin 7 := Sum.elim c (fun z => if z then u else v)
  have hg : Function.Injective g := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (hc h)
      | inr y =>
        cases y
        · exact (hv x h.symm).elim
        · exact (hu x h.symm).elim
    | inr x =>
      cases y with
      | inl y =>
        cases x
        · exact (hv y h).elim
        · exact (hu y h).elim
      | inr y =>
        cases x <;> cases y
        · rfl
        · exact (huv h.symm).elim
        · exact (huv h).elim
        · rfl
  have h := Fintype.card_le_of_injective g hg
  norm_num [Fintype.card_sum] at h

private theorem clique_eq (color : Tile → Fin 7)
    (proper : ∀ v w, Edge v w → color v ≠ color w)
    (c : Fin 6 → Tile) (v w : Tile)
    (hc : ∀ i j, i ≠ j → Edge (c i) (c j))
    (hv : ∀ i, Edge v (c i)) (hw : ∀ i, Edge w (c i)) : color v = color w := by
  apply forced_eq (color ∘ c)
  · intro i j h
    by_contra hij
    exact proper _ _ (hc i j hij) h
  · exact fun i => proper _ _ (hv i)
  · exact fun i => proper _ _ (hw i)

set_option maxHeartbeats 2000000 in
private theorem tile_obstruction (color : Tile → Fin 7)
    (proper : ∀ v w, Edge v w → color v ≠ color w) : False := by
  have hab : color vA = color vB :=
    clique_eq color proper leftClique vA vB (by decide) (by decide) (by decide)
  have hbc : color vB = color vC :=
    clique_eq color proper rightClique vB vC (by decide) (by decide) (by decide)
  exact proper vA vC (by decide) (hab.trans hbc)

/-- The obstruction on the full range of forbidden distances. -/
theorem unitDistanceObstruction (r : ℝ) (hpos : 0 < r) (hle : r ≤ 3/2) :
    ¬ ∃ f : Point → Fin 7, Monochromatic f ∧
      ∀ p q, distanceSq p q = r^2 → f p ≠ f q := by
  rintro ⟨f, hm, hd⟩
  by_cases hr : r < 1
  · let p : Point := ((1-r)/2, 0)
    let q : Point := ((1+r)/2, 0)
    have ha : 0 < a := lt_trans (by norm_num) a_bounds.1
    have zero_line (x : ℝ) (hx : 0 < x) (hy : x < 1) : Interior (x, 0) := by
      simpa [Interior] using
        (show (0 : ℝ) < 1/2 ∧ 0 < x ∧ 0 < 1-x ∧ 0 < 2*a*x ∧
          0 < 2*a*(1-x) from
          ⟨by norm_num, hx, by linarith, by positivity, mul_pos (by positivity) (by linarith)⟩)
    have hp : Interior p := zero_line ((1-r)/2) (by linarith) (by linarith)
    have hq : Interior q := zero_line ((1+r)/2) (by linarith) (by linarith)
    have heq := hm vA p q hp hq
    have hv (x : Point) : place vA 1 x = x := by simp [place, vA, tileSign]
    rw [hv, hv] at heq
    exact hd p q (by dsimp [distanceSq, p, q]; ring) heq
  · exact tile_obstruction (f ∘ anchor) (fun _ _ => edge_ne f hm (le_of_not_gt hr) hle hd)

end OMA.S_mo_303026

theorem OMA.solution : type_of% @OMA.S_mo_303026.main :=
  OMA.S_mo_303026.unitDistanceObstruction
