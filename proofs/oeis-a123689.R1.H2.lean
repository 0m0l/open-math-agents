import OMAReductions.R_oeis_a123689_R1

namespace A123689
open Set

def centers (p : ℤ × ℤ) (r : ℝ) : Set (ℝ × ℝ) :=
  {c | ((p.1 : ℝ) - c.1)^2 + ((p.2 : ℝ) - c.2)^2 ≤ r^2}

/-- A lattice point covered at every vertex is covered throughout the cell. -/
theorem centers_convex (p : ℤ × ℤ) (r : ℝ) : Convex ℝ (centers p r) := by
  intro x hx y hy a b ha hb hab
  simp only [centers, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at hx hy ⊢
  have h := mul_nonneg (mul_nonneg ha hb)
    (add_nonneg (sq_nonneg (x.1 - y.1)) (sq_nonneg (x.2 - y.2)))
  have he (z u v : ℝ) :
      (z - (a*u + b*v))^2 =
        a*(z-u)^2 + b*(z-v)^2 - a*b*(u-v)^2 := by
    linear_combination
      (a*u^2 + b*v^2 - z^2) * hab
  rw [he, he]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
    congrArg (fun t : ℝ => t * r^2) hab]

theorem covers_cell {p : ℤ × ℤ} {r : ℝ} {verts : Set (ℝ × ℝ)} {c : ℝ × ℝ}
    (hv : verts ⊆ centers p r) (hc : c ∈ convexHull ℝ verts) : c ∈ centers p r :=
  convexHull_min hv (centers_convex p r) hc

def covered (r : ℝ) (c : ℝ × ℝ) : Set (ℤ × ℤ) := {p | c ∈ centers p r}

noncomputable def count (r : ℝ) (c : ℝ × ℝ) : ℕ := (covered r c).ncard

private theorem count_equiv (r : ℝ) (c d : ℝ × ℝ) (e : (ℤ × ℤ) ≃ (ℤ × ℤ))
    (h : ∀ p, c ∈ centers p r ↔ d ∈ centers (e p) r) : count r c = count r d := by
  have he : covered r c = e ⁻¹' covered r d := Set.ext h
  change (covered r c).ncard = (covered r d).ncard
  rw [he]
  exact Set.ncard_preimage_of_injective_subset_range e.injective (fun p _ => e.surjective p)

theorem count_translate (r : ℝ) (c : ℝ × ℝ) (k : ℤ) :
    count r c = count r (c.1 - k, c.2) := by
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := {
    toFun := fun p => (p.1 - k, p.2)
    invFun := fun p => (p.1 + k, p.2)
    left_inv := fun p => by simp
    right_inv := fun p => by simp }
  apply count_equiv r c _ e
  intro p
  simp only [centers, mem_ofPred_eq, e, Equiv.coe_fn_mk, Int.cast_sub]
  rw [show (p.1 : ℝ) - k - (c.1 - k) = p.1 - c.1 by ring]

theorem count_reflect (r : ℝ) (c : ℝ × ℝ) :
    count r c = count r (-c.1, c.2) := by
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := {
    toFun := fun p => (-p.1, p.2)
    invFun := fun p => (-p.1, p.2)
    left_inv := fun p => by simp
    right_inv := fun p => by simp }
  apply count_equiv r c _ e
  intro p
  simp only [centers, mem_ofPred_eq, e, Equiv.coe_fn_mk, Int.cast_neg]
  rw [show -(p.1 : ℝ) - -c.1 = -((p.1 : ℝ) - c.1) by ring, neg_sq]

theorem count_swap (r : ℝ) (c : ℝ × ℝ) : count r c = count r c.swap := by
  apply count_equiv r c _ (Equiv.prodComm _ _)
  intro p
  simp [centers, add_comm]

private theorem normalizeFirst (r : ℝ) (c : ℝ × ℝ) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1/2 ∧ count r c = count r (x, c.2) := by
  let k := ⌊c.1 + 1/2⌋
  let x := c.1 - k
  have hlo : -(1/2) ≤ x := by
    have h := Int.floor_le (c.1 + 1/2)
    change (k : ℝ) ≤ c.1 + (1 : ℝ)/2 at h
    change -((1 : ℝ)/2) ≤ c.1 - (k : ℝ)
    linarith only [h]
  have hhi : x ≤ 1/2 := by
    have h := Int.lt_floor_add_one (c.1 + 1/2)
    change c.1 + (1 : ℝ)/2 < (k : ℝ) + 1 at h
    change c.1 - (k : ℝ) ≤ (1 : ℝ)/2
    linarith only [h]
  have h := count_translate r c k
  by_cases hx : 0 ≤ x
  · exact ⟨x, hx, hhi, h⟩
  · exact ⟨-x, by linarith, by linarith, h.trans (count_reflect r _)⟩

/-- Each real center has the same count as a center in the fundamental triangle. -/
theorem normalize_center (r : ℝ) (c : ℝ × ℝ) :
    ∃ x y : ℝ, 0 ≤ x ∧ x ≤ y ∧ y ≤ 1/2 ∧ count r c = count r (x, y) := by
  obtain ⟨x,hx,hX,he⟩ := normalizeFirst r c
  obtain ⟨y,hy,hY,hf⟩ := normalizeFirst r (c.2, x)
  have hg := he.trans ((count_swap r (x,c.2)).trans hf)
  by_cases h : x ≤ y
  · exact ⟨x,y,hx,h,hY,hg.trans (count_swap r _)⟩
  · exact ⟨y,x,hy,le_of_not_ge h,hX,hg⟩

def axisWindow (n : ℕ) : Finset ℤ :=
  (Finset.range (2*(n/2)+2)).map ⟨fun i : ℕ => (i : ℤ) - ((n/2 : ℕ) : ℤ),
    fun i j h => by
      change (i : ℤ) - ((n/2 : ℕ) : ℤ) = (j : ℤ) - ((n/2 : ℕ) : ℤ) at h
      omega⟩

theorem mem_axisWindow (n : ℕ) (p : ℤ) :
    p ∈ axisWindow n ↔ -((n/2 : ℕ) : ℤ) ≤ p ∧ p ≤ ((n/2 : ℕ) : ℤ) + 1 := by
  simp only [axisWindow, Finset.mem_map, Finset.mem_range]
  let m : ℤ := ((n/2 : ℕ) : ℤ)
  constructor
  · rintro ⟨i,hi,rfl⟩
    change -m ≤ (i : ℤ) - m ∧ (i : ℤ) - m ≤ m + 1
    dsimp [m]
    omega
  · intro h
    refine ⟨(p + m).toNat, ?_, ?_⟩
    · dsimp [m]
      omega
    · change ((p + m).toNat : ℤ) - m = p
      dsimp [m]
      omega

def window (n : ℕ) : Finset (ℤ × ℤ) :=
  (axisWindow n).product (axisWindow n)

theorem covered_in_window (n : ℕ) (c : ℝ × ℝ)
    (hx : 0 ≤ c.1) (hxy : c.1 ≤ c.2) (hy : c.2 ≤ 1/2) :
    covered ((n : ℝ) / 2) c ⊆ (window n : Set (ℤ × ℤ)) := by
  let m : ℕ := n / 2
  have hnm : n ≤ 2*m+1 := by dsimp [m]; omega
  have hr : (n : ℝ)/2 ≤ (m : ℝ) + 1/2 := by
    have h : (n : ℝ) ≤ 2*(m : ℝ)+1 := by exact_mod_cast hnm
    linarith
  have coord (a : ℤ) (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ 1/2)
      (hd : ((a : ℝ) - x)^2 ≤ ((n : ℝ)/2)^2) :
      a ∈ axisWindow n := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h : |(a : ℝ) - x| ≤ (n : ℝ)/2 := by
      simpa only [abs_of_nonneg (div_nonneg hn (by norm_num : (0 : ℝ) ≤ 2))] using sq_le_sq.mp hd
    rw [abs_le] at h
    have hlo : (-(m : ℝ) - 1) < a := by linarith [h.1]
    have hhi : (a : ℝ) ≤ m + 1 := by linarith [h.2]
    have hlo' : -(m : ℤ) - 1 < a := by exact_mod_cast hlo
    have hhi' : a ≤ (m : ℤ) + 1 := by exact_mod_cast hhi
    apply (mem_axisWindow n a).mpr
    exact ⟨by omega, hhi'⟩
  intro p hp
  change ((p.1 : ℝ)-c.1)^2 + ((p.2 : ℝ)-c.2)^2 ≤ ((n : ℝ)/2)^2 at hp
  exact Finset.mem_product.mpr
    ⟨coord p.1 c.1 hx (hxy.trans hy) (by linarith [sq_nonneg ((p.2 : ℝ)-c.2)]),
      coord p.2 c.2 (hx.trans hxy) hy (by linarith [sq_nonneg ((p.1 : ℝ)-c.1)])⟩

open scoped Classical in
theorem count_eq_window_filter (n : ℕ) (c : ℝ × ℝ)
    (hx : 0 ≤ c.1) (hxy : c.1 ≤ c.2) (hy : c.2 ≤ 1/2) :
    count ((n : ℝ) / 2) c =
      ((window n).filter (fun p => c ∈ centers p ((n : ℝ) / 2))).card := by
  rw [← Set.ncard_coe_finset]
  unfold count
  congr 1
  ext p
  simp only [Finset.mem_coe, Finset.mem_filter]
  exact ⟨fun hp => ⟨covered_in_window n c hx hxy hy hp, hp⟩, And.right⟩

noncomputable def rationalCenter (q : ℕ) (u : ℤ × ℤ) : ℝ × ℝ :=
  (u.1 / (q : ℝ), u.2 / (q : ℝ))

def scaledCovered (n q : ℕ) (u p : ℤ × ℤ) : Prop :=
  (2*((q : ℤ)*p.1 - u.1))^2 + (2*((q : ℤ)*p.2 - u.2))^2 ≤
    ((n : ℤ)*q)^2

instance (n q : ℕ) (u p : ℤ × ℤ) : Decidable (scaledCovered n q u p) :=
  by unfold scaledCovered; infer_instance

/-- The arithmetic test for a rational center uses only integer comparisons. -/
theorem scaledCovered_iff (n q : ℕ) (hq : 0 < q) (u p : ℤ × ℤ) :
    scaledCovered n q u p ↔ rationalCenter q u ∈ centers p ((n : ℝ)/2) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have he :
      ((p.1 : ℝ) - u.1 / (q : ℝ))^2 + ((p.2 : ℝ) - u.2 / (q : ℝ))^2 =
        (((q : ℝ)*p.1 - u.1)^2 + ((q : ℝ)*p.2 - u.2)^2) / (q : ℝ)^2 := by
    field_simp
  unfold scaledCovered
  rw [← Int.cast_le (R := ℝ)]
  push_cast
  change _ ≤ _ ↔ ((p.1 : ℝ) - u.1 / (q : ℝ))^2 +
    ((p.2 : ℝ) - u.2 / (q : ℝ))^2 ≤ ((n : ℝ)/2)^2
  rw [he, div_le_iff₀ (sq_pos_of_pos hqr)]
  constructor <;> intro h <;> nlinarith only [h]

/-- Covered endpoints of a lattice row certify every intermediate lattice point. -/
theorem row_between (n q : ℕ) (u : ℤ × ℤ) (x lo y hi : ℤ)
    (hl : lo ≤ y) (hh : y ≤ hi)
    (hlo : scaledCovered n q u (x,lo)) (hhi : scaledCovered n q u (x,hi)) :
    scaledCovered n q u (x,y) := by
  let z (t : ℤ) := 2*((q : ℤ)*t-u.2)
  have hlo' : z lo ≤ z y := by
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg q)) _) (by decide)
  have hhi' : z y ≤ z hi := by
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg q)) _) (by decide)
  change (2*((q : ℤ)*x-u.1))^2 + (z y)^2 ≤ ((n : ℤ)*q)^2
  change (2*((q : ℤ)*x-u.1))^2 + (z lo)^2 ≤ ((n : ℤ)*q)^2 at hlo
  change (2*((q : ℤ)*x-u.1))^2 + (z hi)^2 ≤ ((n : ℤ)*q)^2 at hhi
  by_cases h : 0 ≤ z y
  · have hs : (z y)^2 ≤ (z hi)^2 := (sq_le_sq₀ h (h.trans hhi')).mpr hhi'
    exact (add_le_add le_rfl hs).trans hhi
  · have h' : z y ≤ 0 := (lt_of_not_ge h).le
    have hs : (z y)^2 ≤ (z lo)^2 := by
      rw [← neg_sq (z y), ← neg_sq (z lo)]
      exact (sq_le_sq₀ (neg_nonneg.mpr h') (neg_nonneg.mpr (hlo'.trans h'))).mpr
        (neg_le_neg hlo')
    exact (add_le_add le_rfl hs).trans hlo

theorem count_rational (n q : ℕ) (hq : 0 < q) (u : ℤ × ℤ)
    (hx : 0 ≤ (rationalCenter q u).1)
    (hxy : (rationalCenter q u).1 ≤ (rationalCenter q u).2)
    (hy : (rationalCenter q u).2 ≤ 1/2) :
    count ((n : ℝ)/2) (rationalCenter q u) =
      ((window n).filter (scaledCovered n q u)).card := by
  classical
  rw [count_eq_window_filter n _ hx hxy hy]
  congr 1
  apply Finset.filter_congr
  intro p _
  exact (scaledCovered_iff n q hq u p).symm

def vertexPoints (n q : ℕ) (vertices : List (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (window n).filter (fun p => vertices.all (fun u => decide (scaledCovered n q u p)))

theorem vertexPoints_le_count (n q : ℕ) (hq : 0 < q) (vertices : List (ℤ × ℤ)) (c : ℝ × ℝ)
    (hx : 0 ≤ c.1) (hxy : c.1 ≤ c.2) (hy : c.2 ≤ 1/2)
    (hc : c ∈ convexHull ℝ (rationalCenter q '' {u | u ∈ vertices})) :
    (vertexPoints n q vertices).card ≤ count ((n : ℝ)/2) c := by
  classical
  rw [count_eq_window_filter n c hx hxy hy]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hpw, hpc⟩ := Finset.mem_filter.mp hp
  apply Finset.mem_filter.mpr
  refine ⟨hpw, covers_cell ?_ hc⟩
  rintro _ ⟨u,hu,rfl⟩
  have he : decide (scaledCovered n q u p) = true := List.all_eq_true.mp hpc u hu
  exact (scaledCovered_iff n q hq u p).mp (of_decide_eq_true he)

def upperCases : List (ℕ × (ℤ × ℤ) × ℕ) :=
  [(21, (489, 496), 332), (22, (0, 1), 374), (23, (225, 500), 408), (24, (0, 1), 438),
   (25, (248, 498), 484), (26, (0, 1), 522), (27, (491, 497), 560), (28, (0, 125), 608),
   (29, (492, 492), 648), (30, (0, 484), 698), (31, (492, 499), 740), (32, (0, 1), 794),
   (33, (125, 500), 846), (34, (0, 1), 894), (35, (493, 495), 952), (36, (0, 1), 1006),
   (37, (494, 497), 1060), (38, (0, 83), 1124), (39, (443, 495), 1184), (40, (0, 365), 1248)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem upperCases_checked :
    upperCases.all (fun (n, u, target) =>
      decide (((window n).filter (scaledCovered n 1000 u)).card = target)) = true := by
  decide +kernel

private theorem upperCoords_checked :
    upperCases.all (fun (_, u, _) => decide (0 ≤ u.1 ∧ u.1 ≤ u.2 ∧ u.2 ≤ 500)) = true := by
  decide +kernel

theorem upper_witness (n : ℕ) (u : ℤ × ℤ) (target : ℕ)
    (h : (n,u,target) ∈ upperCases) :
    count ((n : ℝ)/2) (rationalCenter 1000 u) = target := by
  have hb : 0 ≤ u.1 ∧ u.1 ≤ u.2 ∧ u.2 ≤ 500 :=
    of_decide_eq_true (List.all_eq_true.mp upperCoords_checked (n,u,target) h)
  have he : ((window n).filter (scaledCovered n 1000 u)).card = target :=
    of_decide_eq_true (List.all_eq_true.mp upperCases_checked (n,u,target) h)
  rw [count_rational n 1000 (by decide) u, he]
  · have hh : (0 : ℝ) ≤ u.1 := by exact_mod_cast hb.1
    exact div_nonneg hh (by norm_num)
  · have hh : (u.1 : ℝ) ≤ u.2 := by exact_mod_cast hb.2.1
    exact div_le_div_of_nonneg_right hh (by norm_num)
  · have hh : (u.2 : ℝ) ≤ 500 := by exact_mod_cast hb.2.2
    change (u.2 : ℝ)/1000 ≤ 1/2
    linarith

open scoped BigOperators in
private theorem triangleCombination (p q r : ℝ × ℝ) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c = 1) :
    a • p + b • q + c • r ∈ convexHull ℝ ({p,q,r} : Set (ℝ × ℝ)) := by
  let w : Fin 3 → ℝ := ![a,b,c]
  let z : Fin 3 → ℝ × ℝ := ![p,q,r]
  have h := (convex_convexHull ℝ ({p,q,r} : Set (ℝ × ℝ))).sum_mem
    (t := Finset.univ) (w := w) (z := z)
    (fun i _ => by fin_cases i <;> assumption)
    (by simpa [w,Fin.sum_univ_succ,add_assoc] using hs)
    (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp [z]))
  simpa [w,z,Fin.sum_univ_succ,add_assoc] using h

/-- A triangle with one base point and two endpoints at the same height. -/
theorem mem_triangle (x y a b h : ℝ) (c : ℝ × ℝ)
    (hh : 0 < h) (hab : a < b) (hy1 : c.2 ≤ y+h)
    (ha : a*((c.2-y)/h) ≤ c.1-x) (hb : c.1-x ≤ b*((c.2-y)/h)) :
    c ∈ convexHull ℝ ({(x,y),(x+a,y+h),(x+b,y+h)} : Set (ℝ × ℝ)) := by
  let u := (c.2-y)/h
  let v := (c.1-x-a*u)/(b-a)
  have hu : u ≤ 1 := (div_le_iff₀ hh).mpr (by linarith)
  have hv : 0 ≤ v := div_nonneg (by linarith only [ha]) (sub_nonneg.mpr hab.le)
  have hvu : v ≤ u := (div_le_iff₀ (sub_pos.mpr hab)).mpr (by
    change c.1-x-a*u ≤ u*(b-a)
    nlinarith only [hb])
  have hm := triangleCombination (x,y) (x+a,y+h) (x+b,y+h)
    (1-u) (u-v) v (by linarith) (by linarith) hv (by ring)
  have he : (1-u) • (x,y) + (u-v) • (x+a,y+h) + v • (x+b,y+h) = c := by
    have hu' : u*h = c.2-y := div_mul_cancel₀ _ hh.ne'
    have hv' : v*(b-a) = c.1-x-a*u := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
    apply Prod.ext
    · change (1-u)*x+(u-v)*(x+a)+v*(x+b) = c.1
      linear_combination hv'
    · change (1-u)*y+(u-v)*(y+h)+v*(y+h) = c.2
      linear_combination hu'
  rwa [he] at hm

theorem mem_rectangle (x y X Y : ℝ) (c : ℝ × ℝ)
    (hx : x ≤ c.1) (hX : c.1 ≤ X) (hy : y ≤ c.2) (hY : c.2 ≤ Y) :
    c ∈ convexHull ℝ ({(x,y),(x,Y),(X,y),(X,Y)} : Set (ℝ × ℝ)) := by
  have he : ({x,X} : Set ℝ) ×ˢ ({y,Y} : Set ℝ) = {(x,y),(x,Y),(X,y),(X,Y)} := by
    ext ⟨a,b⟩
    simp only [mem_prod,mem_insert_iff,mem_singleton_iff,Prod.mk.injEq]
    tauto
  rw [← he,convexHull_prod,convexHull_pair,convexHull_pair,
    segment_eq_Icc (hx.trans hX),segment_eq_Icc (hy.trans hY)]
  exact ⟨⟨hx,hX⟩,⟨hy,hY⟩⟩

def scale : ℕ := 65536

noncomputable def axis (x : ℕ) : ℝ := x / (scale : ℝ)

theorem axis_add (x y : ℕ) : axis (x+y) = axis x + axis y := by
  simp [axis,add_div]

theorem axis_mono : Monotone axis := by
  intro x y h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

def cellVertices (x y w : ℕ) : List (ℤ × ℤ) :=
  if x = y then [(x,y),(x,y+w),(x+w,y+w)]
  else [(x,y),(x,y+w),(x+w,y),(x+w,y+w)]

def nearLeft : List (ℤ × ℤ) := [(0,0),(0,512),(128,512)]
def nearRight : List (ℤ × ℤ) := [(0,0),(128,512),(512,512)]

private theorem image_list {α β : Type*} (f : α → β) (l : List α) :
    f '' {u | u ∈ l} = {v | v ∈ l.map f} := by
  ext v
  simp [List.mem_map]

private theorem listSet_cons {α : Type*} (a : α) (l : List α) :
    {v | v ∈ a :: l} = insert a {v | v ∈ l} := by
  ext v
  simp

private theorem listSet_nil {α : Type*} : {v : α | v ∈ ([] : List α)} = ∅ := by
  simp

theorem in_cell_hull (x y w : ℕ) (hw : 0 < w) (c : ℝ × ℝ)
    (hx : axis x ≤ c.1) (hX : c.1 ≤ axis (x+w))
    (hy : axis y ≤ c.2) (hY : c.2 ≤ axis (y+w)) (hxy : c.1 ≤ c.2) :
    c ∈ convexHull ℝ (rationalCenter scale '' {u | u ∈ cellVertices x y w}) := by
  by_cases he : x = y
  · subst y
    have hh : 0 < axis w := by unfold axis scale; positivity
    have hm := mem_triangle (axis x) (axis x) 0 (axis w) (axis w) c hh hh
      (by simpa only [axis_add] using hY)
      (by simpa using sub_nonneg.mpr hx)
      (by rw [mul_div_cancel₀ _ hh.ne']; linarith)
    rw [cellVertices, if_pos rfl, image_list]
    simp only [List.map_cons,List.map_nil,listSet_cons,listSet_nil]
    simpa [rationalCenter,axis,add_div] using hm
  · have hm := mem_rectangle (axis x) (axis y) (axis (x+w)) (axis (y+w)) c hx hX hy hY
    rw [cellVertices, if_neg he, image_list]
    simp only [List.map_cons,List.map_nil,listSet_cons,listSet_nil]
    simpa [rationalCenter,axis] using hm

theorem in_near_hull (c : ℝ × ℝ) (hx : 0 ≤ c.1) (hxy : c.1 ≤ c.2)
    (hy : c.2 ≤ axis 512) :
    c ∈ convexHull ℝ (rationalCenter scale '' {u | u ∈ nearLeft}) ∨
    c ∈ convexHull ℝ (rationalCenter scale '' {u | u ∈ nearRight}) := by
  have ht : c.2 ≤ (1 : ℝ)/128 := by norm_num [axis,scale] at hy ⊢; exact hy
  by_cases h : c.1 ≤ c.2/4
  · left
    have hm := mem_triangle 0 0 0 (1/512) (1/128) c (by norm_num) (by norm_num)
      (by simpa using ht) (by simpa using hx) (by norm_num; linarith)
    rw [nearLeft, image_list]
    simp only [List.map_cons,List.map_nil,listSet_cons,listSet_nil]
    norm_num [rationalCenter,scale] at hm ⊢
    exact hm
  · right
    have hm := mem_triangle 0 0 (1/512) (1/128) (1/128) c (by norm_num) (by norm_num)
      (by simpa using ht) (by norm_num; linarith) (by norm_num; linarith)
    rw [nearRight, image_list]
    simp only [List.map_cons,List.map_nil,listSet_cons,listSet_nil]
    norm_num [rationalCenter,scale] at hm ⊢
    exact hm

private def proposedRow (n : ℕ) (rows : Array (ℤ × ℤ)) (x : ℤ) : ℤ × ℤ :=
  rows[(x+(n/2 : ℕ)).toNat]?.getD (1,0)

private def rowEndpointsOK (n q : ℕ) (vertices : List (ℤ × ℤ))
    (rows : Array (ℤ × ℤ)) (x : ℤ) : Bool :=
  let m : ℤ := (n/2 : ℕ)
  let bounds := proposedRow n rows x
  decide (-m ≤ bounds.1 ∧ bounds.2 ≤ m+1) &&
    vertices.all (fun u =>
      decide (scaledCovered n q u (x,bounds.1)) && decide (scaledCovered n q u (x,bounds.2)))

/-- Only intervals with verified endpoints in the counting window contribute. -/
def checkedRow (n q : ℕ) (vertices : List (ℤ × ℤ)) (rows : Array (ℤ × ℤ)) (x : ℤ) : ℤ × ℤ :=
  if rowEndpointsOK n q vertices rows x = true then proposedRow n rows x else (1,0)

private noncomputable def pointsInRow (n q : ℕ) (vertices : List (ℤ × ℤ)) (rows : Array (ℤ × ℤ)) (x : ℤ) :
    Finset (ℤ × ℤ) :=
  let (lo,hi) := checkedRow n q vertices rows x
  ({x} : Finset ℤ).product (Finset.Icc lo hi)

open scoped BigOperators in
def rowTotal (n q : ℕ) (vertices : List (ℤ × ℤ)) (rows : Array (ℤ × ℤ)) : ℕ :=
  ∑ x ∈ axisWindow n,
    let (lo,hi) := checkedRow n q vertices rows x
    (hi+1-lo).toNat

private theorem row_subset (n q : ℕ) (vertices : List (ℤ × ℤ)) (rows : Array (ℤ × ℤ)) (x : ℤ)
    (hx : x ∈ axisWindow n) :
    pointsInRow n q vertices rows x ⊆ vertexPoints n q vertices := by
  intro p hp
  rcases p with ⟨a,y⟩
  rw [pointsInRow] at hp
  have ha := Finset.mem_product.mp hp
  have he : a = x := Finset.mem_singleton.mp ha.1
  subst a
  have hb : (checkedRow n q vertices rows x).1 ≤ y ∧
      y ≤ (checkedRow n q vertices rows x).2 := Finset.mem_Icc.mp ha.2
  by_cases h : rowEndpointsOK n q vertices rows x = true
  · have hb' : (proposedRow n rows x).1 ≤ y ∧
        y ≤ (proposedRow n rows x).2 := by simpa only [checkedRow, if_pos h] using hb
    have hvalid := h
    simp only [rowEndpointsOK, Bool.and_eq_true] at hvalid
    have hwindow := of_decide_eq_true hvalid.1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨hx, (mem_axisWindow n y).mpr ?_⟩, ?_⟩
    · exact ⟨hwindow.1.trans hb'.1, hb'.2.trans hwindow.2⟩
    · apply List.all_eq_true.mpr
      intro u hu
      have hh := List.all_eq_true.mp hvalid.2 u hu
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      exact decide_eq_true (row_between n q u x _ y _ hb'.1 hb'.2 hh.1 hh.2)
  · have hh : (1 : ℤ) ≤ y ∧ y ≤ 0 := by
      simpa only [checkedRow, if_neg h] using hb
    omega

theorem rowTotal_le_vertexPoints (n q : ℕ) (vertices : List (ℤ × ℤ)) (rows : Array (ℤ × ℤ)) :
    rowTotal n q vertices rows ≤ (vertexPoints n q vertices).card := by
  classical
  have hd : ((axisWindow n : Finset ℤ) : Set ℤ).PairwiseDisjoint (pointsInRow n q vertices rows) := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hp' : p.1 = x := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
    have hq' : p.1 = y := Finset.mem_singleton.mp (Finset.mem_product.mp hq).1
    exact hxy (hp'.symm.trans hq')
  have hs : (axisWindow n).biUnion (pointsInRow n q vertices rows) ⊆ vertexPoints n q vertices := by
    intro p hp
    obtain ⟨x,hx,hp'⟩ := Finset.mem_biUnion.mp hp
    exact row_subset n q vertices rows x hx hp'
  have hc := Finset.card_le_card hs
  rw [Finset.card_biUnion hd] at hc
  simpa [pointsInRow, rowTotal, Finset.card_product, Int.card_Icc] using hc


def CellBound (n target k x y : ℕ) : Prop :=
  ∀ c : ℝ × ℝ, (x = y ∨ x+2^k ≤ y) →
    axis x ≤ c.1 → c.1 ≤ axis (x+2^k) →
    axis y ≤ c.2 → c.2 ≤ axis (y+2^k) →
    0 ≤ c.1 → c.1 ≤ c.2 → c.2 ≤ 1/2 →
    target ≤ count ((n : ℝ)/2) c

theorem outside_leaf {n target k x y : ℕ} (h : y < x) : CellBound n target k x y := by
  intro c hgap
  have he : x ≤ y := hgap.elim le_of_eq (fun h => le_trans (Nat.le_add_right _ _) h)
  omega

theorem near_leaf {n target k x y : ℕ} (left right : Array (ℤ × ℤ))
    (hs : y+2^k ≤ 512)
    (hL : target ≤ rowTotal n scale nearLeft left)
    (hR : target ≤ rowTotal n scale nearRight right) :
    CellBound n target k x y := by
  intro c _ _ _ _ hY hx0 hxy hy0
  rcases in_near_hull c hx0 hxy (hY.trans (axis_mono hs)) with hl | hr
  · exact hL.trans ((rowTotal_le_vertexPoints _ _ _ _).trans
      (vertexPoints_le_count n scale (by decide) _ c hx0 hxy hy0 hl))
  · exact hR.trans ((rowTotal_le_vertexPoints _ _ _ _).trans
      (vertexPoints_le_count n scale (by decide) _ c hx0 hxy hy0 hr))

theorem ordinary_leaf {n target k x y : ℕ} (rows : Array (ℤ × ℤ))
    (h : target ≤ rowTotal n scale (cellVertices x y (2^k)) rows) :
    CellBound n target k x y := by
  intro c _ hx hX hy hY hx0 hxy hy0
  exact h.trans ((rowTotal_le_vertexPoints _ _ _ _).trans
    (vertexPoints_le_count n scale (by decide) _ c hx0 hxy hy0
      (in_cell_hull x y _ (by positivity) c hx hX hy hY hxy)))

private def children (x y w : ℕ) : List (ℕ × ℕ) :=
  [(x,y), (x+w,y), (x,y+w), (x+w,y+w)]

theorem join_children {n target k x y : ℕ}
    (h00 : CellBound n target k x y)
    (h10 : CellBound n target k (x+2^k) y)
    (h01 : CellBound n target k x (y+2^k))
    (h11 : CellBound n target k (x+2^k) (y+2^k)) :
    CellBound n target (k+1) x y := by
  intro c hgap hx hX hy hY hx0 hxy hy0
  let w := 2^k
  have hw : 0 < w := by dsimp [w]; positivity
  let X := if c.1 ≤ axis (x+w) then x else x+w
  let Y := if c.2 ≤ axis (y+w) then y else y+w
  have twice : 2^(k+1) = w+w := by simp [w,pow_succ,Nat.mul_two]
  have halves (s : ℕ) (t : ℝ) (hl : axis s ≤ t) (hu : t ≤ axis (s+2^(k+1))) :
      let a := if t ≤ axis (s+w) then s else s+w
      axis a ≤ t ∧ t ≤ axis (a+w) := by
    dsimp
    rw [twice, ← add_assoc] at hu
    split_ifs with h
    · exact ⟨hl, h⟩
    · exact ⟨le_of_not_ge h, hu⟩
  have hg : X = Y ∨ X+w ≤ Y := by
    rcases hgap with rfl | hg
    · by_cases h₁ : c.1 ≤ axis (x+w)
      · by_cases h₂ : c.2 ≤ axis (x+w)
        · simp [X,Y,h₁,h₂]
        · simp [X,Y,h₁,h₂]
      · have h₂ : ¬ c.2 ≤ axis (x+w) := fun h₂ => h₁ (hxy.trans h₂)
        simp [X,Y,h₁,h₂]
    · rw [twice, ← add_assoc] at hg
      by_cases h₁ : c.1 ≤ axis (x+w) <;> by_cases h₂ : c.2 ≤ axis (y+w) <;>
        simp only [X,Y,h₁,h₂,if_true,if_false] <;> omega
  have hm : (X,Y) ∈ children x y w := by
    by_cases h₁ : c.1 ≤ axis (x+w) <;> by_cases h₂ : c.2 ≤ axis (y+w) <;>
      simp [X,Y,h₁,h₂,children]
  have hnext : ∀ p ∈ children x y w, CellBound n target k p.1 p.2 := by
    intro p hp
    simp [children] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h00
    · exact h10
    · exact h01
    · exact h11
  exact hnext (X,Y) hm c hg (halves x c.1 hx hX).1 (halves x c.1 hx hX).2
    (halves y c.2 hy hY).1 (halves y c.2 hy hY).2 hx0 hxy hy0


theorem lower_of_checked (n target : ℕ)
    (h : CellBound n target 15 0 0) (c : ℝ × ℝ) :
    target ≤ count ((n : ℝ)/2) c := by
  obtain ⟨x,y,hx,hxy,hy,he⟩ := normalize_center ((n : ℝ)/2) c
  rw [he]
  have hz : axis 0 = 0 := by simp [axis]
  have hhalf : axis (0+2^15) = 1/2 := by norm_num [axis,scale]
  apply h (x,y) (Or.inl rfl)
  · simpa only [hz] using hx
  · simpa only [hhalf] using hxy.trans hy
  · simpa only [hz] using hx.trans hxy
  · simpa only [hhalf] using hy
  · exact hx
  · exact hxy
  · exact hy

theorem minimum_of_checked (n target : ℕ)
    (h : CellBound n target 15 0 0)
    (hc : ∃ c, count ((n : ℝ)/2) c = target) :
    sInf (range (count ((n : ℝ)/2))) = target := by
  refine le_antisymm (csInf_le' hc) ?_
  apply le_csInf (range_nonempty _)
  rintro _ ⟨c,rfl⟩
  exact lower_of_checked n target h c

end A123689

namespace A123689

set_option maxRecDepth 8192 in
private theorem near26 {k x y : ℕ} (h : y+2^k ≤ 512) :
    CellBound 26 522 k x y :=
  near_leaf #[(1,0), (-4,5), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,12), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,10), (-10,10), (-9,9), (-8,8), (-6,6), (-4,5), (1,0), (1,0)] #[(1,0), (-4,4), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,12), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,10), (-10,10), (-9,9), (-8,8), (-6,6), (-4,5), (0,0), (1,0)] h (by decide +kernel) (by decide +kernel)

private theorem cell26_9_0_0 : CellBound 26 522 9 0 0 :=
  near26 (by decide)

private theorem cell26_9_512_0 : CellBound 26 522 9 512 0 :=
  outside_leaf (by decide)

set_option maxRecDepth 8192 in
private theorem cell26_7_0_512 : CellBound 26 522 7 0 512 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,12), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,10), (-10,10), (-9,9), (-8,8), (-6,6), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell26_7_128_512 : CellBound 26 522 7 128 512 :=
  ordinary_leaf #[(1,0), (-4,4), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,12), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,10), (-10,10), (-9,9), (-8,8), (-6,6), (-4,5), (0,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell26_7_0_640 : CellBound 26 522 7 0 640 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,12), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,10), (-10,10), (-9,9), (-8,8), (-6,6), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell26_7_128_640 : CellBound 26 522 7 128 640 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,12), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,10), (-10,10), (-9,9), (-8,8), (-6,6), (-4,5), (0,0), (1,0)] (by decide +kernel)

private theorem cell26_8_0_512 : CellBound 26 522 8 0 512 :=
  join_children cell26_7_0_512 cell26_7_128_512 cell26_7_0_640 cell26_7_128_640

set_option maxRecDepth 8192 in
private theorem cell26_8_256_512 : CellBound 26 522 8 256 512 :=
  ordinary_leaf #[(1,0), (-4,4), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,12), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,10), (-10,10), (-9,9), (-8,8), (-6,6), (-4,5), (0,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell26_8_0_768 : CellBound 26 522 8 0 768 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,12), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,10), (-10,10), (-9,9), (-8,8), (-6,6), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell26_8_256_768 : CellBound 26 522 8 256 768 :=
  ordinary_leaf #[(1,0), (-4,4), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,12), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,10), (-10,10), (-9,9), (-8,8), (-6,6), (-4,5), (0,0), (1,0)] (by decide +kernel)

private theorem cell26_9_0_512 : CellBound 26 522 9 0 512 :=
  join_children cell26_8_0_512 cell26_8_256_512 cell26_8_0_768 cell26_8_256_768

set_option maxRecDepth 8192 in
private theorem cell26_9_512_512 : CellBound 26 522 9 512 512 :=
  ordinary_leaf #[(1,0), (-4,4), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,12), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,10), (-10,10), (-9,9), (-8,8), (-6,6), (-5,5), (0,0), (1,0)] (by decide +kernel)

private theorem cell26_10_0_0 : CellBound 26 522 10 0 0 :=
  join_children cell26_9_0_0 cell26_9_512_0 cell26_9_0_512 cell26_9_512_512

private theorem cell26_10_1024_0 : CellBound 26 522 10 1024 0 :=
  outside_leaf (by decide)

set_option maxRecDepth 8192 in
private theorem cell26_8_0_1024 : CellBound 26 522 8 0 1024 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,12), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,10), (-10,10), (-9,9), (-8,8), (-6,6), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell26_8_256_1024 : CellBound 26 522 8 256 1024 :=
  ordinary_leaf #[(1,0), (-4,4), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,12), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,10), (-10,10), (-9,9), (-8,8), (-6,6), (-4,5), (0,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell26_8_0_1280 : CellBound 26 522 8 0 1280 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,12), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,10), (-10,10), (-9,9), (-8,8), (-6,6), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell26_8_256_1280 : CellBound 26 522 8 256 1280 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,12), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,10), (-10,10), (-9,9), (-8,8), (-6,6), (-4,5), (0,0), (1,0)] (by decide +kernel)

private theorem cell26_9_0_1024 : CellBound 26 522 9 0 1024 :=
  join_children cell26_8_0_1024 cell26_8_256_1024 cell26_8_0_1280 cell26_8_256_1280

set_option maxRecDepth 8192 in
private theorem cell26_9_512_1024 : CellBound 26 522 9 512 1024 :=
  ordinary_leaf #[(1,0), (-4,4), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,12), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,10), (-10,10), (-9,9), (-8,8), (-6,6), (-4,5), (0,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell26_9_0_1536 : CellBound 26 522 9 0 1536 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,12), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,10), (-10,10), (-9,9), (-8,8), (-6,6), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell26_9_512_1536 : CellBound 26 522 9 512 1536 :=
  ordinary_leaf #[(1,0), (-4,4), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,12), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,10), (-10,10), (-9,9), (-8,8), (-6,6), (-4,5), (0,0), (1,0)] (by decide +kernel)

private theorem cell26_10_0_1024 : CellBound 26 522 10 0 1024 :=
  join_children cell26_9_0_1024 cell26_9_512_1024 cell26_9_0_1536 cell26_9_512_1536

set_option maxRecDepth 8192 in
private theorem cell26_10_1024_1024 : CellBound 26 522 10 1024 1024 :=
  ordinary_leaf #[(1,0), (-4,4), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,12), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,10), (-10,10), (-9,9), (-8,8), (-6,6), (-5,5), (0,0), (1,0)] (by decide +kernel)

private theorem cell26_11_0_0 : CellBound 26 522 11 0 0 :=
  join_children cell26_10_0_0 cell26_10_1024_0 cell26_10_0_1024 cell26_10_1024_1024

private theorem cell26_11_2048_0 : CellBound 26 522 11 2048 0 :=
  outside_leaf (by decide)

set_option maxRecDepth 8192 in
private theorem cell26_9_0_2048 : CellBound 26 522 9 0 2048 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,12), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,10), (-10,10), (-9,9), (-8,8), (-6,6), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell26_9_512_2048 : CellBound 26 522 9 512 2048 :=
  ordinary_leaf #[(1,0), (-4,4), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,12), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,10), (-10,10), (-9,9), (-8,8), (-6,6), (-4,5), (0,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell26_9_0_2560 : CellBound 26 522 9 0 2560 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,13), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,10), (-10,10), (-9,9), (-8,8), (-6,6), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell26_9_512_2560 : CellBound 26 522 9 512 2560 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,13), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,10), (-10,10), (-9,9), (-8,8), (-6,6), (-4,5), (0,0), (1,0)] (by decide +kernel)

private theorem cell26_10_0_2048 : CellBound 26 522 10 0 2048 :=
  join_children cell26_9_0_2048 cell26_9_512_2048 cell26_9_0_2560 cell26_9_512_2560

set_option maxRecDepth 8192 in
private theorem cell26_10_1024_2048 : CellBound 26 522 10 1024 2048 :=
  ordinary_leaf #[(1,0), (-4,4), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,12), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,10), (-10,10), (-9,9), (-8,8), (-6,6), (-4,5), (0,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell26_10_0_3072 : CellBound 26 522 10 0 3072 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,13), (-12,13), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,11), (-10,10), (-9,9), (-8,8), (-6,6), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell26_10_1024_3072 : CellBound 26 522 10 1024 3072 :=
  ordinary_leaf #[(1,0), (-4,4), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,13), (-12,13), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,11), (-10,10), (-9,9), (-8,8), (-6,6), (-4,5), (0,0), (1,0)] (by decide +kernel)

private theorem cell26_11_0_2048 : CellBound 26 522 11 0 2048 :=
  join_children cell26_10_0_2048 cell26_10_1024_2048 cell26_10_0_3072 cell26_10_1024_3072

set_option maxRecDepth 8192 in
private theorem cell26_11_2048_2048 : CellBound 26 522 11 2048 2048 :=
  ordinary_leaf #[(1,0), (-4,4), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,12), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,11), (-10,10), (-9,9), (-8,8), (-6,7), (-5,5), (0,0), (1,0)] (by decide +kernel)

private theorem cell26_12_0_0 : CellBound 26 522 12 0 0 :=
  join_children cell26_11_0_0 cell26_11_2048_0 cell26_11_0_2048 cell26_11_2048_2048

private theorem cell26_12_4096_0 : CellBound 26 522 12 4096 0 :=
  outside_leaf (by decide)

set_option maxRecDepth 8192 in
private theorem cell26_12_0_4096 : CellBound 26 522 12 0 4096 :=
  ordinary_leaf #[(1,0), (-4,4), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,13), (-12,13), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,11), (-10,10), (-9,9), (-8,8), (-6,6), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell26_12_4096_4096 : CellBound 26 522 12 4096 4096 :=
  ordinary_leaf #[(1,0), (-4,4), (-6,6), (-8,8), (-9,9), (-10,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,13), (-12,13), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,11), (-10,10), (-9,9), (-8,8), (-6,7), (-5,5), (-1,1), (1,0)] (by decide +kernel)

private theorem cell26_13_0_0 : CellBound 26 522 13 0 0 :=
  join_children cell26_12_0_0 cell26_12_4096_0 cell26_12_0_4096 cell26_12_4096_4096

private theorem cell26_13_8192_0 : CellBound 26 522 13 8192 0 :=
  outside_leaf (by decide)

set_option maxRecDepth 8192 in
private theorem cell26_13_0_8192 : CellBound 26 522 13 0 8192 :=
  ordinary_leaf #[(1,0), (-4,4), (-6,6), (-7,8), (-9,9), (-9,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,13), (-12,13), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,11), (-9,10), (-9,9), (-8,8), (-6,7), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell26_13_8192_8192 : CellBound 26 522 13 8192 8192 :=
  ordinary_leaf #[(1,0), (-4,4), (-6,6), (-7,8), (-8,9), (-9,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,12), (-12,13), (-12,13), (-12,13), (-12,12), (-12,12), (-12,12), (-11,12), (-11,11), (-10,11), (-10,10), (-9,9), (-8,8), (-6,7), (-5,5), (-1,1), (1,0)] (by decide +kernel)

private theorem cell26_14_0_0 : CellBound 26 522 14 0 0 :=
  join_children cell26_13_0_0 cell26_13_8192_0 cell26_13_0_8192 cell26_13_8192_8192

private theorem cell26_14_16384_0 : CellBound 26 522 14 16384 0 :=
  outside_leaf (by decide)

set_option maxRecDepth 8192 in
private theorem cell26_12_0_16384 : CellBound 26 522 12 0 16384 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-7,8), (-9,9), (-9,10), (-10,11), (-11,11), (-11,12), (-12,12), (-12,12), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,12), (-12,12), (-11,12), (-11,11), (-10,11), (-9,10), (-9,9), (-7,8), (-6,7), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell26_12_4096_16384 : CellBound 26 522 12 4096 16384 :=
  ordinary_leaf #[(1,0), (-4,4), (-6,6), (-7,8), (-8,9), (-9,10), (-10,11), (-11,11), (-11,12), (-12,12), (-12,12), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,12), (-12,12), (-11,12), (-11,11), (-10,11), (-9,10), (-9,9), (-8,8), (-6,7), (-4,5), (0,1), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell26_12_0_20480 : CellBound 26 522 12 0 20480 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-7,8), (-8,9), (-9,10), (-10,11), (-11,11), (-11,12), (-11,12), (-12,12), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,12), (-11,12), (-11,12), (-11,11), (-10,11), (-9,10), (-9,9), (-7,8), (-6,7), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell26_12_4096_20480 : CellBound 26 522 12 4096 20480 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-7,8), (-8,9), (-9,10), (-10,11), (-11,11), (-11,12), (-11,12), (-12,12), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,12), (-12,12), (-11,12), (-11,11), (-10,11), (-9,10), (-9,9), (-8,8), (-6,7), (-4,5), (0,1), (1,0)] (by decide +kernel)

private theorem cell26_13_0_16384 : CellBound 26 522 13 0 16384 :=
  join_children cell26_12_0_16384 cell26_12_4096_16384 cell26_12_0_20480 cell26_12_4096_20480

set_option maxRecDepth 8192 in
private theorem cell26_13_8192_16384 : CellBound 26 522 13 8192 16384 :=
  ordinary_leaf #[(1,0), (-3,4), (-6,6), (-7,8), (-8,9), (-9,10), (-10,11), (-11,11), (-11,12), (-11,12), (-12,12), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,12), (-12,12), (-11,12), (-11,11), (-10,11), (-9,10), (-9,9), (-8,8), (-6,7), (-4,5), (-1,2), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell26_13_0_24576 : CellBound 26 522 13 0 24576 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-7,8), (-8,9), (-9,10), (-10,11), (-10,11), (-11,12), (-11,12), (-12,12), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-11,12), (-11,12), (-11,11), (-10,11), (-9,10), (-8,9), (-7,8), (-6,7), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell26_13_8192_24576 : CellBound 26 522 13 8192 24576 :=
  ordinary_leaf #[(1,0), (-3,4), (-6,6), (-7,8), (-8,9), (-9,10), (-10,11), (-10,11), (-11,12), (-11,12), (-12,12), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-11,12), (-11,12), (-11,11), (-10,11), (-9,10), (-8,9), (-7,8), (-6,7), (-4,5), (-1,2), (1,0)] (by decide +kernel)

private theorem cell26_14_0_16384 : CellBound 26 522 14 0 16384 :=
  join_children cell26_13_0_16384 cell26_13_8192_16384 cell26_13_0_24576 cell26_13_8192_24576

set_option maxRecDepth 8192 in
private theorem cell26_14_16384_16384 : CellBound 26 522 14 16384 16384 :=
  ordinary_leaf #[(1,0), (-3,4), (-5,6), (-7,8), (-8,9), (-9,10), (-10,11), (-10,11), (-11,12), (-11,12), (-12,12), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,12), (-11,12), (-11,12), (-11,11), (-10,11), (-9,10), (-9,9), (-8,8), (-6,7), (-5,5), (-2,2), (1,0)] (by decide +kernel)

private theorem cell26_15_0_0 : CellBound 26 522 15 0 0 :=
  join_children cell26_14_0_0 cell26_14_16384_0 cell26_14_0_16384 cell26_14_16384_16384

set_option maxRecDepth 8192 in
private theorem cell27_14_0_0 : CellBound 27 560 14 0 0 :=
  ordinary_leaf #[(-2,2), (-5,5), (-7,7), (-8,9), (-9,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,13), (-13,13), (-13,13), (-12,13), (-12,12), (-12,12), (-11,12), (-11,11), (-10,10), (-9,10), (-8,9), (-7,7), (-5,6), (-3,3), (1,0)] (by decide +kernel)

private theorem cell27_14_16384_0 : CellBound 27 560 14 16384 0 :=
  outside_leaf (by decide)

set_option maxRecDepth 8192 in
private theorem cell27_14_0_16384 : CellBound 27 560 14 0 16384 :=
  ordinary_leaf #[(-2,2), (-5,5), (-6,7), (-8,9), (-9,10), (-10,10), (-10,11), (-11,12), (-11,12), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,11), (-9,10), (-8,9), (-7,8), (-5,6), (-3,3), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell27_13_16384_16384 : CellBound 27 560 13 16384 16384 :=
  ordinary_leaf #[(-1,2), (-5,5), (-6,7), (-8,9), (-9,10), (-10,10), (-10,11), (-11,12), (-12,12), (-12,13), (-12,13), (-12,13), (-13,13), (-13,13), (-13,13), (-13,13), (-12,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,11), (-9,10), (-8,9), (-7,8), (-6,6), (-4,4), (1,0)] (by decide +kernel)

private theorem cell27_13_24576_16384 : CellBound 27 560 13 24576 16384 :=
  outside_leaf (by decide)

set_option maxRecDepth 8192 in
private theorem cell27_13_16384_24576 : CellBound 27 560 13 16384 24576 :=
  ordinary_leaf #[(-1,2), (-4,5), (-6,7), (-8,9), (-9,10), (-10,10), (-10,11), (-11,12), (-11,12), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-11,12), (-11,12), (-10,11), (-9,10), (-8,9), (-7,8), (-6,7), (-3,4), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell27_12_24576_24576 : CellBound 27 560 12 24576 24576 :=
  ordinary_leaf #[(0,1), (-4,5), (-6,7), (-8,8), (-9,10), (-10,10), (-10,11), (-11,12), (-11,12), (-12,13), (-12,13), (-12,13), (-12,13), (-13,13), (-13,13), (-12,13), (-12,13), (-12,13), (-12,13), (-11,12), (-11,12), (-10,11), (-9,10), (-9,9), (-7,8), (-6,7), (-4,5), (1,0)] (by decide +kernel)

private theorem cell27_12_28672_24576 : CellBound 27 560 12 28672 24576 :=
  outside_leaf (by decide)

set_option maxRecDepth 8192 in
private theorem cell27_12_24576_28672 : CellBound 27 560 12 24576 28672 :=
  ordinary_leaf #[(0,1), (-4,5), (-6,7), (-8,8), (-9,10), (-10,10), (-10,11), (-11,12), (-11,12), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-11,12), (-11,12), (-10,11), (-9,10), (-8,9), (-7,8), (-6,7), (-4,5), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell27_11_28672_28672 : CellBound 27 560 11 28672 28672 :=
  ordinary_leaf #[(0,1), (-4,5), (-6,7), (-8,8), (-9,10), (-10,10), (-10,11), (-11,12), (-11,12), (-12,13), (-12,13), (-12,13), (-12,13), (-13,13), (-13,13), (-12,13), (-12,13), (-12,13), (-12,13), (-11,12), (-11,12), (-10,11), (-9,10), (-9,9), (-7,8), (-6,7), (-4,5), (1,0)] (by decide +kernel)

private theorem cell27_11_30720_28672 : CellBound 27 560 11 30720 28672 :=
  outside_leaf (by decide)

set_option maxRecDepth 8192 in
private theorem cell27_11_28672_30720 : CellBound 27 560 11 28672 30720 :=
  ordinary_leaf #[(0,1), (-4,5), (-6,7), (-8,8), (-9,10), (-10,10), (-10,11), (-11,12), (-11,12), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-11,12), (-11,12), (-10,11), (-9,10), (-9,9), (-7,8), (-6,7), (-4,5), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell27_11_30720_30720 : CellBound 27 560 11 30720 30720 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-7,8), (-9,10), (-9,10), (-10,11), (-11,12), (-11,12), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-12,13), (-11,12), (-11,12), (-10,11), (-9,10), (-9,10), (-7,8), (-6,7), (-4,5), (1,0)] (by decide +kernel)

private theorem cell27_12_28672_28672 : CellBound 27 560 12 28672 28672 :=
  join_children cell27_11_28672_28672 cell27_11_30720_28672 cell27_11_28672_30720 cell27_11_30720_30720

private theorem cell27_13_24576_24576 : CellBound 27 560 13 24576 24576 :=
  join_children cell27_12_24576_24576 cell27_12_28672_24576 cell27_12_24576_28672 cell27_12_28672_28672

private theorem cell27_14_16384_16384 : CellBound 27 560 14 16384 16384 :=
  join_children cell27_13_16384_16384 cell27_13_24576_16384 cell27_13_16384_24576 cell27_13_24576_24576

private theorem cell27_15_0_0 : CellBound 27 560 15 0 0 :=
  join_children cell27_14_0_0 cell27_14_16384_0 cell27_14_0_16384 cell27_14_16384_16384

set_option maxRecDepth 8192 in
private theorem cell28_12_0_0 : CellBound 28 608 12 0 0 :=
  ordinary_leaf #[(1,0), (-4,5), (-7,7), (-8,8), (-9,9), (-10,10), (-11,11), (-12,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,13), (-13,13), (-13,14), (-13,13), (-13,13), (-13,13), (-13,13), (-13,13), (-12,12), (-12,12), (-11,11), (-10,10), (-9,9), (-8,8), (-7,7), (-5,5), (1,0), (1,0)] (by decide +kernel)

private theorem cell28_12_4096_0 : CellBound 28 608 12 4096 0 :=
  outside_leaf (by decide)

set_option maxRecDepth 8192 in
private theorem cell28_11_0_4096 : CellBound 28 608 11 0 4096 :=
  ordinary_leaf #[(1,0), (-5,5), (-7,7), (-8,8), (-9,9), (-10,10), (-11,11), (-12,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-13,13), (-12,13), (-12,12), (-12,12), (-11,11), (-10,10), (-9,9), (-8,8), (-7,7), (-5,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_11_2048_4096 : CellBound 28 608 11 2048 4096 :=
  ordinary_leaf #[(1,0), (-4,5), (-7,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-13,13), (-12,13), (-12,12), (-12,12), (-11,11), (-10,10), (-9,9), (-8,8), (-7,7), (-5,5), (0,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_10_0_6144 : CellBound 28 608 10 0 6144 :=
  ordinary_leaf #[(1,0), (-5,5), (-7,7), (-8,8), (-9,9), (-10,10), (-11,11), (-12,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-13,13), (-12,13), (-12,12), (-12,12), (-11,11), (-10,10), (-9,9), (-8,8), (-7,7), (-5,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_10_1024_6144 : CellBound 28 608 10 1024 6144 :=
  ordinary_leaf #[(1,0), (-5,5), (-7,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-13,13), (-12,13), (-12,12), (-12,12), (-11,11), (-10,10), (-9,9), (-8,8), (-7,7), (-5,5), (0,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_10_0_7168 : CellBound 28 608 10 0 7168 :=
  ordinary_leaf #[(1,0), (-5,5), (-7,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,9), (-8,8), (-7,7), (-5,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_10_1024_7168 : CellBound 28 608 10 1024 7168 :=
  ordinary_leaf #[(1,0), (-4,5), (-7,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-13,13), (-12,13), (-12,12), (-12,12), (-11,11), (-10,10), (-9,9), (-8,8), (-7,7), (-5,5), (0,0), (1,0)] (by decide +kernel)

private theorem cell28_11_0_6144 : CellBound 28 608 11 0 6144 :=
  join_children cell28_10_0_6144 cell28_10_1024_6144 cell28_10_0_7168 cell28_10_1024_7168

set_option maxRecDepth 8192 in
private theorem cell28_11_2048_6144 : CellBound 28 608 11 2048 6144 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-13,13), (-12,13), (-12,12), (-12,12), (-11,11), (-10,10), (-9,9), (-8,8), (-7,7), (-5,5), (0,1), (1,0)] (by decide +kernel)

private theorem cell28_12_0_4096 : CellBound 28 608 12 0 4096 :=
  join_children cell28_11_0_4096 cell28_11_2048_4096 cell28_11_0_6144 cell28_11_2048_6144

set_option maxRecDepth 8192 in
private theorem cell28_12_4096_4096 : CellBound 28 608 12 4096 4096 :=
  ordinary_leaf #[(1,0), (-4,4), (-6,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-13,13), (-12,13), (-12,12), (-12,12), (-11,11), (-10,10), (-9,9), (-8,8), (-7,7), (-5,5), (-1,1), (1,0)] (by decide +kernel)

private theorem cell28_13_0_0 : CellBound 28 608 13 0 0 :=
  join_children cell28_12_0_0 cell28_12_4096_0 cell28_12_0_4096 cell28_12_4096_4096

private theorem cell28_13_8192_0 : CellBound 28 608 13 8192 0 :=
  outside_leaf (by decide)

set_option maxRecDepth 8192 in
private theorem cell28_10_0_8192 : CellBound 28 608 10 0 8192 :=
  ordinary_leaf #[(1,0), (-5,5), (-7,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,9), (-8,8), (-7,7), (-5,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_10_1024_8192 : CellBound 28 608 10 1024 8192 :=
  ordinary_leaf #[(1,0), (-4,5), (-7,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,9), (-8,8), (-7,7), (-5,5), (0,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_10_0_9216 : CellBound 28 608 10 0 9216 :=
  ordinary_leaf #[(1,0), (-5,5), (-7,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,9), (-8,8), (-7,7), (-5,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_10_1024_9216 : CellBound 28 608 10 1024 9216 :=
  ordinary_leaf #[(1,0), (-4,5), (-7,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,9), (-8,8), (-7,7), (-5,5), (0,0), (1,0)] (by decide +kernel)

private theorem cell28_11_0_8192 : CellBound 28 608 11 0 8192 :=
  join_children cell28_10_0_8192 cell28_10_1024_8192 cell28_10_0_9216 cell28_10_1024_9216

set_option maxRecDepth 8192 in
private theorem cell28_11_2048_8192 : CellBound 28 608 11 2048 8192 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,9), (-8,8), (-7,7), (-5,5), (0,1), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_11_0_10240 : CellBound 28 608 11 0 10240 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,9), (-8,8), (-7,7), (-5,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_11_2048_10240 : CellBound 28 608 11 2048 10240 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,9), (-8,8), (-7,7), (-5,5), (0,1), (1,0)] (by decide +kernel)

private theorem cell28_12_0_8192 : CellBound 28 608 12 0 8192 :=
  join_children cell28_11_0_8192 cell28_11_2048_8192 cell28_11_0_10240 cell28_11_2048_10240

set_option maxRecDepth 8192 in
private theorem cell28_12_4096_8192 : CellBound 28 608 12 4096 8192 :=
  ordinary_leaf #[(1,0), (-4,4), (-6,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,9), (-8,8), (-7,7), (-5,5), (-1,1), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_9_0_12288 : CellBound 28 608 9 0 12288 :=
  ordinary_leaf #[(1,0), (-4,5), (-7,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,9), (-8,8), (-7,7), (-5,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_9_512_12288 : CellBound 28 608 9 512 12288 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,9), (-8,8), (-7,7), (-5,5), (0,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_8_0_12800 : CellBound 28 608 8 0 12800 :=
  ordinary_leaf #[(1,0), (-4,5), (-7,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,9), (-8,8), (-7,7), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_8_256_12800 : CellBound 28 608 8 256 12800 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,9), (-8,8), (-7,7), (-5,5), (0,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_8_0_13056 : CellBound 28 608 8 0 13056 :=
  ordinary_leaf #[(1,0), (-4,5), (-7,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,9), (-8,8), (-7,7), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_8_256_13056 : CellBound 28 608 8 256 13056 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,10), (-8,8), (-7,7), (-5,5), (0,0), (1,0)] (by decide +kernel)

private theorem cell28_9_0_12800 : CellBound 28 608 9 0 12800 :=
  join_children cell28_8_0_12800 cell28_8_256_12800 cell28_8_0_13056 cell28_8_256_13056

set_option maxRecDepth 8192 in
private theorem cell28_9_512_12800 : CellBound 28 608 9 512 12800 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,10), (-8,8), (-7,7), (-5,5), (0,0), (1,0)] (by decide +kernel)

private theorem cell28_10_0_12288 : CellBound 28 608 10 0 12288 :=
  join_children cell28_9_0_12288 cell28_9_512_12288 cell28_9_0_12800 cell28_9_512_12800

set_option maxRecDepth 8192 in
private theorem cell28_10_1024_12288 : CellBound 28 608 10 1024 12288 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,10), (-8,8), (-7,7), (-5,5), (0,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_9_0_13312 : CellBound 28 608 9 0 13312 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,10), (-8,8), (-7,7), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_9_512_13312 : CellBound 28 608 9 512 13312 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,10), (-8,8), (-7,7), (-5,5), (0,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_9_0_13824 : CellBound 28 608 9 0 13824 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,10), (-8,8), (-6,7), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_9_512_13824 : CellBound 28 608 9 512 13824 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,10), (-8,8), (-7,7), (-4,5), (0,0), (1,0)] (by decide +kernel)

private theorem cell28_10_0_13312 : CellBound 28 608 10 0 13312 :=
  join_children cell28_9_0_13312 cell28_9_512_13312 cell28_9_0_13824 cell28_9_512_13824

set_option maxRecDepth 8192 in
private theorem cell28_10_1024_13312 : CellBound 28 608 10 1024 13312 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,10), (-8,8), (-7,7), (-5,5), (0,0), (1,0)] (by decide +kernel)

private theorem cell28_11_0_12288 : CellBound 28 608 11 0 12288 :=
  join_children cell28_10_0_12288 cell28_10_1024_12288 cell28_10_0_13312 cell28_10_1024_13312

set_option maxRecDepth 8192 in
private theorem cell28_11_2048_12288 : CellBound 28 608 11 2048 12288 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,10), (-8,8), (-7,7), (-5,5), (0,1), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_10_0_14336 : CellBound 28 608 10 0 14336 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,10), (-8,8), (-6,7), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_10_1024_14336 : CellBound 28 608 10 1024 14336 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,10), (-8,8), (-7,7), (-5,5), (0,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_10_0_15360 : CellBound 28 608 10 0 15360 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,10), (-8,8), (-6,7), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_10_1024_15360 : CellBound 28 608 10 1024 15360 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,10), (-8,8), (-6,7), (-4,5), (0,0), (1,0)] (by decide +kernel)

private theorem cell28_11_0_14336 : CellBound 28 608 11 0 14336 :=
  join_children cell28_10_0_14336 cell28_10_1024_14336 cell28_10_0_15360 cell28_10_1024_15360

set_option maxRecDepth 8192 in
private theorem cell28_11_2048_14336 : CellBound 28 608 11 2048 14336 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,10), (-8,8), (-7,7), (-5,5), (0,1), (1,0)] (by decide +kernel)

private theorem cell28_12_0_12288 : CellBound 28 608 12 0 12288 :=
  join_children cell28_11_0_12288 cell28_11_2048_12288 cell28_11_0_14336 cell28_11_2048_14336

set_option maxRecDepth 8192 in
private theorem cell28_12_4096_12288 : CellBound 28 608 12 4096 12288 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,10), (-8,8), (-7,7), (-5,5), (-1,1), (1,0)] (by decide +kernel)

private theorem cell28_13_0_8192 : CellBound 28 608 13 0 8192 :=
  join_children cell28_12_0_8192 cell28_12_4096_8192 cell28_12_0_12288 cell28_12_4096_12288

set_option maxRecDepth 8192 in
private theorem cell28_13_8192_8192 : CellBound 28 608 13 8192 8192 :=
  ordinary_leaf #[(1,0), (-4,4), (-6,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,10), (-8,8), (-7,7), (-5,5), (-1,1), (1,0)] (by decide +kernel)

private theorem cell28_14_0_0 : CellBound 28 608 14 0 0 :=
  join_children cell28_13_0_0 cell28_13_8192_0 cell28_13_0_8192 cell28_13_8192_8192

private theorem cell28_14_16384_0 : CellBound 28 608 14 16384 0 :=
  outside_leaf (by decide)

set_option maxRecDepth 8192 in
private theorem cell28_11_0_16384 : CellBound 28 608 11 0 16384 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,10), (-8,8), (-6,7), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_11_2048_16384 : CellBound 28 608 11 2048 16384 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,10), (-8,8), (-6,7), (-4,5), (0,1), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_11_0_18432 : CellBound 28 608 11 0 18432 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,11), (-9,10), (-8,8), (-6,7), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_11_2048_18432 : CellBound 28 608 11 2048 18432 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,11), (-9,10), (-8,8), (-6,7), (-4,5), (0,1), (1,0)] (by decide +kernel)

private theorem cell28_12_0_16384 : CellBound 28 608 12 0 16384 :=
  join_children cell28_11_0_16384 cell28_11_2048_16384 cell28_11_0_18432 cell28_11_2048_18432

set_option maxRecDepth 8192 in
private theorem cell28_12_4096_16384 : CellBound 28 608 12 4096 16384 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,11), (-9,10), (-8,8), (-7,7), (-5,5), (-1,1), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_12_0_20480 : CellBound 28 608 12 0 20480 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,10), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,11), (-9,10), (-8,8), (-6,7), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_12_4096_20480 : CellBound 28 608 12 4096 20480 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,8), (-9,9), (-10,10), (-11,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,11), (-9,10), (-8,9), (-6,7), (-4,5), (0,1), (1,0)] (by decide +kernel)

private theorem cell28_13_0_16384 : CellBound 28 608 13 0 16384 :=
  join_children cell28_12_0_16384 cell28_12_4096_16384 cell28_12_0_20480 cell28_12_4096_20480

set_option maxRecDepth 8192 in
private theorem cell28_13_8192_16384 : CellBound 28 608 13 8192 16384 :=
  ordinary_leaf #[(1,0), (-4,4), (-6,7), (-7,8), (-9,9), (-10,10), (-10,11), (-11,12), (-12,12), (-12,13), (-12,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,11), (-9,10), (-8,9), (-7,7), (-5,5), (-1,2), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_13_0_24576 : CellBound 28 608 13 0 24576 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-7,8), (-9,10), (-10,10), (-10,11), (-11,12), (-12,12), (-12,13), (-12,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-12,13), (-12,13), (-12,13), (-11,12), (-10,11), (-10,11), (-9,10), (-8,9), (-6,7), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_13_8192_24576 : CellBound 28 608 13 8192 24576 :=
  ordinary_leaf #[(1,0), (-4,4), (-6,7), (-7,8), (-9,9), (-10,10), (-10,11), (-11,12), (-12,12), (-12,13), (-12,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-12,13), (-12,13), (-12,13), (-11,12), (-11,11), (-10,11), (-9,10), (-8,9), (-6,7), (-4,5), (-1,2), (1,0)] (by decide +kernel)

private theorem cell28_14_0_16384 : CellBound 28 608 14 0 16384 :=
  join_children cell28_13_0_16384 cell28_13_8192_16384 cell28_13_0_24576 cell28_13_8192_24576

set_option maxRecDepth 8192 in
private theorem cell28_13_16384_16384 : CellBound 28 608 13 16384 16384 :=
  ordinary_leaf #[(1,0), (-3,4), (-6,6), (-7,8), (-9,9), (-10,10), (-10,11), (-11,12), (-12,12), (-12,13), (-12,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,13), (-11,12), (-11,11), (-10,11), (-9,10), (-8,9), (-7,7), (-5,6), (-2,2), (1,0)] (by decide +kernel)

private theorem cell28_13_24576_16384 : CellBound 28 608 13 24576 16384 :=
  outside_leaf (by decide)

set_option maxRecDepth 8192 in
private theorem cell28_13_16384_24576 : CellBound 28 608 13 16384 24576 :=
  ordinary_leaf #[(1,0), (-3,4), (-6,6), (-7,8), (-8,9), (-9,10), (-10,11), (-11,12), (-11,12), (-12,13), (-12,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-12,13), (-12,13), (-12,13), (-11,12), (-11,12), (-10,11), (-9,10), (-8,9), (-7,7), (-5,6), (-2,3), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell28_13_24576_24576 : CellBound 28 608 13 24576 24576 :=
  ordinary_leaf #[(1,0), (-3,4), (-5,6), (-7,8), (-8,9), (-9,10), (-10,11), (-11,12), (-11,12), (-12,13), (-12,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-12,13), (-12,13), (-11,12), (-11,12), (-10,11), (-9,10), (-8,9), (-7,8), (-5,6), (-2,3), (1,0)] (by decide +kernel)

private theorem cell28_14_16384_16384 : CellBound 28 608 14 16384 16384 :=
  join_children cell28_13_16384_16384 cell28_13_24576_16384 cell28_13_16384_24576 cell28_13_24576_24576

private theorem cell28_15_0_0 : CellBound 28 608 15 0 0 :=
  join_children cell28_14_0_0 cell28_14_16384_0 cell28_14_0_16384 cell28_14_16384_16384

set_option maxRecDepth 8192 in
private theorem cell29_14_0_0 : CellBound 29 648 14 0 0 :=
  ordinary_leaf #[(-2,2), (-5,6), (-7,8), (-8,9), (-10,10), (-10,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,13), (-13,14), (-14,14), (-14,14), (-14,14), (-14,14), (-14,14), (-13,14), (-13,13), (-13,13), (-12,13), (-12,12), (-11,12), (-11,11), (-10,10), (-9,9), (-7,8), (-6,6), (-3,3), (1,0)] (by decide +kernel)

private theorem cell29_14_16384_0 : CellBound 29 648 14 16384 0 :=
  outside_leaf (by decide)

set_option maxRecDepth 8192 in
private theorem cell29_13_0_16384 : CellBound 29 648 13 0 16384 :=
  ordinary_leaf #[(-2,3), (-5,6), (-7,8), (-8,9), (-10,10), (-10,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,14), (-13,14), (-13,14), (-14,14), (-14,14), (-14,14), (-13,14), (-13,14), (-13,14), (-13,13), (-12,13), (-12,12), (-11,12), (-10,11), (-10,10), (-9,9), (-7,8), (-6,6), (-3,4), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell29_13_8192_16384 : CellBound 29 648 13 8192 16384 :=
  ordinary_leaf #[(-2,2), (-5,6), (-7,8), (-8,9), (-9,10), (-10,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,14), (-13,14), (-13,14), (-14,14), (-14,14), (-14,14), (-14,14), (-13,14), (-13,14), (-13,13), (-12,13), (-12,13), (-11,12), (-11,11), (-10,10), (-9,9), (-7,8), (-6,6), (-3,4), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell29_13_0_24576 : CellBound 29 648 13 0 24576 :=
  ordinary_leaf #[(-2,3), (-5,6), (-7,8), (-8,9), (-9,10), (-10,11), (-11,12), (-12,13), (-12,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,13), (-12,13), (-12,13), (-11,12), (-10,11), (-10,10), (-8,9), (-7,8), (-5,6), (-3,4), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell29_13_8192_24576 : CellBound 29 648 13 8192 24576 :=
  ordinary_leaf #[(-2,3), (-5,6), (-7,8), (-8,9), (-9,10), (-10,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-12,13), (-12,13), (-11,12), (-10,11), (-10,10), (-9,9), (-7,8), (-6,7), (-3,4), (1,0)] (by decide +kernel)

private theorem cell29_14_0_16384 : CellBound 29 648 14 0 16384 :=
  join_children cell29_13_0_16384 cell29_13_8192_16384 cell29_13_0_24576 cell29_13_8192_24576

set_option maxRecDepth 8192 in
private theorem cell29_13_16384_16384 : CellBound 29 648 13 16384 16384 :=
  ordinary_leaf #[(-1,2), (-5,5), (-7,7), (-8,9), (-9,10), (-10,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,14), (-13,14), (-13,14), (-14,14), (-14,14), (-14,14), (-14,14), (-13,14), (-13,14), (-13,13), (-12,13), (-12,13), (-11,12), (-11,11), (-10,10), (-9,9), (-8,8), (-6,7), (-4,4), (1,0)] (by decide +kernel)

private theorem cell29_13_24576_16384 : CellBound 29 648 13 24576 16384 :=
  outside_leaf (by decide)

set_option maxRecDepth 8192 in
private theorem cell29_13_16384_24576 : CellBound 29 648 13 16384 24576 :=
  ordinary_leaf #[(-1,2), (-5,5), (-7,7), (-8,9), (-9,10), (-10,11), (-11,12), (-11,12), (-12,13), (-12,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-12,13), (-12,13), (-11,12), (-11,11), (-10,11), (-9,10), (-7,8), (-6,7), (-4,4), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell29_13_24576_24576 : CellBound 29 648 13 24576 24576 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,9), (-9,10), (-10,11), (-11,12), (-11,12), (-12,13), (-12,13), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-13,14), (-12,13), (-12,13), (-11,12), (-11,12), (-10,11), (-9,10), (-8,9), (-6,7), (-4,5), (1,0)] (by decide +kernel)

private theorem cell29_14_16384_16384 : CellBound 29 648 14 16384 16384 :=
  join_children cell29_13_16384_16384 cell29_13_24576_16384 cell29_13_16384_24576 cell29_13_24576_24576

private theorem cell29_15_0_0 : CellBound 29 648 15 0 0 :=
  join_children cell29_14_0_0 cell29_14_16384_0 cell29_14_0_16384 cell29_14_16384_16384

set_option maxRecDepth 8192 in
private theorem cell30_12_0_0 : CellBound 30 698 12 0 0 :=
  ordinary_leaf #[(1,0), (-5,5), (-7,7), (-8,8), (-10,10), (-11,11), (-11,12), (-12,12), (-13,13), (-13,13), (-14,14), (-14,14), (-14,14), (-14,14), (-14,14), (-14,15), (-14,14), (-14,14), (-14,14), (-14,14), (-14,14), (-13,13), (-13,13), (-12,12), (-11,12), (-11,11), (-10,10), (-8,9), (-7,7), (-5,5), (1,0), (1,0)] (by decide +kernel)

private theorem cell30_12_4096_0 : CellBound 30 698 12 4096 0 :=
  outside_leaf (by decide)

set_option maxRecDepth 8192 in
private theorem cell30_12_0_4096 : CellBound 30 698 12 0 4096 :=
  ordinary_leaf #[(1,0), (-5,5), (-7,7), (-8,8), (-10,10), (-10,11), (-11,12), (-12,12), (-13,13), (-13,13), (-13,14), (-14,14), (-14,14), (-14,14), (-14,15), (-14,15), (-14,15), (-14,14), (-14,14), (-14,14), (-14,14), (-13,13), (-13,13), (-12,12), (-11,12), (-11,11), (-10,10), (-8,9), (-7,7), (-5,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell30_12_4096_4096 : CellBound 30 698 12 4096 4096 :=
  ordinary_leaf #[(1,0), (-4,5), (-7,7), (-8,8), (-9,10), (-10,11), (-11,12), (-12,12), (-13,13), (-13,13), (-13,14), (-14,14), (-14,14), (-14,14), (-14,15), (-14,15), (-14,15), (-14,14), (-14,14), (-14,14), (-14,14), (-13,13), (-13,13), (-12,12), (-11,12), (-11,11), (-10,10), (-8,9), (-7,7), (-5,5), (-1,1), (1,0)] (by decide +kernel)

private theorem cell30_13_0_0 : CellBound 30 698 13 0 0 :=
  join_children cell30_12_0_0 cell30_12_4096_0 cell30_12_0_4096 cell30_12_4096_4096

private theorem cell30_13_8192_0 : CellBound 30 698 13 8192 0 :=
  outside_leaf (by decide)

set_option maxRecDepth 8192 in
private theorem cell30_12_0_8192 : CellBound 30 698 12 0 8192 :=
  ordinary_leaf #[(1,0), (-5,5), (-7,7), (-8,9), (-9,10), (-10,11), (-11,12), (-12,12), (-13,13), (-13,13), (-13,14), (-14,14), (-14,14), (-14,14), (-14,15), (-14,15), (-14,15), (-14,14), (-14,14), (-14,14), (-13,14), (-13,13), (-13,13), (-12,12), (-11,12), (-10,11), (-10,10), (-8,9), (-7,7), (-5,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell30_12_4096_8192 : CellBound 30 698 12 4096 8192 :=
  ordinary_leaf #[(1,0), (-4,5), (-7,7), (-8,8), (-9,10), (-10,11), (-11,12), (-12,12), (-13,13), (-13,13), (-13,14), (-14,14), (-14,14), (-14,14), (-14,15), (-14,15), (-14,15), (-14,14), (-14,14), (-14,14), (-13,14), (-13,13), (-13,13), (-12,12), (-11,12), (-11,11), (-10,10), (-8,9), (-7,7), (-5,5), (-1,1), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell30_12_0_12288 : CellBound 30 698 12 0 12288 :=
  ordinary_leaf #[(1,0), (-4,5), (-7,7), (-8,9), (-9,10), (-10,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,14), (-14,14), (-14,14), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,14), (-14,14), (-13,14), (-13,13), (-13,13), (-12,12), (-11,12), (-10,11), (-9,10), (-8,9), (-7,7), (-5,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell30_12_4096_12288 : CellBound 30 698 12 4096 12288 :=
  ordinary_leaf #[(1,0), (-4,5), (-7,7), (-8,9), (-9,10), (-10,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,14), (-14,14), (-14,14), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,14), (-14,14), (-13,14), (-13,13), (-13,13), (-12,12), (-11,12), (-10,11), (-10,10), (-8,9), (-7,7), (-5,5), (-1,1), (1,0)] (by decide +kernel)

private theorem cell30_13_0_8192 : CellBound 30 698 13 0 8192 :=
  join_children cell30_12_0_8192 cell30_12_4096_8192 cell30_12_0_12288 cell30_12_4096_12288

set_option maxRecDepth 8192 in
private theorem cell30_13_8192_8192 : CellBound 30 698 13 8192 8192 :=
  ordinary_leaf #[(1,0), (-4,4), (-6,7), (-8,8), (-9,10), (-10,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,14), (-14,14), (-14,14), (-14,14), (-14,15), (-14,15), (-14,15), (-14,15), (-14,14), (-14,14), (-13,14), (-13,13), (-13,13), (-12,12), (-11,12), (-11,11), (-10,10), (-8,9), (-7,7), (-5,5), (-1,2), (1,0)] (by decide +kernel)

private theorem cell30_14_0_0 : CellBound 30 698 14 0 0 :=
  join_children cell30_13_0_0 cell30_13_8192_0 cell30_13_0_8192 cell30_13_8192_8192

private theorem cell30_14_16384_0 : CellBound 30 698 14 16384 0 :=
  outside_leaf (by decide)

set_option maxRecDepth 8192 in
private theorem cell30_11_0_16384 : CellBound 30 698 11 0 16384 :=
  ordinary_leaf #[(1,0), (-5,5), (-7,7), (-8,9), (-9,10), (-10,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,14), (-14,14), (-14,14), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,14), (-14,14), (-13,14), (-13,13), (-12,13), (-12,12), (-11,12), (-10,11), (-9,10), (-8,9), (-7,7), (-5,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell30_11_2048_16384 : CellBound 30 698 11 2048 16384 :=
  ordinary_leaf #[(1,0), (-4,5), (-7,7), (-8,9), (-9,10), (-10,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,14), (-14,14), (-14,14), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,14), (-14,14), (-13,14), (-13,14), (-13,13), (-12,12), (-11,12), (-10,11), (-9,10), (-8,9), (-7,7), (-5,5), (0,1), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell30_11_0_18432 : CellBound 30 698 11 0 18432 :=
  ordinary_leaf #[(1,0), (-4,5), (-7,7), (-8,9), (-9,10), (-10,11), (-11,12), (-12,12), (-12,13), (-13,14), (-13,14), (-14,14), (-14,14), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,14), (-14,14), (-13,14), (-13,14), (-12,13), (-12,12), (-11,12), (-10,11), (-9,10), (-8,9), (-7,7), (-5,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell30_11_2048_18432 : CellBound 30 698 11 2048 18432 :=
  ordinary_leaf #[(1,0), (-4,5), (-7,7), (-8,9), (-9,10), (-10,11), (-11,12), (-12,12), (-12,13), (-13,14), (-13,14), (-14,14), (-14,14), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,14), (-14,14), (-13,14), (-13,14), (-12,13), (-12,12), (-11,12), (-10,11), (-9,10), (-8,9), (-7,7), (-5,5), (0,1), (1,0)] (by decide +kernel)

private theorem cell30_12_0_16384 : CellBound 30 698 12 0 16384 :=
  join_children cell30_11_0_16384 cell30_11_2048_16384 cell30_11_0_18432 cell30_11_2048_18432

set_option maxRecDepth 8192 in
private theorem cell30_12_4096_16384 : CellBound 30 698 12 4096 16384 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,9), (-9,10), (-10,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,14), (-14,14), (-14,14), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,14), (-14,14), (-13,14), (-13,14), (-12,13), (-12,12), (-11,12), (-10,11), (-9,10), (-8,9), (-7,7), (-5,5), (-1,1), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell30_12_0_20480 : CellBound 30 698 12 0 20480 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,9), (-9,10), (-10,11), (-11,12), (-12,12), (-12,13), (-13,14), (-13,14), (-14,14), (-14,14), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,14), (-13,14), (-13,14), (-12,13), (-12,13), (-11,12), (-10,11), (-9,10), (-8,9), (-7,7), (-5,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell30_12_4096_20480 : CellBound 30 698 12 4096 20480 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,9), (-9,10), (-10,11), (-11,12), (-12,12), (-12,13), (-13,14), (-13,14), (-14,14), (-14,14), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,14), (-13,14), (-13,14), (-12,13), (-12,13), (-11,12), (-10,11), (-9,10), (-8,9), (-7,7), (-5,5), (0,1), (1,0)] (by decide +kernel)

private theorem cell30_13_0_16384 : CellBound 30 698 13 0 16384 :=
  join_children cell30_12_0_16384 cell30_12_4096_16384 cell30_12_0_20480 cell30_12_4096_20480

set_option maxRecDepth 8192 in
private theorem cell30_13_8192_16384 : CellBound 30 698 13 8192 16384 :=
  ordinary_leaf #[(1,0), (-4,4), (-6,7), (-8,8), (-9,10), (-10,11), (-11,12), (-12,12), (-12,13), (-13,13), (-13,14), (-14,14), (-14,14), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,14), (-14,14), (-13,14), (-13,14), (-12,13), (-12,13), (-11,12), (-10,11), (-9,10), (-8,9), (-7,7), (-5,5), (-1,2), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell30_12_0_24576 : CellBound 30 698 12 0 24576 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,9), (-9,10), (-10,11), (-11,12), (-12,13), (-12,13), (-13,14), (-13,14), (-14,14), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,14), (-13,14), (-13,14), (-12,13), (-12,13), (-11,12), (-10,11), (-9,10), (-8,9), (-7,7), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell30_12_4096_24576 : CellBound 30 698 12 4096 24576 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,9), (-9,10), (-10,11), (-11,12), (-12,12), (-12,13), (-13,14), (-13,14), (-13,14), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,14), (-13,14), (-13,14), (-12,13), (-12,13), (-11,12), (-10,11), (-9,10), (-8,9), (-7,7), (-5,5), (0,1), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell30_12_0_28672 : CellBound 30 698 12 0 28672 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,9), (-9,10), (-10,11), (-11,12), (-12,13), (-12,13), (-13,14), (-13,14), (-13,14), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-13,14), (-13,14), (-13,14), (-12,13), (-12,13), (-11,12), (-10,11), (-9,10), (-8,9), (-6,7), (-4,5), (1,0), (1,0)] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cell30_12_4096_28672 : CellBound 30 698 12 4096 28672 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,9), (-9,10), (-10,11), (-11,12), (-12,13), (-12,13), (-13,14), (-13,14), (-13,14), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-13,14), (-13,14), (-13,14), (-12,13), (-12,13), (-11,12), (-10,11), (-9,10), (-8,9), (-7,8), (-5,5), (0,1), (1,0)] (by decide +kernel)

private theorem cell30_13_0_24576 : CellBound 30 698 13 0 24576 :=
  join_children cell30_12_0_24576 cell30_12_4096_24576 cell30_12_0_28672 cell30_12_4096_28672

set_option maxRecDepth 8192 in
private theorem cell30_13_8192_24576 : CellBound 30 698 13 8192 24576 :=
  ordinary_leaf #[(1,0), (-4,5), (-6,7), (-8,9), (-9,10), (-10,11), (-11,12), (-12,12), (-12,13), (-13,14), (-13,14), (-13,14), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-13,14), (-13,14), (-13,14), (-12,13), (-12,13), (-11,12), (-10,11), (-9,10), (-8,9), (-7,8), (-5,6), (-1,2), (1,0)] (by decide +kernel)

private theorem cell30_14_0_16384 : CellBound 30 698 14 0 16384 :=
  join_children cell30_13_0_16384 cell30_13_8192_16384 cell30_13_0_24576 cell30_13_8192_24576

set_option maxRecDepth 8192 in
private theorem cell30_14_16384_16384 : CellBound 30 698 14 16384 16384 :=
  ordinary_leaf #[(1,0), (-3,4), (-6,7), (-7,8), (-9,10), (-10,11), (-11,12), (-11,12), (-12,13), (-13,13), (-13,14), (-13,14), (-14,14), (-14,15), (-14,15), (-14,15), (-14,15), (-14,15), (-14,14), (-14,14), (-13,14), (-13,14), (-12,13), (-12,13), (-11,12), (-10,11), (-9,10), (-8,9), (-7,8), (-5,6), (-2,2), (1,0)] (by decide +kernel)

private theorem cell30_15_0_0 : CellBound 30 698 15 0 0 :=
  join_children cell30_14_0_0 cell30_14_16384_0 cell30_14_0_16384 cell30_14_16384_16384

end A123689

open A123689 in
theorem OMA.solution : OMA.R_oeis_a123689_R1.H2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact minimum_of_checked 26 522 cell26_15_0_0
      ⟨rationalCenter 1000 (0,1), upper_witness 26 (0,1) 522 (by decide)⟩
  · exact minimum_of_checked 27 560 cell27_15_0_0
      ⟨rationalCenter 1000 (491,497), upper_witness 27 (491,497) 560 (by decide)⟩
  · exact minimum_of_checked 28 608 cell28_15_0_0
      ⟨rationalCenter 1000 (0,125), upper_witness 28 (0,125) 608 (by decide)⟩
  · exact minimum_of_checked 29 648 cell29_15_0_0
      ⟨rationalCenter 1000 (492,492), upper_witness 29 (492,492) 648 (by decide)⟩
  · exact minimum_of_checked 30 698 cell30_15_0_0
      ⟨rationalCenter 1000 (0,484), upper_witness 30 (0,484) 698 (by decide)⟩
