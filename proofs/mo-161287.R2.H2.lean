import OMAReductions.R_mo_161287_R2

/-!
An integral straight-line drawing realizes the icosahedral graph with
independence number three and no clique of size four. All incidences and
orientation tests are checked over the integers; the separation lemmas
then establish the required statements about real open and closed segments.
-/

namespace Icosahedron161287
open OMA.S_mo_161287 Set

private def neighbors : Array ℕ := #[2466,357,842,1620,3176,2131,62,3841,647,1420,2712,1201]
private def edge (a b : Fin 12) : Bool := (neighbors[a.val]!).testBit b.val
private def G : SimpleGraph (Fin 12) where
  Adj a b := edge a b = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

private instance (a b : Fin 12) : Decidable (G.Adj a b) := inferInstanceAs (Decidable (edge a b = true))

private def xy : Array (ℤ × ℤ) := #[(3,3),(6000,2),(3604,1803),(3303,1502),
  (2703,1802),(3004,3001),(3304,2401),(1202,601),(4800,304),(4202,904),
  (1804,1201),(2402,2100)]
private def x (v : Fin 12) : ℤ := (xy[v.val]!).1
private def y (v : Fin 12) : ℤ := (xy[v.val]!).2
private def det (a b c : Fin 12) : ℤ :=
  (x b-x a)*(y c-y a)-(y b-y a)*(x c-x a)
private def good (a b : ℤ) : Prop := (0 ≤ a ∧ 0 < b) ∨ (0 < a ∧ 0 ≤ b) ∨
  (a ≤ 0 ∧ b < 0) ∨ (a < 0 ∧ b ≤ 0)
private instance (a b : ℤ) : Decidable (good a b) := inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

private theorem separate : ∀ a b : Fin 12, edge a b = true → ∀ c d : Fin 12,
    edge c d = true → s(a,b) ≠ s(c,d) →
    good (det a b c) (det a b d) ∨ good (det c d a) (det c d b) := by
  decide +kernel

private theorem general_position : ∀ a b v : Fin 12, edge a b = true →
    v ≠ a → v ≠ b → det a b v ≠ 0 := by decide +kernel

private theorem x_unique : ∀ a b : Fin 12, x a = x b → a = b := by decide +kernel

private noncomputable def point (v : Fin 12) : Plane :=
  WithLp.toLp 2 ![(x v : ℝ), (y v : ℝ)]
private noncomputable def orient (a b : Fin 12) (z : Plane) : ℝ :=
  ((x b : ℝ)-x a)*(z 1-y a)-((y b : ℝ)-y a)*(z 0-x a)

private theorem on_point (a b c : Fin 12) : orient a b (point c) = det a b c := by
  unfold orient point det
  push_cast
  rfl

private theorem on_segment (a b : Fin 12) (p q : Plane) (t : ℝ) :
    orient a b ((1-t) • p + t • q) = (1-t)*orient a b p + t*orient a b q := by
  unfold orient
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem zero_edge (a b : Fin 12) {z : Plane}
    (h : z ∈ segment ℝ (point a) (point b)) : orient a b z = 0 := by
  rw [segment_eq_image] at h
  obtain ⟨t,_,rfl⟩ := h
  rw [on_segment,on_point,on_point]
  simp [det,mul_comm]

private theorem strict_edge (a b c d : Fin 12) {z : Plane}
    (g : good (det a b c) (det a b d)) (h : z ∈ openSegment ℝ (point c) (point d)) :
    orient a b z ≠ 0 := by
  rw [openSegment_eq_image] at h
  obtain ⟨t,⟨ht,lo⟩,rfl⟩ := h
  rw [on_segment,on_point,on_point]
  have ht' : 0 < 1-t := by linarith
  rcases g with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · exact ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg ht'.le (by exact_mod_cast u))
      (mul_pos ht (by exact_mod_cast v)))
  · exact ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos ht' (by exact_mod_cast u))
      (mul_nonneg ht.le (by exact_mod_cast v)))
  · exact ne_of_lt (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ht'.le (by exact_mod_cast u))
      (mul_neg_of_pos_of_neg ht (by exact_mod_cast v)))
  · exact ne_of_lt (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ht' (by exact_mod_cast u))
      (mul_nonpos_of_nonneg_of_nonpos ht.le (by exact_mod_cast v)))

private theorem drawing : PlaneDrawing G point := by
  refine ⟨?_,?_,?_⟩
  · intro a b h
    apply x_unique
    have e := congrArg (fun z : Plane => z 0) h
    change (x a : ℝ) = (x b : ℝ) at e
    exact_mod_cast e
  · intro a b v adj va vb h
    have e := zero_edge a b h
    rw [on_point] at e
    exact general_position a b v adj va vb (by exact_mod_cast e)
  · intro a b c d ab cd distinct
    rw [Set.disjoint_left]
    intro z hab hcd
    rcases separate a b ab c d cd distinct with f|f
    · exact strict_edge a b c d f hcd (zero_edge a b (openSegment_subset_segment _ _ _ hab))
    · exact strict_edge c d a b f hab (zero_edge c d (openSegment_subset_segment _ _ _ hcd))

private theorem check4 : ∀ a b c d : Fin 12,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ¬ (edge a b && edge a c && edge a d && edge b c && edge b d && edge c d) = true ∧
    (edge a b || edge a c || edge a d || edge b c || edge b d || edge c d) = true := by
  decide +kernel

private theorem no_four {s : Finset (Fin 12)} (card : s.card = 4) :
    ¬G.IsClique (s : Set _) ∧ ¬G.IsIndepSet (s : Set _) := by
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := Finset.card_eq_four.mp card
  have h := check4 a b c d ab ac ad bc bd cd
  simp only [Bool.and_eq_true,Bool.or_eq_true] at h
  have a' : a ∈ ({a,b,c,d} : Finset (Fin 12)) := by simp
  have b' : b ∈ ({a,b,c,d} : Finset (Fin 12)) := by simp
  have c' : c ∈ ({a,b,c,d} : Finset (Fin 12)) := by simp
  have d' : d ∈ ({a,b,c,d} : Finset (Fin 12)) := by simp
  constructor
  · intro cl
    exact h.1 ⟨⟨⟨⟨⟨cl a' b' ab,cl a' c' ac⟩,cl a' d' ad⟩,cl b' c' bc⟩,cl b' d' bd⟩,cl c' d' cd⟩
  · intro ind
    rcases h.2 with ((((v|v)|v)|v)|v)|v
    · exact ind a' b' ab v
    · exact ind a' c' ac v
    · exact ind a' d' ad v
    · exact ind b' c' bc v
    · exact ind b' d' bd v
    · exact ind c' d' cd v

private theorem local_lower : G.indepNum = 3 := by
  apply Nat.le_antisymm
  · obtain ⟨s,hs⟩ := G.exists_isNIndepSet_indepNum
    by_contra! big
    obtain ⟨t,sub,card⟩ := Finset.exists_subset_card_eq (s:=s) (n:=4) (by have := hs.2; omega)
    exact (no_four card).2 (hs.1.mono (by exact_mod_cast sub))
  · have h : G.IsIndepSet (↑({0,2,4} : Finset (Fin 12))) := by
      intro a ha b hb ne
      simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at ha hb
      rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> first | contradiction | decide
    exact (show ({0,2,4} : Finset (Fin 12)).card=3 by decide) ▸ h.card_le_indepNum

end Icosahedron161287

open OMA.S_mo_161287 Icosahedron161287
theorem OMA.solution : OMA.R_mo_161287_R2.H2 := by
  refine ⟨12,G,by decide,fun s hs => (no_four hs.2).1 hs.1,⟨point,drawing⟩,?_⟩
  norm_num [ratio,local_lower]
