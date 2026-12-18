import OMAReductions.R_Mathoverflow34145_rectangles_pack_unit_square_R1
import Mathlib

/-!
Compactness transfer. A configuration is determined by the starting points and rotations of its
rectangles. Restricting starting points to a compact box, the parameter space is compact
(Tychonoff), the packing conditions on the first N rectangles are closed (containment is checked
pointwise; a point lies in the interior of a rectangle iff its preimage under the affine
homeomorphism onto the rectangle lies in the open unit square, an open condition), and these sets
decrease in N, so their intersection is nonempty.
-/

namespace MO34145W
open Mathoverflow34145 Set Topology

abbrev Par := ℕ → (ℝ × ℝ) × Real.Angle

noncomputable def cfg (s : Par) : Configuration where
  rect n := ⟨1 / ((n : ℝ) + 1), 1 / ((n : ℝ) + 2), (s n).1, (s n).2⟩
  rect_width _ := rfl
  rect_height _ := rfl

/-- The map sending the unit square onto a rectangle. -/
noncomputable def gmap (w h : ℝ) (st : ℝ × ℝ) (θ : Real.Angle) (p : ℝ × ℝ) : ℝ × ℝ :=
  rigidMotion st θ (scale w h p)

noncomputable def ginv (w h : ℝ) (st : ℝ × ℝ) (θ : Real.Angle) (x : ℝ × ℝ) : ℝ × ℝ :=
  (((x.1 - st.1) * θ.cos + (x.2 - st.2) * θ.sin) / w,
    (-(x.1 - st.1) * θ.sin + (x.2 - st.2) * θ.cos) / h)

noncomputable def G (w h : ℝ) (hw : w ≠ 0) (hh : h ≠ 0) (st : ℝ × ℝ) (θ : Real.Angle) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := gmap w h st θ
  invFun := ginv w h st θ
  left_inv p := by
    have hcs := Real.Angle.cos_sq_add_sin_sq θ
    simp only [gmap, ginv, rigidMotion, scale]
    ext
    · field_simp; linear_combination p.1 * w * hcs
    · field_simp; linear_combination p.2 * h * hcs
  right_inv x := by
    have hcs := Real.Angle.cos_sq_add_sin_sq θ
    simp only [gmap, ginv, rigidMotion, scale]
    ext
    · field_simp; linear_combination (x.1 - st.1) * hcs
    · field_simp; linear_combination (x.2 - st.2) * hcs
  continuous_toFun := by
    unfold gmap rigidMotion scale; fun_prop
  continuous_invFun := by
    unfold ginv; fun_prop

lemma unitSquare_eq : unitSquare = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  ext p
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b⟩, ⟨c, d⟩⟩, fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => ⟨a, b, c, d⟩⟩

lemma toSet_eq (r : Rectangle) : r.toSet = gmap r.width r.height r.start r.rotation '' unitSquare := by
  unfold Rectangle.toSet gmap
  rw [Set.image_image]

lemma mem_interior_iff (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (st : ℝ × ℝ) (θ : Real.Angle)
    (x : ℝ × ℝ) : x ∈ interior (gmap w h st θ '' unitSquare) ↔
      ginv w h st θ x ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  have e : gmap w h st θ '' unitSquare = G w h hw.ne' hh.ne' st θ '' unitSquare := rfl
  rw [e, ← Homeomorph.image_interior, unitSquare_eq, interior_prod_eq, interior_Icc,
    Homeomorph.image_eq_preimage_symm]
  rfl

lemma cont_par (n : ℕ) : Continuous fun s : Par => (s n).1 := by fun_prop
lemma cont_ang (n : ℕ) : Continuous fun s : Par => (s n).2 := by fun_prop

lemma closed_sub (n : ℕ) : IsClosed {s : Par | ((cfg s).rect n).toSet ⊆ unitSquare} := by
  have e : {s : Par | ((cfg s).rect n).toSet ⊆ unitSquare} =
      ⋂ p ∈ unitSquare, (fun s : Par => gmap (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 2))
        (s n).1 (s n).2 p) ⁻¹' unitSquare := by
    ext s
    simp only [mem_setOf_eq, toSet_eq, Set.image_subset_iff, mem_iInter, mem_preimage]
    rfl
  rw [e]
  have hU : IsClosed unitSquare := by
    rw [unitSquare_eq]; exact isClosed_Icc.prod isClosed_Icc
  refine isClosed_biInter fun p _ => hU.preimage ?_
  have h1 := cont_par n
  have h2 := (Real.Angle.continuous_cos.comp (cont_ang n))
  have h3 := (Real.Angle.continuous_sin.comp (cont_ang n))
  unfold gmap rigidMotion scale
  exact ((h1.fst.add (continuous_const.mul h2)).sub (continuous_const.mul h3)).prodMk
    ((h1.snd.add (continuous_const.mul h3)).add (continuous_const.mul h2))

lemma ginv_cont (w h : ℝ) (x : ℝ × ℝ) (n : ℕ) :
    Continuous fun s : Par => ginv w h (s n).1 (s n).2 x := by
  have h1 := cont_par n
  have h2 := (Real.Angle.continuous_cos.comp (cont_ang n))
  have h3 := (Real.Angle.continuous_sin.comp (cont_ang n))
  unfold ginv
  exact (((continuous_const.sub h1.fst).mul h2).add ((continuous_const.sub h1.snd).mul h3)
    |>.div_const _).prodMk
    ((((continuous_const.sub h1.fst).neg.mul h3).add ((continuous_const.sub h1.snd).mul h2))
    |>.div_const _)

lemma closed_disj (m n : ℕ) : IsClosed {s : Par |
    interior ((cfg s).rect m).toSet ∩ interior ((cfg s).rect n).toSet = ∅} := by
  rw [← isOpen_compl_iff]
  have e : {s : Par | interior ((cfg s).rect m).toSet ∩ interior ((cfg s).rect n).toSet = ∅}ᶜ =
      ⋃ x : ℝ × ℝ, ((fun s : Par => ginv (1 / ((m : ℝ) + 1)) (1 / ((m : ℝ) + 2)) (s m).1 (s m).2 x)
        ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) ∩
        ((fun s : Par => ginv (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 2)) (s n).1 (s n).2 x)
        ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) := by
    ext s
    simp only [mem_compl_iff, mem_setOf_eq, ← Set.nonempty_iff_ne_empty, mem_iUnion,
      mem_inter_iff, mem_preimage, toSet_eq]
    constructor
    · rintro ⟨x, hx1, hx2⟩
      refine ⟨x, ?_, ?_⟩
      · exact (mem_interior_iff (1 / ((m : ℝ) + 1)) (1 / ((m : ℝ) + 2)) (by positivity)
          (by positivity) _ _ x).mp hx1
      · exact (mem_interior_iff (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 2)) (by positivity)
          (by positivity) _ _ x).mp hx2
    · rintro ⟨x, hx1, hx2⟩
      exact ⟨x, (mem_interior_iff (1 / ((m : ℝ) + 1)) (1 / ((m : ℝ) + 2)) (by positivity)
          (by positivity) _ _ x).mpr hx1,
        (mem_interior_iff (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 2)) (by positivity)
          (by positivity) _ _ x).mpr hx2⟩
  rw [e]
  have hO : IsOpen (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := isOpen_Ioo.prod isOpen_Ioo
  exact isOpen_iUnion fun x => (hO.preimage (ginv_cont _ _ x m)).inter
    (hO.preimage (ginv_cont _ _ x n))

def C : ℕ → Set ((ℝ × ℝ) × Real.Angle) :=
  fun _ => (Icc (-1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 2) ×ˢ univ

def T (N : ℕ) : Set Par :=
  Set.pi univ C ∩ ({s | ∀ n < N, ((cfg s).rect n).toSet ⊆ unitSquare} ∩
    {s | ∀ m n, m < N → n < N → m ≠ n →
      interior ((cfg s).rect m).toSet ∩ interior ((cfg s).rect n).toSet = ∅})

lemma T_closed (N : ℕ) : IsClosed (T N) := by
  refine IsClosed.inter (isClosed_set_pi fun n _ =>
    ((isClosed_Icc.prod isClosed_Icc).prod isClosed_univ)) (IsClosed.inter ?_ ?_)
  · have e : {s : Par | ∀ n < N, ((cfg s).rect n).toSet ⊆ unitSquare} =
        ⋂ n ∈ {n | n < N}, {s : Par | ((cfg s).rect n).toSet ⊆ unitSquare} := by
      ext s; simp
    rw [e]; exact isClosed_biInter fun n _ => closed_sub n
  · have e : {s : Par | ∀ m n, m < N → n < N → m ≠ n →
        interior ((cfg s).rect m).toSet ∩ interior ((cfg s).rect n).toSet = ∅} =
        ⋂ m ∈ {m | m < N}, ⋂ n ∈ {n | n < N ∧ m ≠ n}, {s : Par |
          interior ((cfg s).rect m).toSet ∩ interior ((cfg s).rect n).toSet = ∅} := by
      ext s
      simp only [mem_setOf_eq, mem_iInter]
      exact ⟨fun H m hm n hn => H m n hm hn.1 hn.2, fun H m n hm hn hmn => H m hm n ⟨hn, hmn⟩⟩
    rw [e]
    exact isClosed_biInter fun m _ => isClosed_biInter fun n _ => closed_disj m n

lemma rect_toSet (c : Configuration) (n : ℕ) :
    (c.rect n).toSet = gmap (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 2)) (c.rect n).start
      (c.rect n).rotation '' unitSquare := by
  rw [toSet_eq, c.rect_width, c.rect_height]

lemma T_nonempty (N : ℕ) (c : Configuration)
    (h1 : ∀ n : ℕ, n < N → (c.rect n).toSet ⊆ unitSquare)
    (h2 : ∀ m n : ℕ, m < N → n < N → m ≠ n →
      interior (c.rect m).toSet ∩ interior (c.rect n).toSet = ∅) : (T N).Nonempty := by
  classical
  let s : Par := fun n => if n < N then ((c.rect n).start, (c.rect n).rotation) else ((0, 0), 0)
  have hs : ∀ n < N, ((cfg s).rect n).toSet = (c.rect n).toSet := by
    intro n hn
    rw [rect_toSet c n, toSet_eq]
    simp only [cfg, s, if_pos hn]
  refine ⟨s, ?_, ?_, ?_⟩
  · intro n _
    simp only [C, s]
    split_ifs with hn
    · have hmem : (c.rect n).start ∈ unitSquare := by
        apply h1 n hn
        rw [rect_toSet]
        refine ⟨(0, 0), ?_, ?_⟩
        · simp [unitSquare]
        · simp [gmap, rigidMotion, scale]
      simp only [unitSquare, mem_setOf_eq] at hmem
      simp only [mem_prod, mem_Icc, mem_univ, and_true]
      refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · simp only [mem_prod, mem_Icc, mem_univ, and_true]
      norm_num
  · intro n hn
    rw [hs n hn]; exact h1 n hn
  · intro m n hm hn hmn
    rw [hs m hm, hs n hn]; exact h2 m n hm hn hmn

theorem transfer
    (h : ∀ N : ℕ, ∃ c : Configuration,
      (∀ n : ℕ, n < N → (c.rect n).toSet ⊆ unitSquare) ∧
      ∀ m n : ℕ, m < N → n < N → m ≠ n →
        interior (c.rect m).toSet ∩ interior (c.rect n).toSet = ∅) :
    ∃ c : Configuration, (∀ n, (c.rect n).toSet ⊆ unitSquare) ∧ c.IsPacking := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2 * Real.pi)))
  have hK : IsCompact (Set.pi univ C) :=
    isCompact_univ_pi fun n => (isCompact_Icc.prod isCompact_Icc).prod isCompact_univ
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    (fun N s hs => ⟨hs.1, fun n hn => hs.2.1 n (by omega),
      fun m n hm hn hmn => hs.2.2 m n (by omega) (by omega) hmn⟩)
    (fun N => by
      obtain ⟨c, h1, h2⟩ := h N
      exact T_nonempty N c h1 h2)
    (hK.of_isClosed_subset (T_closed 0) inter_subset_left) T_closed
  rw [mem_iInter] at hs
  refine ⟨cfg s, fun n => (hs (n + 1)).2.1 n (by omega), fun m n hmn => ?_⟩
  exact (hs (max m n + 1)).2.2 m n (by omega) (by omega) hmn

end MO34145W

theorem OMA.solution : OMA.R_Mathoverflow34145_rectangles_pack_unit_square_R1.H2 :=
  MO34145W.transfer
