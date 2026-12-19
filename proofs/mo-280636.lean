import OMAStatements.S_mo_280636
import Mathlib

-- Problem: mo-280636
-- Upstream: https://mathoverflow.net/questions/280636
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_280636
open OMA.S_mo_280636
open scoped ContDiff

noncomputable def q (x : ℝ) := (x ^ 2 + 2 * x) / 3
noncomputable def r (x : ℝ) := Real.sqrt (3 * x + 1) - 1

lemma smooth {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) : SmoothOnInterval f :=
  ⟨Set.univ, isOpen_univ, Set.subset_univ _, h.contDiffOn⟩

lemma qdiff : ContDiff ℝ ∞ q := by unfold q; fun_prop

lemma dif : IntervalDiffeomorphism q r := by
  refine ⟨smooth qdiff, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨{x | 0 < 3 * x + 1}, isOpen_lt continuous_const (by fun_prop), ?_, ?_⟩
    · intro x hx
      exact show 0 < 3 * x + 1 by linarith [hx.1]
    · exact (ContDiffOn.sqrt (f := fun x : ℝ => 3 * x + 1) (by fun_prop)
        (fun _ hx => ne_of_gt hx)).sub contDiffOn_const
  · intro x hx
    obtain ⟨a,b⟩ := hx
    change 0 ≤ q x ∧ q x ≤ 1
    unfold q
    constructor <;> nlinarith
  · intro x hx
    obtain ⟨a,b⟩ := hx
    have e := Real.sq_sqrt (show 0 ≤ 3*x+1 by linarith)
    change 0 ≤ r x ∧ r x ≤ 1
    unfold r
    constructor <;> nlinarith [Real.sqrt_nonneg (3*x+1)]
  · intro x hx
    unfold r q
    rw [show 3 * ((x ^ 2 + 2*x)/3) + 1 = (x+1)^2 by ring,
      Real.sqrt_sq (by linarith [hx.1] : 0 ≤ x+1)]
    ring
  · intro x hx
    unfold q r
    nlinarith [Real.sq_sqrt (show 0 ≤ 3*x+1 by linarith [hx.1])]

lemma ends (s : Finset ℝ) (h : s.image q = s) (x : ℝ) (hx : x ∈ s) :
    x = 0 ∨ x = 1 := by
  have step (y) (hy : y ∈ s) : q y ∈ s := h ▸ Finset.mem_image_of_mem q hy
  have pos (y) (hy : y ∈ s) : 0 ≤ y := by
    let m := s.min' ⟨y,hy⟩
    have hm : m ∈ s := Finset.min'_mem _ _
    rw [← h, Finset.mem_image] at hm
    obtain ⟨z,hz,he⟩ := hm
    have hz' : m ≤ z := Finset.min'_le _ _ hz
    have hy' : m ≤ y := Finset.min'_le _ _ hy
    unfold q at he
    nlinarith [sq_nonneg z]
  have upper : x ≤ 1 := by
    let m := s.max' ⟨x,hx⟩
    have hm : q m ≤ m := Finset.le_max' _ _ (step m (Finset.max'_mem _ _))
    have hx' : x ≤ m := Finset.le_max' _ _ hx
    unfold q at hm
    nlinarith
  by_cases e : x = 0
  · exact Or.inl e
  right
  let t := s.filter (0 < ·)
  have ht : x ∈ t := Finset.mem_filter.mpr ⟨hx,lt_of_le_of_ne (pos x hx) (Ne.symm e)⟩
  let m := t.min' ⟨x,ht⟩
  have hm : m ∈ t := Finset.min'_mem _ _
  obtain ⟨hs,hp⟩ := Finset.mem_filter.mp hm
  have hq : q m ∈ t := Finset.mem_filter.mpr ⟨step m hs, by unfold q; positivity⟩
  have le : m ≤ q m := Finset.min'_le _ _ hq
  have mx : m ≤ x := Finset.min'_le _ _ ht
  unfold q at le
  nlinarith

lemma coord (w : Coefficients) (hw : w.mapDomain (pairMap q) = w)
    (p : ℝ × ℝ → ℝ) (hp : ∀ a, p (pairMap q a) = q (p a))
    (a) (ha : a ∈ w.support) : p a = 0 ∨ p a = 1 := by
  classical
  have sub : w.support ⊆ w.support.image (pairMap q) := by
    exact (congrArg Finsupp.support hw) ▸ Finsupp.mapDomain_support (s := w) (f := pairMap q)
  have eq := Finset.eq_of_subset_of_card_le sub Finset.card_image_le
  apply ends (w.support.image p) _ _ (Finset.mem_image_of_mem p ha)
  calc
    _ = (w.support.image (pairMap q)).image p := by
      simp only [Finset.image_image, Function.comp_def, hp]
    _ = _ := by rw [← eq]

lemma expand (w : Coefficients) (hw : w.mapDomain (pairMap q) = w) :
    w = Finsupp.single (0,0) (w (0,0)) + Finsupp.single (0,1) (w (0,1)) +
        Finsupp.single (1,0) (w (1,0)) + Finsupp.single (1,1) (w (1,1)) := by
  ext ⟨x,y⟩
  by_cases h : (x,y) ∈ w.support
  · have hx : x = 0 ∨ x = 1 := coord w hw Prod.fst (fun _ => rfl) _ h
    have hy : y = 0 ∨ y = 1 := coord w hw Prod.snd (fun _ => rfl) _ h
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
  · have hz := Finsupp.notMem_support_iff.mp h
    simp only [Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq]
    split_ifs <;> grind

end OMA.Aux_mo_280636

open OMA.S_mo_280636 OMA.Aux_mo_280636
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280636.main) := by
  rintro ⟨d⟩
  have hi := smooth (f := id) contDiff_id
  have inv : (d.left id).mapDomain (pairMap q) = d.left id :=
    (d.natural id q hi qdiff).1.symm.trans (d.reparametrize id q r hi dif).1
  let f : ℝ → ℝ := fun x => 1 - x
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have df : IntervalDiffeomorphism f f := by
    refine ⟨smooth hf, smooth hf, ?_, ?_, ?_, ?_⟩
    all_goals intro x hx; obtain ⟨a,b⟩ := hx; simp [f, UnitInterval] <;> constructor <;> linarith
  have sym : (d.left id).mapDomain (pairMap f) = d.left id :=
    (d.natural id f hi hf).1.symm.trans (d.reparametrize id f f hi df).1
  have inj : Function.Injective (pairMap f) := by
    rintro ⟨x,y⟩ ⟨z,t⟩
    simp [pairMap,f]
  have off := Finsupp.mapDomain_apply inj (d.left id) (0,1)
  rw [sym] at off
  simp [pairMap,f] at off
  have row := d.rowSum id hi
  have col := congrArg (Finsupp.mapDomain Prod.snd) (d.boundary id hi)
  rw [Finsupp.mapDomain_add, d.colSum id hi, add_zero] at col
  rw [expand _ inv] at row col
  have a := DFunLike.congr_fun row 0
  have b := DFunLike.congr_fun col 0
  simp [Finsupp.mapDomain_add, diagonalPoint] at a b
  rw [off, a] at b
  exact zero_ne_one b
