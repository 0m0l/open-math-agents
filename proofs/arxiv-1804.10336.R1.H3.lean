import OMAReductions.R_arxiv_1804_10336_R1

namespace ScratchH3
open OMA.S_arxiv_1804_10336
open scoped Classical

structure BookArc {n : ℕ} (G : SimpleGraph (Fin n)) where
  m : ℕ
  ord : Fin n ↪ ℤ
  ix : DrawingEdge G ↪ Fin m
  b : Fin m → ℤ × ℤ
  page : Fin m → Bool
  hb : ∀ e, b (ix e) = (min (ord e.val.1) (ord e.val.2),
    max (ord e.val.1) (ord e.val.2))
  hbne : ∀ i j, i < j → b i ≠ b j

namespace BookArc
variable {n : ℕ} {G : SimpleGraph (Fin n)}

lemma b_injective (A : BookArc G) : Function.Injective A.b := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact A.hbne i j h hij
  · exact A.hbne j i h hij.symm

noncomputable def aE (A : BookArc G) (e : DrawingEdge G) : ℤ :=
  (A.b (A.ix e)).1

noncomputable def bE (A : BookArc G) (e : DrawingEdge G) : ℤ :=
  (A.b (A.ix e)).2

noncomputable def sgnE (A : BookArc G) (e : DrawingEdge G) : ℝ :=
  if A.page (A.ix e) then 1 else -1

noncomputable def xE (A : BookArc G) (e : DrawingEdge G) (t : unitInterval) : ℝ :=
  (A.ord e.val.1 : ℝ) +
    ((A.ord e.val.2 : ℝ) - (A.ord e.val.1 : ℝ)) * (t : ℝ)

noncomputable def arcF (A : BookArc G) (e : DrawingEdge G)
    (t : unitInterval) : ℝ × ℝ :=
  (A.xE e t, A.sgnE e * ((A.xE e t - (A.aE e : ℝ)) *
    ((A.bE e : ℝ) - A.xE e t)))

lemma aE_eq_min (A : BookArc G) (e : DrawingEdge G) :
    A.aE e = min (A.ord e.val.1) (A.ord e.val.2) := by
  simpa [aE] using congrArg Prod.fst (A.hb e)

lemma bE_eq_max (A : BookArc G) (e : DrawingEdge G) :
    A.bE e = max (A.ord e.val.1) (A.ord e.val.2) := by
  simpa [bE] using congrArg Prod.snd (A.hb e)

lemma ord_endpoint_ne (A : BookArc G) (e : DrawingEdge G) :
    A.ord e.val.1 ≠ A.ord e.val.2 := by
  intro h
  have hval : e.val.1 = e.val.2 := A.ord.injective h
  exact (ne_of_lt e.property.1) hval

lemma aE_lt_bE (A : BookArc G) (e : DrawingEdge G) : A.aE e < A.bE e := by
  rw [A.aE_eq_min e, A.bE_eq_max e]
  rcases lt_or_gt_of_ne (A.ord_endpoint_ne e) with h | h
  · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
    exact h
  · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
    exact h

lemma aE_lt_xE_lt_bE (A : BookArc G) (e : DrawingEdge G) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    (A.aE e : ℝ) < A.xE e t ∧ A.xE e t < (A.bE e : ℝ) := by
  have ht0 : (0 : ℝ) < (t : ℝ) := unitInterval.coe_pos.mpr ht.1
  have ht1 : (t : ℝ) < 1 := unitInterval.coe_lt_one.mpr ht.2
  rw [A.aE_eq_min e, A.bE_eq_max e]
  rcases lt_or_gt_of_ne (A.ord_endpoint_ne e) with h | h
  · have hR : (A.ord e.val.1 : ℝ) < (A.ord e.val.2 : ℝ) := by exact_mod_cast h
    rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
    unfold xE
    constructor <;> nlinarith
  · have hR : (A.ord e.val.2 : ℝ) < (A.ord e.val.1 : ℝ) := by exact_mod_cast h
    rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
    unfold xE
    constructor <;> nlinarith

lemma sgnE_ne_zero (A : BookArc G) (e : DrawingEdge G) : A.sgnE e ≠ 0 := by
  unfold sgnE
  split_ifs <;> norm_num

lemma arcF_continuous (A : BookArc G) (e : DrawingEdge G) :
    Continuous (A.arcF e) := by
  unfold arcF xE
  fun_prop

lemma arcF_source (A : BookArc G) (e : DrawingEdge G) :
    A.arcF e 0 = ((A.ord e.val.1 : ℝ), 0) := by
  unfold arcF xE
  have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
  rw [h0]
  have hx : (A.ord e.val.1 : ℝ) +
      ((A.ord e.val.2 : ℝ) - (A.ord e.val.1 : ℝ)) * 0 =
      (A.ord e.val.1 : ℝ) := by ring
  have ha : A.aE e = A.ord e.val.1 ∨ A.bE e = A.ord e.val.1 := by
    rcases le_total (A.ord e.val.1) (A.ord e.val.2) with h | h
    · left; rw [A.aE_eq_min e, min_eq_left h]
    · right; rw [A.bE_eq_max e, max_eq_left h]
  have hy : A.sgnE e * (((A.ord e.val.1 : ℝ) - (A.aE e : ℝ)) *
      ((A.bE e : ℝ) - (A.ord e.val.1 : ℝ))) = 0 := by
    rcases ha with h | h <;> rw [h] <;> simp
  simp only [Prod.mk.injEq]
  exact ⟨hx, by simpa [hx] using hy⟩

lemma arcF_target (A : BookArc G) (e : DrawingEdge G) :
    A.arcF e 1 = ((A.ord e.val.2 : ℝ), 0) := by
  unfold arcF xE
  have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  rw [h1]
  have hx : (A.ord e.val.1 : ℝ) +
      ((A.ord e.val.2 : ℝ) - (A.ord e.val.1 : ℝ)) * 1 =
      (A.ord e.val.2 : ℝ) := by ring
  have ha : A.aE e = A.ord e.val.2 ∨ A.bE e = A.ord e.val.2 := by
    rcases le_total (A.ord e.val.1) (A.ord e.val.2) with h | h
    · right; rw [A.bE_eq_max e, max_eq_right h]
    · left; rw [A.aE_eq_min e, min_eq_right h]
  have hy : A.sgnE e * (((A.ord e.val.2 : ℝ) - (A.aE e : ℝ)) *
      ((A.bE e : ℝ) - (A.ord e.val.2 : ℝ))) = 0 := by
    rcases ha with h | h <;> rw [h] <;> simp
  simp only [Prod.mk.injEq]
  exact ⟨hx, by simpa [hx] using hy⟩

noncomputable def pos (A : BookArc G) (v : Fin n) : ℝ × ℝ :=
  ((A.ord v : ℝ), (0 : ℝ))

noncomputable def posEmb (A : BookArc G) : Fin n ↪ ℝ × ℝ :=
  ⟨A.pos, by
    intro u v h
    have h1 : (A.ord u : ℝ) = (A.ord v : ℝ) := congrArg Prod.fst h
    have h2 : A.ord u = A.ord v := by exact_mod_cast h1
    exact A.ord.injective h2⟩

noncomputable def arc (A : BookArc G) (e : DrawingEdge G) :
    Path (A.posEmb e.val.1) (A.posEmb e.val.2) where
  toFun := A.arcF e
  continuous_toFun := A.arcF_continuous e
  source' := by
    rw [A.arcF_source e]
    rfl
  target' := by
    rw [A.arcF_target e]
    rfl

lemma arc_apply (A : BookArc G) (e : DrawingEdge G) (t : unitInterval) :
    A.arc e t = A.arcF e t := rfl

lemma arc_fst (A : BookArc G) (e : DrawingEdge G) (t : unitInterval) :
    (A.arc e t).1 = A.xE e t := rfl

lemma arc_snd (A : BookArc G) (e : DrawingEdge G) (t : unitInterval) :
    (A.arc e t).2 = A.sgnE e *
      ((A.xE e t - (A.aE e : ℝ)) * ((A.bE e : ℝ) - A.xE e t)) := rfl

lemma arc_y_ne_zero (A : BookArc G) (e : DrawingEdge G) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    A.sgnE e * ((A.xE e t - (A.aE e : ℝ)) *
      ((A.bE e : ℝ) - A.xE e t)) ≠ 0 := by
  have h := A.aE_lt_xE_lt_bE e ht
  have h1 : A.xE e t - (A.aE e : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt h.1)
  have h2 : (A.bE e : ℝ) - A.xE e t ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt h.2)
  exact mul_ne_zero (A.sgnE_ne_zero e) (mul_ne_zero h1 h2)

lemma arc_avoids (A : BookArc G) (e : DrawingEdge G) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) (v : Fin n) :
    A.arc e t ≠ A.posEmb v := by
  intro h
  have hy := A.arc_y_ne_zero e ht
  have h2 : (A.arc e t).2 = 0 := by rw [h]; rfl
  rw [A.arc_snd] at h2
  exact hy h2

lemma arc_injective (A : BookArc G) (e : DrawingEdge G) :
    Function.Injective (A.arc e) := by
  intro t1 t2 h
  have hx : A.xE e t1 = A.xE e t2 := by
    have := congrArg Prod.fst h
    simpa [A.arc_fst] using this
  have hne : (A.ord e.val.2 : ℝ) - (A.ord e.val.1 : ℝ) ≠ 0 := by
    intro hs
    have hreal : (A.ord e.val.2 : ℝ) = (A.ord e.val.1 : ℝ) := by linarith
    have hint : A.ord e.val.2 = A.ord e.val.1 := by exact_mod_cast hreal
    exact A.ord_endpoint_ne e hint.symm
  have hmul : ((A.ord e.val.2 : ℝ) - (A.ord e.val.1 : ℝ)) * (t1 : ℝ)
      = ((A.ord e.val.2 : ℝ) - (A.ord e.val.1 : ℝ)) * (t2 : ℝ) := by
    unfold xE at hx
    exact add_left_cancel hx
  exact Subtype.ext (mul_left_cancel₀ hne hmul)

lemma xE_eq_of_arc_eq (A : BookArc G) (e f : DrawingEdge G) {t u : unitInterval}
    (heq : A.arc e t = A.arc f u) : A.xE e t = A.xE f u := by
  have h := congrArg Prod.fst heq
  simpa [A.arc_fst] using h

lemma sgnE_eq_of_arc_eq (A : BookArc G) (e f : DrawingEdge G) {t u : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) (hu : u ∈ Set.Ioo (0 : unitInterval) 1)
    (heq : A.arc e t = A.arc f u) : A.sgnE e = A.sgnE f := by
  have hy : A.sgnE e * ((A.xE e t - (A.aE e : ℝ)) * ((A.bE e : ℝ) - A.xE e t))
      = A.sgnE f * ((A.xE f u - (A.aE f : ℝ)) * ((A.bE f : ℝ) - A.xE f u)) := by
    have h := congrArg Prod.snd heq
    simpa [A.arc_snd] using h
  have hPe : 0 < (A.xE e t - (A.aE e : ℝ)) * ((A.bE e : ℝ) - A.xE e t) := by
    have h := A.aE_lt_xE_lt_bE e ht
    exact mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)
  have hPf : 0 < (A.xE f u - (A.aE f : ℝ)) * ((A.bE f : ℝ) - A.xE f u) := by
    have h := A.aE_lt_xE_lt_bE f hu
    exact mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)
  have hse : A.sgnE e = 1 ∨ A.sgnE e = -1 := by
    unfold sgnE
    split_ifs <;> simp
  have hsf : A.sgnE f = 1 ∨ A.sgnE f = -1 := by
    unfold sgnE
    split_ifs <;> simp
  rcases hse with h1 | h1 <;> rcases hsf with h2 | h2
  · rw [h1, h2]
  · rw [h1, h2] at hy
    nlinarith
  · rw [h1, h2] at hy
    nlinarith
  · rw [h1, h2]

lemma page_eq_of_arc_eq (A : BookArc G) (e f : DrawingEdge G) {t u : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) (hu : u ∈ Set.Ioo (0 : unitInterval) 1)
    (heq : A.arc e t = A.arc f u) : A.page (A.ix e) = A.page (A.ix f) := by
  have hs := A.sgnE_eq_of_arc_eq e f ht hu heq
  unfold sgnE at hs
  cases hE : A.page (A.ix e) <;> cases hF : A.page (A.ix f)
  · rfl
  · simp [hE, hF] at hs
    norm_num at hs
  · simp [hE, hF] at hs
    norm_num at hs
  · rfl

lemma product_eq_of_arc_eq (A : BookArc G) (e f : DrawingEdge G) {t u : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) (hu : u ∈ Set.Ioo (0 : unitInterval) 1)
    (heq : A.arc e t = A.arc f u) :
    (A.xE e t - (A.aE e : ℝ)) * ((A.bE e : ℝ) - A.xE e t) =
    (A.xE f u - (A.aE f : ℝ)) * ((A.bE f : ℝ) - A.xE f u) := by
  have hy : A.sgnE e * ((A.xE e t - (A.aE e : ℝ)) * ((A.bE e : ℝ) - A.xE e t))
      = A.sgnE f * ((A.xE f u - (A.aE f : ℝ)) * ((A.bE f : ℝ) - A.xE f u)) := by
    have h := congrArg Prod.snd heq
    simpa [A.arc_snd] using h
  have hs := A.sgnE_eq_of_arc_eq e f ht hu heq
  rw [← hs] at hy
  exact mul_left_cancel₀ (A.sgnE_ne_zero e) hy

lemma alt_of_eq_prod {a b c d x : ℝ}
    (hab : a < x ∧ x < b) (hcd : c < x ∧ x < d)
    (hprod : (x - a) * (b - x) = (x - c) * (d - x))
    (hne : (a, b) ≠ (c, d)) :
    (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) := by
  rcases lt_trichotomy a c with hac | hac | hca
  · left
    have hcxb : c < b := by linarith [hab.2, hcd.1]
    refine ⟨hac, hcxb, ?_⟩
    rcases lt_trichotomy b d with hbd | hbd | hdb
    · exact hbd
    · have hxd : 0 < d - x := by linarith [hcd.2]
      have hcancel : x - a = x - c := by
        apply mul_right_cancel₀ (ne_of_gt hxd)
        rw [hbd] at hprod
        exact hprod
      linarith
    · have hdiff : (x - a) * (b - x) - (x - c) * (d - x)
          = (c - a) * (b - x) + (x - c) * (b - d) := by ring
      have h1 : 0 < (c - a) * (b - x) := mul_pos (by linarith) (by linarith [hab.2])
      have h2 : 0 < (x - c) * (b - d) := mul_pos (by linarith [hcd.1]) (by linarith)
      nlinarith
  · exfalso
    have hxa : 0 < x - a := by linarith [hab.1]
    have hcancel : b - x = d - x := by
      apply mul_left_cancel₀ (ne_of_gt hxa)
      rw [← hac] at hprod
      exact hprod
    exact hne (by
      apply Prod.ext
      · exact hac
      · linarith)
  · right
    have haxd : a < d := by linarith [hab.1, hcd.2]
    refine ⟨hca, haxd, ?_⟩
    rcases lt_trichotomy d b with hdb | hdb | hbd
    · exact hdb
    · have hxb : 0 < b - x := by linarith [hab.2]
      have hcancel : x - a = x - c := by
        have hp := hprod
        rw [hdb] at hp
        apply mul_right_cancel₀ (ne_of_gt hxb)
        exact hp
      linarith
    · have hdiff : (x - c) * (d - x) - (x - a) * (b - x)
          = (a - c) * (d - x) + (x - a) * (d - b) := by ring
      have h1 : 0 < (a - c) * (d - x) := mul_pos (by linarith) (by linarith [hcd.2])
      have h2 : 0 < (x - a) * (d - b) := mul_pos (by linarith [hab.1]) (by linarith)
      nlinarith

lemma alternates_of_arc_eq (A : BookArc G) (e f : DrawingEdge G) (hef : e ≠ f)
    {t u : unitInterval} (ht : t ∈ Set.Ioo (0 : unitInterval) 1)
    (hu : u ∈ Set.Ioo (0 : unitInterval) 1) (heq : A.arc e t = A.arc f u) :
    ((A.aE e : ℝ) < (A.aE f : ℝ) ∧ (A.aE f : ℝ) < (A.bE e : ℝ) ∧
      (A.bE e : ℝ) < (A.bE f : ℝ)) ∨
    ((A.aE f : ℝ) < (A.aE e : ℝ) ∧ (A.aE e : ℝ) < (A.bE f : ℝ) ∧
      (A.bE f : ℝ) < (A.bE e : ℝ)) := by
  have hx := A.xE_eq_of_arc_eq e f heq
  have hprod := A.product_eq_of_arc_eq e f ht hu heq
  have hprod' : (A.xE e t - (A.aE e : ℝ)) * ((A.bE e : ℝ) - A.xE e t) =
      (A.xE e t - (A.aE f : ℝ)) * ((A.bE f : ℝ) - A.xE e t) := by
    rw [← hx] at hprod
    exact hprod
  have hne : ((A.aE e : ℝ), (A.bE e : ℝ)) ≠ ((A.aE f : ℝ), (A.bE f : ℝ)) := by
    intro h
    have h1 : (A.aE e : ℝ) = (A.aE f : ℝ) :=
      congrArg Prod.fst h
    have h2 : (A.bE e : ℝ) = (A.bE f : ℝ) :=
      congrArg Prod.snd h
    have ha : A.aE e = A.aE f := by exact_mod_cast h1
    have hb : A.bE e = A.bE f := by exact_mod_cast h2
    have hbval : A.b (A.ix e) = A.b (A.ix f) := Prod.ext ha hb
    have hix : A.ix e = A.ix f := A.b_injective hbval
    exact hef (A.ix.injective hix)
  have hab := A.aE_lt_xE_lt_bE e ht
  have hcd : (A.aE f : ℝ) < A.xE e t ∧ A.xE e t < (A.bE f : ℝ) := by
    have h := A.aE_lt_xE_lt_bE f hu
    rw [← hx] at h
    exact h
  exact alt_of_eq_prod hab hcd hprod' hne

lemma alternates_den_ne_zero {a b c d : ℝ}
    (h : (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)) :
    a + b - c - d ≠ 0 := by
  intro hs
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> linarith

noncomputable def crossX (A : BookArc G) (i j : Fin A.m) : ℝ :=
  (((A.b i).1 : ℝ) * ((A.b i).2 : ℝ) - ((A.b j).1 : ℝ) * ((A.b j).2 : ℝ)) /
  (((A.b i).1 : ℝ) + ((A.b i).2 : ℝ) - ((A.b j).1 : ℝ) - ((A.b j).2 : ℝ))

noncomputable def crossY (A : BookArc G) (i j : Fin A.m) : ℝ :=
  (if A.page i then (1 : ℝ) else -1) *
    ((A.crossX i j - ((A.b i).1 : ℝ)) * (((A.b i).2 : ℝ) - A.crossX i j))

noncomputable def crossPt (A : BookArc G) (i j : Fin A.m) :
    Set (DrawingEdge G) × (ℝ × ℝ) :=
  (({g : DrawingEdge G | A.ix g = i ∨ A.ix g = j}),
    (A.crossX i j, A.crossY i j))

lemma crossX_swap (A : BookArc G) (i j : Fin A.m) :
    A.crossX i j = A.crossX j i := by
  unfold crossX
  have key : ∀ (a b c d : ℝ),
      (a * b - c * d) / (a + b - c - d) =
      (c * d - a * b) / (c + d - a - b) := by
    intro a b c d
    by_cases h : a + b - c - d = 0
    · have h2 : c + d - a - b = 0 := by linarith
      simp [h, h2]
    · have h2 : c + d - a - b ≠ 0 := by intro hh; apply h; linarith
      field_simp [h, h2]
      ring
  exact key _ _ _ _

lemma cross_point_eq (A : BookArc G) (e f : DrawingEdge G) (hef : e ≠ f)
    {t u : unitInterval} (ht : t ∈ Set.Ioo (0 : unitInterval) 1)
    (hu : u ∈ Set.Ioo (0 : unitInterval) 1) (heq : A.arc e t = A.arc f u) :
    A.arc e t = (A.crossX (A.ix e) (A.ix f), A.crossY (A.ix e) (A.ix f)) := by
  have hx := A.xE_eq_of_arc_eq e f heq
  have hprod := A.product_eq_of_arc_eq e f ht hu heq
  have halt := A.alternates_of_arc_eq e f hef ht hu heq
  have hdenR : (A.aE e : ℝ) + (A.bE e : ℝ) - (A.aE f : ℝ) - (A.bE f : ℝ) ≠ 0 :=
    alternates_den_ne_zero halt
  have hprod' : (A.xE e t - (A.aE e : ℝ)) * ((A.bE e : ℝ) - A.xE e t) =
      (A.xE e t - (A.aE f : ℝ)) * ((A.bE f : ℝ) - A.xE e t) := by
    rw [← hx] at hprod
    exact hprod
  have hxEq : A.xE e t * ((A.aE e : ℝ) + (A.bE e : ℝ) -
      (A.aE f : ℝ) - (A.bE f : ℝ)) =
      (A.aE e : ℝ) * (A.bE e : ℝ) - (A.aE f : ℝ) * (A.bE f : ℝ) := by
    have hdiff : (A.xE e t - (A.aE e : ℝ)) * ((A.bE e : ℝ) - A.xE e t) -
        (A.xE e t - (A.aE f : ℝ)) * ((A.bE f : ℝ) - A.xE e t) =
        A.xE e t * ((A.aE e : ℝ) + (A.bE e : ℝ) -
          (A.aE f : ℝ) - (A.bE f : ℝ)) -
        ((A.aE e : ℝ) * (A.bE e : ℝ) - (A.aE f : ℝ) * (A.bE f : ℝ)) := by ring
    have hzero : (A.xE e t - (A.aE e : ℝ)) * ((A.bE e : ℝ) - A.xE e t) -
        (A.xE e t - (A.aE f : ℝ)) * ((A.bE f : ℝ) - A.xE e t) = 0 := by
      rw [hprod']
      ring
    linarith
  have hxcross : A.xE e t = A.crossX (A.ix e) (A.ix f) := by
    unfold crossX
    simp only [aE, bE] at hxEq hdenR ⊢
    rw [eq_div_iff hdenR]
    exact hxEq
  apply Prod.ext
  · simpa [A.arc_fst] using hxcross
  · rw [A.arc_snd]
    unfold crossY sgnE
    rw [← hxcross]
    simp only [aE, bE]

lemma crossY_swap_of_eq (A : BookArc G) {i j : Fin A.m}
    (hpage : A.page i = A.page j) {x : ℝ} (hx : x = A.crossX i j)
    (hprod : (x - ((A.b i).1 : ℝ)) * (((A.b i).2 : ℝ) - x) =
      (x - ((A.b j).1 : ℝ)) * (((A.b j).2 : ℝ) - x)) :
    A.crossY i j = A.crossY j i := by
  unfold crossY
  rw [← A.crossX_swap i j]
  rw [← hpage]
  rw [← hx]
  rw [hprod]

lemma crossPt_swap (A : BookArc G) {i j : Fin A.m}
    (hpage : A.page i = A.page j) {x : ℝ} (hx : x = A.crossX i j)
    (hprod : (x - ((A.b i).1 : ℝ)) * (((A.b i).2 : ℝ) - x) =
      (x - ((A.b j).1 : ℝ)) * (((A.b j).2 : ℝ) - x)) :
    A.crossPt i j = A.crossPt j i := by
  apply Prod.ext
  · ext g
    simp only [crossPt, Set.mem_setOf_eq]
    exact or_comm
  · apply Prod.ext
    · exact A.crossX_swap i j
    · exact A.crossY_swap_of_eq hpage hx hprod

lemma set_eq_pair (A : BookArc G) {e f : DrawingEdge G} (hef : e ≠ f) :
    {g : DrawingEdge G | A.ix g = A.ix e ∨ A.ix g = A.ix f} = {e, f} := by
  ext g
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h)
    · left; exact A.ix.injective h
    · right; exact A.ix.injective h
  · rintro (rfl | rfl)
    · left; rfl
    · right; rfl

noncomputable def intersections (A : BookArc G)
    (C : Finset (Fin A.m × Fin A.m)) :
    Finset (Set (DrawingEdge G) × (ℝ × ℝ)) :=
  C.image (fun p => A.crossPt p.1 p.2)

theorem book_implies_draws (A : BookArc G)
    (C : Finset (Fin A.m × Fin A.m))
    (hCcard : C.card ≤ 11)
    (hC : ∀ i j : Fin A.m, i < j → A.page i = A.page j →
      (((A.b i).1 < (A.b j).1 ∧ (A.b j).1 < (A.b i).2 ∧ (A.b i).2 < (A.b j).2) ∨
       ((A.b j).1 < (A.b i).1 ∧ (A.b i).1 < (A.b j).2 ∧ (A.b j).2 < (A.b i).2)) →
      (i, j) ∈ C) : drawsWithAtMost G 11 := by
  classical
  refine ⟨A.posEmb, A.arc, ?_, ?_, A.intersections C, ?_, ?_⟩
  · intro e
    exact A.arc_injective e
  · intro e t ht v
    exact A.arc_avoids e ht v
  · exact le_trans Finset.card_image_le hCcard
  · intro e f hef t ht u hu heq
    let i : Fin A.m := A.ix e
    let j : Fin A.m := A.ix f
    have hij : i ≠ j := by
      intro h
      exact hef (A.ix.injective h)
    have hpage : A.page i = A.page j := A.page_eq_of_arc_eq e f ht hu heq
    have haltR := A.alternates_of_arc_eq e f hef ht hu heq
    have haltInt :
      ((A.b i).1 < (A.b j).1 ∧ (A.b j).1 < (A.b i).2 ∧ (A.b i).2 < (A.b j).2) ∨
      ((A.b j).1 < (A.b i).1 ∧ (A.b i).1 < (A.b j).2 ∧ (A.b j).2 < (A.b i).2) := by
      rcases haltR with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have h1' : A.aE e < A.aE f := by exact_mod_cast h1
        have h2' : A.aE f < A.bE e := by exact_mod_cast h2
        have h3' : A.bE e < A.bE f := by exact_mod_cast h3
        left
        simpa [i, j, aE, bE] using And.intro h1' (And.intro h2' h3')
      · have h1' : A.aE f < A.aE e := by exact_mod_cast h1
        have h2' : A.aE e < A.bE f := by exact_mod_cast h2
        have h3' : A.bE f < A.bE e := by exact_mod_cast h3
        right
        simpa [i, j, aE, bE] using And.intro h1' (And.intro h2' h3')
    have hpt := A.cross_point_eq e f hef ht hu heq
    have hxcross : A.xE e t = A.crossX i j := by
      have h := congrArg Prod.fst hpt
      simpa [A.arc_fst, i, j] using h
    have hx := A.xE_eq_of_arc_eq e f heq
    have hprod := A.product_eq_of_arc_eq e f ht hu heq
    have hprod' : (A.xE e t - ((A.b i).1 : ℝ)) * (((A.b i).2 : ℝ) - A.xE e t) =
        (A.xE e t - ((A.b j).1 : ℝ)) * (((A.b j).2 : ℝ) - A.xE e t) := by
      rw [← hx] at hprod
      simpa [i, j, aE, bE] using hprod
    let p : Fin A.m × Fin A.m := if i < j then (i, j) else (j, i)
    have hp_lt : p.1 < p.2 := by
      dsimp [p]
      split_ifs with hlt
      · exact hlt
      · exact lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
    have hpC : p ∈ C := by
      dsimp [p]
      split_ifs with hlt
      · exact hC i j hlt hpage haltInt
      · have hji : j < i :=
          lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
        have hpage' : A.page j = A.page i := hpage.symm
        have haltSwap :
          ((A.b j).1 < (A.b i).1 ∧ (A.b i).1 < (A.b j).2 ∧ (A.b j).2 < (A.b i).2) ∨
          ((A.b i).1 < (A.b j).1 ∧ (A.b j).1 < (A.b i).2 ∧ (A.b i).2 < (A.b j).2) := by
          rcases haltInt with h | h
          · exact Or.inr h
          · exact Or.inl h
        exact hC j i hji hpage' haltSwap
    have hcross_ij : A.crossPt i j =
        (({e, f} : Set (DrawingEdge G)), A.arc e t) := by
      apply Prod.ext
      · simpa [crossPt, i, j] using A.set_eq_pair hef
      · exact hpt.symm
    have hcross_swap := A.crossPt_swap (i := i) (j := j) hpage hxcross hprod'
    have hcross_ji : A.crossPt j i =
        (({e, f} : Set (DrawingEdge G)), A.arc e t) := by
      rw [← hcross_swap]
      exact hcross_ij
    have hmem : A.crossPt p.1 p.2 ∈ A.intersections C := by
      unfold intersections
      exact Finset.mem_image.mpr ⟨p, hpC, rfl⟩
    have htarget : A.crossPt p.1 p.2 =
        (({e, f} : Set (DrawingEdge G)), A.arc e t) := by
      dsimp [p]
      split_ifs with hlt
      · exact hcross_ij
      · exact hcross_ji
    rw [← htarget]
    exact hmem

end BookArc

lemma card_drawingEdge_eq_edgeFinset {G : SimpleGraph (Fin n)} :
    Fintype.card (DrawingEdge G) = G.edgeFinset.card := by
  classical
  rw [← Finset.card_univ]
  refine Finset.card_bij
    (fun e (_ : e ∈ (Finset.univ : Finset (DrawingEdge G))) => s(e.val.1, e.val.2))
    ?hi ?hinj ?hsurj
  · intro e _
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact e.property.2
  · intro e _ f _ h
    apply Subtype.ext
    have hlt1 := e.property.1
    have hlt2 := f.property.1
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      rw [h1, h2] at hlt1
      exact not_lt_of_gt hlt1 hlt2
  · intro b hb
    refine Sym2.ind ?_ b hb
    intro x y hxy
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hxy
    have hne : x ≠ y := G.ne_of_adj hxy
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨⟨(x, y), ⟨hlt, hxy⟩⟩, Finset.mem_univ _, ?_⟩
      rfl
    · refine ⟨⟨(y, x), ⟨hgt, hxy.symm⟩⟩, Finset.mem_univ _, ?_⟩
      exact Sym2.eq_swap

lemma card_drawingEdge_eq_three {G : SimpleGraph (Fin n)}
    (hreg : G.IsRegularOfDegree 3) :
    Fintype.card (DrawingEdge G) = 3 * n / 2 := by
  classical
  have hds := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin n, G.degree v = 3 * n := by
    calc ∑ v : Fin n, G.degree v = ∑ _v : Fin n, 3 := by
          apply Finset.sum_congr rfl
          intro v _
          exact hreg.degree_eq v
      _ = 3 * n := by simp [mul_comm]
  have hcard : 2 * G.edgeFinset.card = 3 * n := by
    rw [← hds, hsum]
  rw [card_drawingEdge_eq_edgeFinset]
  omega

def Alt2 (a b c d : ℤ) : Prop :=
  (min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
  (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b)

lemma not_alt2_swap {a b c d : ℤ} (h : Alt2 a b c d) : ¬ Alt2 c b a d := by
  intro h2
  rcases h with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩ <;>
  rcases h2 with ⟨y1, y2, y3⟩ | ⟨y1, y2, y3⟩ <;>
  simp only [min_def, max_def] at x1 x2 x3 y1 y2 y3 <;>
  split_ifs at x1 x2 x3 y1 y2 y3 <;> omega

lemma alt2_affine_iff {k1 k2 k3 k4 b1 b2 b3 b4 : ℤ}
    (hb1 : 0 ≤ b1 ∧ b1 ≤ 1) (hb2 : 0 ≤ b2 ∧ b2 ≤ 1)
    (hb3 : 0 ≤ b3 ∧ b3 ≤ 1) (hb4 : 0 ≤ b4 ∧ b4 ≤ 1)
    (hk12 : k1 ≠ k2) (hk13 : k1 ≠ k3) (hk14 : k1 ≠ k4)
    (hk23 : k2 ≠ k3) (hk24 : k2 ≠ k4) (hk34 : k3 ≠ k4) :
    Alt2 (2 * k1 + b1) (2 * k2 + b2) (2 * k3 + b3) (2 * k4 + b4) ↔
      Alt2 k1 k2 k3 k4 := by
  unfold Alt2
  simp only [min_def, max_def]
  constructor <;> intro h <;> rcases h with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩ <;>
  split_ifs at x1 x2 x3 ⊢ <;> omega

namespace GraphTools
open Finset

variable {n : ℕ} (G : SimpleGraph (Fin n))

def IsMatch (M : Finset (DrawingEdge G)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
    e.val.1 ≠ f.val.1 ∧ e.val.1 ≠ f.val.2 ∧
    e.val.2 ≠ f.val.1 ∧ e.val.2 ≠ f.val.2

def IsCovered (M : Finset (DrawingEdge G)) (v : Fin n) : Prop :=
  ∃ e ∈ M, v = e.val.1 ∨ v = e.val.2

noncomputable def coveredFinset (M : Finset (DrawingEdge G)) : Finset (Fin n) :=
  Finset.univ.filter (IsCovered G M)

noncomputable def unmatchedFinset (M : Finset (DrawingEdge G)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => ¬ IsCovered G M v)

lemma isMatch_empty : IsMatch G ∅ := by
  intro e he
  simp at he

lemma isMatch_subset {M N : Finset (DrawingEdge G)} (hM : IsMatch G M)
    (hNM : N ⊆ M) : IsMatch G N := by
  intro e he f hf hne
  exact hM e (hNM he) f (hNM hf) hne

lemma mem_coveredFinset {M : Finset (DrawingEdge G)} {v : Fin n} :
    v ∈ coveredFinset G M ↔ IsCovered G M v := by
  simp [coveredFinset]

lemma mem_unmatchedFinset {M : Finset (DrawingEdge G)} {v : Fin n} :
    v ∈ unmatchedFinset G M ↔ ¬ IsCovered G M v := by
  simp [unmatchedFinset]

lemma endpoint_inj_of_match {M : Finset (DrawingEdge G)} (hM : IsMatch G M)
    {e f : DrawingEdge G} (he : e ∈ M) (hf : f ∈ M) {s t : Fin 2}
    (h : (if s.val = 0 then e.val.1 else e.val.2) =
         (if t.val = 0 then f.val.1 else f.val.2)) :
    e = f ∧ s = t := by
  have hs : s.val = 0 ∨ s.val = 1 := by omega
  have ht : t.val = 0 ∨ t.val = 1 := by omega
  have hdisj := hM e he f hf
  rcases hs with hs0 | hs1 <;> rcases ht with ht0 | ht1
  · simp [hs0, ht0] at h
    have hef : e = f := by
      by_contra hne
      exact (hdisj hne).1 h
    exact ⟨hef, Fin.ext (by omega)⟩
  · simp [hs0, ht1] at h
    exfalso
    by_cases hef : e = f
    · subst hef
      exact (ne_of_lt e.property.1) h
    · exact (hdisj hef).2.1 h
  · simp [hs1, ht0] at h
    exfalso
    by_cases hef : e = f
    · subst hef
      exact (ne_of_lt e.property.1) h.symm
    · exact (hdisj hef).2.2.1 h
  · simp [hs1, ht1] at h
    have hef : e = f := by
      by_contra hne
      exact (hdisj hne).2.2.2 h
    exact ⟨hef, Fin.ext (by omega)⟩

lemma coveredFinset_card {M : Finset (DrawingEdge G)} (hM : IsMatch G M) :
    (coveredFinset G M).card = 2 * M.card := by
  classical
  have hcard : (M.product (Finset.univ : Finset (Fin 2))).card =
      (coveredFinset G M).card := by
    refine Finset.card_bij
      (fun p _ => if p.2.val = 0 then p.1.val.1 else p.1.val.2) ?_ ?_ ?_
    · intro p hp
      have hpM : p.1 ∈ M := (Finset.mem_product.mp hp).1
      rw [mem_coveredFinset]
      refine ⟨p.1, hpM, ?_⟩
      by_cases h0 : p.2.val = 0
      · left; simp [h0]
      · right; simp [h0]
    · intro p hp q hq heq
      have hpM : p.1 ∈ M := (Finset.mem_product.mp hp).1
      have hqM : q.1 ∈ M := (Finset.mem_product.mp hq).1
      have hres := endpoint_inj_of_match G hM hpM hqM heq
      exact Prod.ext hres.1 hres.2
    · intro v hv
      rw [mem_coveredFinset] at hv
      obtain ⟨e, he, hcase⟩ := hv
      rcases hcase with hve | hve
      · refine ⟨(e, 0), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩
        · simp [hve]
      · refine ⟨(e, 1), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩
        · simp [hve]
  simp [Finset.card_product] at hcard
  omega

lemma unmatchedFinset_card {M : Finset (DrawingEdge G)} (hM : IsMatch G M) :
    (unmatchedFinset G M).card = n - 2 * M.card := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := IsCovered G M)
  have hsum : (coveredFinset G M).card + (unmatchedFinset G M).card = n := by
    simpa [coveredFinset, unmatchedFinset, Finset.card_univ] using hsplit
  have hc := coveredFinset_card G hM
  omega

lemma exists_max_matching :
    ∃ M : Finset (DrawingEdge G),
      IsMatch G M ∧ ∀ M', IsMatch G M' → M'.card ≤ M.card := by
  classical
  let allM : Finset (Finset (DrawingEdge G)) :=
    Finset.univ.filter (IsMatch G)
  have hne : allM.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [allM, isMatch_empty G]
  obtain ⟨M, hMmem, hmax⟩ := Finset.exists_max_image allM (fun M => M.card) hne
  have hM : IsMatch G M := (Finset.mem_filter.mp hMmem).2
  refine ⟨M, hM, ?_⟩
  intro M' hM'
  exact hmax M' (by simp [allM, hM'])

noncomputable def edgeOfAdj {u v : Fin n} (h : G.Adj u v) (hne : u ≠ v) :
    DrawingEdge G :=
  if hlt : u < v then ⟨(u, v), ⟨hlt, h⟩⟩
  else ⟨(v, u), ⟨lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne), h.symm⟩⟩

lemma edgeOfAdj_fst {u v : Fin n} (h : G.Adj u v) (hne : u ≠ v) :
    (edgeOfAdj G h hne).val.1 = u ∨ (edgeOfAdj G h hne).val.1 = v := by
  unfold edgeOfAdj
  split_ifs <;> simp

lemma edgeOfAdj_snd {u v : Fin n} (h : G.Adj u v) (hne : u ≠ v) :
    (edgeOfAdj G h hne).val.2 = u ∨ (edgeOfAdj G h hne).val.2 = v := by
  unfold edgeOfAdj
  split_ifs <;> simp

lemma edgeOfAdj_u {u v : Fin n} (h : G.Adj u v) (hne : u ≠ v) :
    u = (edgeOfAdj G h hne).val.1 ∨ u = (edgeOfAdj G h hne).val.2 := by
  unfold edgeOfAdj
  split_ifs <;> simp

lemma edgeOfAdj_v {u v : Fin n} (h : G.Adj u v) (hne : u ≠ v) :
    v = (edgeOfAdj G h hne).val.1 ∨ v = (edgeOfAdj G h hne).val.2 := by
  unfold edgeOfAdj
  split_ifs <;> simp

lemma unmatched_not_adj {M : Finset (DrawingEdge G)} (hM : IsMatch G M)
    (hmax : ∀ M', IsMatch G M' → M'.card ≤ M.card)
    {u v : Fin n} (hu : u ∈ unmatchedFinset G M) (hv : v ∈ unmatchedFinset G M)
    (huv : u ≠ v) : ¬ G.Adj u v := by
  intro hadj
  have hucov : ¬ IsCovered G M u := (mem_unmatchedFinset G).mp hu
  have hvcov : ¬ IsCovered G M v := (mem_unmatchedFinset G).mp hv
  let e : DrawingEdge G := edgeOfAdj G hadj huv
  have he1u : e.val.1 = u ∨ e.val.1 = v := edgeOfAdj_fst G hadj huv
  have he2u : e.val.2 = u ∨ e.val.2 = v := edgeOfAdj_snd G hadj huv
  have he1_uncov : ¬ IsCovered G M e.val.1 := by
    rcases he1u with h | h
    · intro hc; apply hucov; rw [← h]; exact hc
    · intro hc; apply hvcov; rw [← h]; exact hc
  have he2_uncov : ¬ IsCovered G M e.val.2 := by
    rcases he2u with h | h
    · intro hc; apply hucov; rw [← h]; exact hc
    · intro hc; apply hvcov; rw [← h]; exact hc
  have he_not_M : e ∉ M := by
    intro he
    apply hucov
    exact ⟨e, he, edgeOfAdj_u G hadj huv⟩
  have hnew : IsMatch G (insert e M) := by
    intro a ha b hb hab
    rw [Finset.mem_insert] at ha hb
    have hcovb1 : ∀ (c : DrawingEdge G), c ∈ M → IsCovered G M c.val.1 :=
      fun c hc => ⟨c, hc, Or.inl rfl⟩
    have hcovb2 : ∀ (c : DrawingEdge G), c ∈ M → IsCovered G M c.val.2 :=
      fun c hc => ⟨c, hc, Or.inr rfl⟩
    have hdisj_e_b : ∀ (c : DrawingEdge G), c ∈ M →
        e.val.1 ≠ c.val.1 ∧ e.val.1 ≠ c.val.2 ∧
        e.val.2 ≠ c.val.1 ∧ e.val.2 ≠ c.val.2 := by
      intro c hc
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hx; exact he1_uncov (by rw [hx]; exact hcovb1 c hc)
      · intro hx; exact he1_uncov (by rw [hx]; exact hcovb2 c hc)
      · intro hx; exact he2_uncov (by rw [hx]; exact hcovb1 c hc)
      · intro hx; exact he2_uncov (by rw [hx]; exact hcovb2 c hc)
    rcases ha with rfl | haM
    · rcases hb with rfl | hbM
      · exact absurd rfl hab
      · exact hdisj_e_b b hbM
    · rcases hb with rfl | hbM
      · have hd := hdisj_e_b a haM
        exact ⟨hd.1.symm, hd.2.2.1.symm, hd.2.1.symm, hd.2.2.2.symm⟩
      · exact hM a haM b hbM hab
  have hins : (insert e M).card = M.card + 1 := by
    rw [Finset.card_insert_of_notMem he_not_M]
  have hle := hmax (insert e M) hnew
  omega

lemma max_matching_degree_count {M : Finset (DrawingEdge G)} (hM : IsMatch G M)
    (hmax : ∀ M', IsMatch G M' → M'.card ≤ M.card)
    (hreg : G.IsRegularOfDegree 3) :
    3 * (unmatchedFinset G M).card ≤ 2 * (coveredFinset G M).card := by
  classical
  set S := unmatchedFinset G M
  set C := coveredFinset G M
  have hneighbor_subset : ∀ v ∈ S, ∀ w, G.Adj v w → w ∈ C := by
    intro v hv w hvw
    by_contra hwC
    have hwS : w ∈ S := by
      rw [mem_unmatchedFinset]
      intro hcov
      exact hwC ((mem_coveredFinset G).mpr hcov)
    have hne : v ≠ w := G.ne_of_adj hvw
    exact unmatched_not_adj G hM hmax hv hwS hne hvw
  have hsumS : ∀ v ∈ S,
      ∑ w ∈ C, (if G.Adj v w then (1 : ℕ) else 0) = 3 := by
    intro v hv
    rw [← Finset.card_filter]
    have hfilt : C.filter (fun w => G.Adj v w) = G.neighborFinset v := by
      ext w
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      constructor
      · intro h; exact h.2
      · intro hAdj
        exact ⟨hneighbor_subset v hv w hAdj, hAdj⟩
    rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree]
    exact hreg.degree_eq v
  have hsumC : ∀ w ∈ C,
      ∑ v ∈ S, (if G.Adj v w then (1 : ℕ) else 0) ≤ 2 := by
    intro w hwC
    rw [← Finset.card_filter]
    have hcov : IsCovered G M w := (mem_coveredFinset G).mp hwC
    obtain ⟨e, heM, hwe⟩ := hcov
    let p : Fin n := if w = e.val.1 then e.val.2 else e.val.1
    have hp_adj : G.Adj w p := by
      by_cases hw1 : w = e.val.1
      · have hp : p = e.val.2 := by simp [p, hw1]
        rw [hp, hw1]
        exact e.property.2
      · have hw2 : w = e.val.2 := by
          rcases hwe with h | h
          · exact absurd h hw1
          · exact h
        have hp : p = e.val.1 := by simp [p, hw1]
        rw [hp, hw2]
        exact e.property.2.symm
    have hp_ne : w ≠ p := G.ne_of_adj hp_adj
    have hp_ep : p = e.val.1 ∨ p = e.val.2 := by
      by_cases hw1 : w = e.val.1
      · right; simp [p, hw1]
      · left; simp [p, hw1]
    have hp_notS : p ∉ S := by
      intro hpS
      have hnot := (mem_unmatchedFinset G).mp hpS
      apply hnot
      exact ⟨e, heM, hp_ep⟩
    have hsub : S.filter (fun v => G.Adj v w) ⊆ (G.neighborFinset w).erase p := by
      intro v hv
      rw [Finset.mem_filter] at hv
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      have hvp : v ≠ p := by
        intro h; subst v; exact hp_notS hv.1
      exact ⟨hvp, hv.2.symm⟩
    have hmem_p : p ∈ G.neighborFinset w := by
      rw [SimpleGraph.mem_neighborFinset]
      exact hp_adj
    calc (S.filter (fun v => G.Adj v w)).card
        ≤ ((G.neighborFinset w).erase p).card := Finset.card_le_card hsub
      _ = (G.neighborFinset w).card - 1 := Finset.card_erase_of_mem hmem_p
      _ = 3 - 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq w]
      _ = 2 := rfl
  have hsum_comm : ∑ v ∈ S, ∑ w ∈ C, (if G.Adj v w then (1 : ℕ) else 0) =
      ∑ w ∈ C, ∑ v ∈ S, (if G.Adj v w then (1 : ℕ) else 0) :=
    Finset.sum_comm
  have hleft : ∑ v ∈ S, ∑ w ∈ C, (if G.Adj v w then (1 : ℕ) else 0) =
      3 * S.card := by
    calc ∑ v ∈ S, ∑ w ∈ C, (if G.Adj v w then (1 : ℕ) else 0)
        = ∑ _v ∈ S, (3 : ℕ) := Finset.sum_congr rfl hsumS
      _ = S.card * 3 := by simp
      _ = 3 * S.card := by ring
  have hright : ∑ w ∈ C, ∑ v ∈ S, (if G.Adj v w then (1 : ℕ) else 0) ≤
      ∑ _w ∈ C, (2 : ℕ) := Finset.sum_le_sum hsumC
  have hright2 : ∑ _w ∈ C, (2 : ℕ) = 2 * C.card := by simp [mul_comm]
  have hle : 3 * S.card ≤ 2 * C.card := by
    rw [← hleft, hsum_comm]
    exact hright.trans_eq hright2
  exact hle

lemma match_eq_of_share {M : Finset (DrawingEdge G)} (hM : IsMatch G M)
    {e f : DrawingEdge G} (he : e ∈ M) (hf : f ∈ M) {v : Fin n}
    (hve : v = e.val.1 ∨ v = e.val.2)
    (hvf : v = f.val.1 ∨ v = f.val.2) : e = f := by
  by_contra hne
  have hd := hM e he f hf hne
  rcases hve with h1 | h1 <;> rcases hvf with h2 | h2
  · exact hd.1 (h1.symm.trans h2)
  · exact hd.2.1 (h1.symm.trans h2)
  · exact hd.2.2.1 (h1.symm.trans h2)
  · exact hd.2.2.2 (h1.symm.trans h2)

lemma neighbor_sum_unmatched {M : Finset (DrawingEdge G)} (hM : IsMatch G M)
    (hmax : ∀ M', IsMatch G M' → M'.card ≤ M.card)
    (hreg : G.IsRegularOfDegree 3) :
    ∀ v ∈ unmatchedFinset G M,
      ∑ w ∈ coveredFinset G M, (if G.Adj v w then (1 : ℕ) else 0) = 3 := by
  classical
  intro v hv
  set S := unmatchedFinset G M
  set C := coveredFinset G M
  have hneighbor_subset : ∀ w, G.Adj v w → w ∈ C := by
    intro w hvw
    by_contra hwC
    have hwS : w ∈ S := by
      rw [mem_unmatchedFinset]
      intro hcov
      exact hwC ((mem_coveredFinset G).mpr hcov)
    exact unmatched_not_adj G hM hmax hv hwS (G.ne_of_adj hvw) hvw
  rw [← Finset.card_filter]
  have hfilt : C.filter (fun w => G.Adj v w) = G.neighborFinset v := by
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    constructor
    · intro h; exact h.2
    · intro hAdj
      exact ⟨hneighbor_subset w hAdj, hAdj⟩
  rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree]
  exact hreg.degree_eq v

lemma neighbor_sum_covered_le_two {M : Finset (DrawingEdge G)} (hM : IsMatch G M)
    (hmax : ∀ M', IsMatch G M' → M'.card ≤ M.card)
    (hreg : G.IsRegularOfDegree 3) :
    ∀ w ∈ coveredFinset G M,
      ∑ v ∈ unmatchedFinset G M, (if G.Adj v w then (1 : ℕ) else 0) ≤ 2 := by
  classical
  intro w hwC
  set S := unmatchedFinset G M
  set C := coveredFinset G M
  rw [← Finset.card_filter]
  have hcov : IsCovered G M w := (mem_coveredFinset G).mp hwC
  obtain ⟨e, heM, hwe⟩ := hcov
  let p : Fin n := if w = e.val.1 then e.val.2 else e.val.1
  have hp_adj : G.Adj w p := by
    by_cases hw1 : w = e.val.1
    · have hp : p = e.val.2 := by simp [p, hw1]
      rw [hp, hw1]
      exact e.property.2
    · have hw2 : w = e.val.2 := by
        rcases hwe with h | h
        · exact absurd h hw1
        · exact h
      have hp : p = e.val.1 := by simp [p, hw1]
      rw [hp, hw2]
      exact e.property.2.symm
  have hp_ep : p = e.val.1 ∨ p = e.val.2 := by
    by_cases hw1 : w = e.val.1
    · right; simp [p, hw1]
    · left; simp [p, hw1]
  have hp_notS : p ∉ S := by
    intro hpS
    have hnot := (mem_unmatchedFinset G).mp hpS
    apply hnot
    exact ⟨e, heM, hp_ep⟩
  have hsub : S.filter (fun v => G.Adj v w) ⊆ (G.neighborFinset w).erase p := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    have hvp : v ≠ p := by
      intro h; subst v; exact hp_notS hv.1
    exact ⟨hvp, hv.2.symm⟩
  have hmem_p : p ∈ G.neighborFinset w := by
    rw [SimpleGraph.mem_neighborFinset]
    exact hp_adj
  calc (S.filter (fun v => G.Adj v w)).card
      ≤ ((G.neighborFinset w).erase p).card := Finset.card_le_card hsub
    _ = (G.neighborFinset w).card - 1 := Finset.card_erase_of_mem hmem_p
    _ = 3 - 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg.degree_eq w]
    _ = 2 := rfl

lemma neighbor_sum_covered_eq_two {M : Finset (DrawingEdge G)} (hM : IsMatch G M)
    (hmax : ∀ M', IsMatch G M' → M'.card ≤ M.card)
    (hreg : G.IsRegularOfDegree 3)
    (heq : 3 * (unmatchedFinset G M).card = 2 * (coveredFinset G M).card) :
    ∀ w ∈ coveredFinset G M,
      ∑ v ∈ unmatchedFinset G M, (if G.Adj v w then (1 : ℕ) else 0) = 2 := by
  classical
  set S := unmatchedFinset G M
  set C := coveredFinset G M
  have hle := neighbor_sum_covered_le_two G hM hmax hreg
  have hsumS := neighbor_sum_unmatched G hM hmax hreg
  have hsum_comm : ∑ v ∈ S, ∑ w ∈ C, (if G.Adj v w then (1 : ℕ) else 0) =
      ∑ w ∈ C, ∑ v ∈ S, (if G.Adj v w then (1 : ℕ) else 0) :=
    Finset.sum_comm
  have hleft : ∑ v ∈ S, ∑ w ∈ C, (if G.Adj v w then (1 : ℕ) else 0) =
      3 * S.card := by
    calc ∑ v ∈ S, ∑ w ∈ C, (if G.Adj v w then (1 : ℕ) else 0)
        = ∑ _v ∈ S, (3 : ℕ) := Finset.sum_congr rfl hsumS
      _ = S.card * 3 := by simp
      _ = 3 * S.card := by ring
  have hsumC_eq : ∑ w ∈ C, ∑ v ∈ S, (if G.Adj v w then (1 : ℕ) else 0) =
      3 * S.card := by
    rw [← hsum_comm, hleft]
  have hsum2 : ∑ _w ∈ C, (2 : ℕ) = 2 * C.card := by simp [mul_comm]
  have heqsum : ∑ w ∈ C, ∑ v ∈ S, (if G.Adj v w then (1 : ℕ) else 0) =
      ∑ _w ∈ C, (2 : ℕ) := by
    rw [hsumC_eq, hsum2]
    exact heq
  exact (Finset.sum_eq_sum_iff_of_le hle).mp heqsum

lemma max_matching_card_lower {M : Finset (DrawingEdge G)} (hM : IsMatch G M)
    (hmax : ∀ M', IsMatch G M' → M'.card ≤ M.card)
    (hreg : G.IsRegularOfDegree 3) :
    3 * n ≤ 10 * M.card := by
  have h := max_matching_degree_count G hM hmax hreg
  rw [unmatchedFinset_card G hM, coveredFinset_card G hM] at h
  omega

lemma endpoints_disjoint_of_cases {q f : DrawingEdge G} {x y : Fin n}
    (hq1 : q.val.1 = x ∨ q.val.1 = y)
    (hq2 : q.val.2 = x ∨ q.val.2 = y)
    (hx1 : x ≠ f.val.1) (hx2 : x ≠ f.val.2)
    (hy1 : y ≠ f.val.1) (hy2 : y ≠ f.val.2) :
    q.val.1 ≠ f.val.1 ∧ q.val.1 ≠ f.val.2 ∧
    q.val.2 ≠ f.val.1 ∧ q.val.2 ≠ f.val.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    rcases hq1 with hq | hq
    · exact hx1 (hq.symm.trans h)
    · exact hy1 (hq.symm.trans h)
  · intro h
    rcases hq1 with hq | hq
    · exact hx2 (hq.symm.trans h)
    · exact hy2 (hq.symm.trans h)
  · intro h
    rcases hq2 with hq | hq
    · exact hx1 (hq.symm.trans h)
    · exact hy1 (hq.symm.trans h)
  · intro h
    rcases hq2 with hq | hq
    · exact hx2 (hq.symm.trans h)
    · exact hy2 (hq.symm.trans h)

lemma edge_eq_of_two_vertices {e f : DrawingEdge G} {v w : Fin n}
    (hvw : v ≠ w)
    (hev : v = e.val.1 ∨ v = e.val.2) (hew : w = e.val.1 ∨ w = e.val.2)
    (hfv : v = f.val.1 ∨ v = f.val.2) (hfw : w = f.val.1 ∨ w = f.val.2) :
    e = f := by
  have hpair : ∀ g : DrawingEdge G, ∀ v w : Fin n, v ≠ w →
      (v = g.val.1 ∨ v = g.val.2) → (w = g.val.1 ∨ w = g.val.2) →
      g.val = (min v w, max v w) := by
    intro g v w hvw hv hw
    rcases hv with hv1 | hv2 <;> rcases hw with hw1 | hw2
    · exact absurd (hv1.trans hw1.symm) hvw
    · have hlt : v < w := by rw [hv1, hw2]; exact g.property.1
      apply Prod.ext
      · rw [min_eq_left (le_of_lt hlt)]; exact hv1.symm
      · rw [max_eq_right (le_of_lt hlt)]; exact hw2.symm
    · have hlt : w < v := by rw [hw1, hv2]; exact g.property.1
      apply Prod.ext
      · rw [min_eq_right (le_of_lt hlt)]; exact hw1.symm
      · rw [max_eq_left (le_of_lt hlt)]; exact hv2.symm
    · exact absurd (hv2.trans hw2.symm) hvw
  have hpe := hpair e v w hvw hev hew
  have hpf := hpair f v w hvw hfv hfw
  apply Subtype.ext
  exact hpe.trans hpf.symm

lemma exists_matching_four_ten (H : SimpleGraph (Fin 10))
    (hreg : H.IsRegularOfDegree 3) :
    ∃ M : Finset (DrawingEdge H), IsMatch H M ∧ M.card = 4 := by
  classical
  obtain ⟨M, hM, hmax⟩ := exists_max_matching H
  have hlow := max_matching_card_lower H hM hmax hreg
  by_cases h4 : 4 ≤ M.card
  · obtain ⟨N, hNM, hNc⟩ := Finset.exists_subset_card_eq h4
    exact ⟨N, isMatch_subset H hM hNM, hNc⟩
  · exfalso
    have hMeq : M.card = 3 := by omega
    set S := unmatchedFinset H M
    set C := coveredFinset H M
    have hS : S.card = 4 := by
      rw [unmatchedFinset_card H hM, hMeq]
    have hC : C.card = 6 := by
      rw [coveredFinset_card H hM, hMeq]
    have heq : 3 * S.card = 2 * C.card := by rw [hS, hC]
    have hsum_eq := neighbor_sum_covered_eq_two H hM hmax hreg heq
    have hMne : M.Nonempty := by
      rw [← Finset.card_pos]
      omega
    obtain ⟨e, heM⟩ := hMne
    let a := e.val.1
    let b := e.val.2
    have hab : a ≠ b := ne_of_lt e.property.1
    have haC : a ∈ C := by
      rw [mem_coveredFinset]
      exact ⟨e, heM, Or.inl rfl⟩
    have hbC : b ∈ C := by
      rw [mem_coveredFinset]
      exact ⟨e, heM, Or.inr rfl⟩
    have hcard_a : (S.filter (fun v => H.Adj v a)).card = 2 := by
      have := hsum_eq a haC
      rw [← Finset.card_filter] at this
      exact this
    have hcard_b : (S.filter (fun v => H.Adj v b)).card = 2 := by
      have := hsum_eq b hbC
      rw [← Finset.card_filter] at this
      exact this
    have hnon_a : (S.filter (fun v => H.Adj v a)).Nonempty := by
      apply Finset.card_pos.mp
      rw [hcard_a]
      norm_num
    obtain ⟨s1, hs1mem⟩ := hnon_a
    rw [Finset.mem_filter] at hs1mem
    obtain ⟨hs1S, hs1a⟩ := hs1mem
    have hltcard : ({s1} : Finset (Fin 10)).card <
        (S.filter (fun v => H.Adj v b)).card := by
      simp [hcard_b]
    obtain ⟨s2, hs2mem, hs2not⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card hltcard
    rw [Finset.mem_filter] at hs2mem
    obtain ⟨hs2S, hs2b⟩ := hs2mem
    have hs12 : s1 ≠ s2 := by
      intro h
      apply hs2not
      simp [h]
    have hne_s1a : s1 ≠ a := H.ne_of_adj hs1a
    let q1 : DrawingEdge H := edgeOfAdj H hs1a hne_s1a
    have hne_s2b : s2 ≠ b := H.ne_of_adj hs2b
    let q2 : DrawingEdge H := edgeOfAdj H hs2b hne_s2b
    have hq1_1 : q1.val.1 = s1 ∨ q1.val.1 = a := by
      simpa [q1] using edgeOfAdj_fst H hs1a hne_s1a
    have hq1_2 : q1.val.2 = s1 ∨ q1.val.2 = a := by
      simpa [q1] using edgeOfAdj_snd H hs1a hne_s1a
    have hq2_1 : q2.val.1 = s2 ∨ q2.val.1 = b := by
      simpa [q2] using edgeOfAdj_fst H hs2b hne_s2b
    have hq2_2 : q2.val.2 = s2 ∨ q2.val.2 = b := by
      simpa [q2] using edgeOfAdj_snd H hs2b hne_s2b
    have hq1_s1 : s1 = q1.val.1 ∨ s1 = q1.val.2 := by
      simpa [q1] using edgeOfAdj_u H hs1a hne_s1a
    have hq2_s2 : s2 = q2.val.1 ∨ s2 = q2.val.2 := by
      simpa [q2] using edgeOfAdj_u H hs2b hne_s2b
    have hs1_nc : ¬ IsCovered H M s1 := (mem_unmatchedFinset H).mp hs1S
    have hs2_nc : ¬ IsCovered H M s2 := (mem_unmatchedFinset H).mp hs2S
    have ha_cov : IsCovered H M a := ⟨e, heM, Or.inl rfl⟩
    have hb_cov : IsCovered H M b := ⟨e, heM, Or.inr rfl⟩
    have not_cov_eq : ∀ {x y : Fin 10}, ¬ IsCovered H M x →
        IsCovered H M y → x ≠ y := by
      intro x y hx hy hxy
      apply hx
      rw [hxy]
      exact hy
    have hs1_ne_b : s1 ≠ b := not_cov_eq hs1_nc hb_cov
    have hs2_ne_a : s2 ≠ a := not_cov_eq hs2_nc ha_cov
    have hq1_notM : q1 ∉ M := by
      intro hq1M
      exact hs1_nc ⟨q1, hq1M, hq1_s1⟩
    have hq2_notM : q2 ∉ M := by
      intro hq2M
      exact hs2_nc ⟨q2, hq2M, hq2_s2⟩
    have hq1_old : ∀ f ∈ M, f ≠ e →
        q1.val.1 ≠ f.val.1 ∧ q1.val.1 ≠ f.val.2 ∧
        q1.val.2 ≠ f.val.1 ∧ q1.val.2 ≠ f.val.2 := by
      intro f hfM hfe
      have hdisj := hM e heM f hfM (Ne.symm hfe)
      have hf1c : IsCovered H M f.val.1 := ⟨f, hfM, Or.inl rfl⟩
      have hf2c : IsCovered H M f.val.2 := ⟨f, hfM, Or.inr rfl⟩
      have hx1 : s1 ≠ f.val.1 := not_cov_eq hs1_nc hf1c
      have hx2 : s1 ≠ f.val.2 := not_cov_eq hs1_nc hf2c
      have hy1 : a ≠ f.val.1 := by simpa [a] using hdisj.1
      have hy2 : a ≠ f.val.2 := by simpa [a] using hdisj.2.1
      exact endpoints_disjoint_of_cases H hq1_1 hq1_2 hx1 hx2 hy1 hy2
    have hq2_old : ∀ f ∈ M, f ≠ e →
        q2.val.1 ≠ f.val.1 ∧ q2.val.1 ≠ f.val.2 ∧
        q2.val.2 ≠ f.val.1 ∧ q2.val.2 ≠ f.val.2 := by
      intro f hfM hfe
      have hdisj := hM e heM f hfM (Ne.symm hfe)
      have hf1c : IsCovered H M f.val.1 := ⟨f, hfM, Or.inl rfl⟩
      have hf2c : IsCovered H M f.val.2 := ⟨f, hfM, Or.inr rfl⟩
      have hx1 : s2 ≠ f.val.1 := not_cov_eq hs2_nc hf1c
      have hx2 : s2 ≠ f.val.2 := not_cov_eq hs2_nc hf2c
      have hy1 : b ≠ f.val.1 := by simpa [b] using hdisj.2.2.1
      have hy2 : b ≠ f.val.2 := by simpa [b] using hdisj.2.2.2
      exact endpoints_disjoint_of_cases H hq2_1 hq2_2 hx1 hx2 hy1 hy2
    have hs1_ne_q2_1 : s1 ≠ q2.val.1 := by
      intro h
      rcases hq2_1 with h2 | h2
      · exact hs12 (h.trans h2)
      · exact hs1_ne_b (h.trans h2)
    have hs1_ne_q2_2 : s1 ≠ q2.val.2 := by
      intro h
      rcases hq2_2 with h2 | h2
      · exact hs12 (h.trans h2)
      · exact hs1_ne_b (h.trans h2)
    have ha_ne_q2_1 : a ≠ q2.val.1 := by
      intro h
      rcases hq2_1 with h2 | h2
      · exact hs2_ne_a (h.trans h2).symm
      · exact hab (h.trans h2)
    have ha_ne_q2_2 : a ≠ q2.val.2 := by
      intro h
      rcases hq2_2 with h2 | h2
      · exact hs2_ne_a (h.trans h2).symm
      · exact hab (h.trans h2)
    have hq12disj := endpoints_disjoint_of_cases H hq1_1 hq1_2
      hs1_ne_q2_1 hs1_ne_q2_2 ha_ne_q2_1 ha_ne_q2_2
    have hq12 : q1 ≠ q2 := by
      intro h
      exact hq12disj.1 (by rw [h])
    let N : Finset (DrawingEdge H) := insert q1 (insert q2 (M.erase e))
    have hNmatch : IsMatch H N := by
      intro x hx y hy hxy
      simp only [N, Finset.mem_insert, Finset.mem_erase] at hx hy
      rcases hx with rfl | rfl | ⟨hxe, hxM⟩ <;>
      rcases hy with rfl | rfl | ⟨hye, hyM⟩
      · exact absurd rfl hxy
      · exact hq12disj
      · exact hq1_old y hyM hye
      · exact ⟨hq12disj.1.symm, hq12disj.2.2.1.symm,
          hq12disj.2.1.symm, hq12disj.2.2.2.symm⟩
      · exact absurd rfl hxy
      · exact hq2_old y hyM hye
      · have hd := hq1_old x hxM hxe
        exact ⟨hd.1.symm, hd.2.2.1.symm, hd.2.1.symm, hd.2.2.2.symm⟩
      · have hd := hq2_old x hxM hxe
        exact ⟨hd.1.symm, hd.2.2.1.symm, hd.2.1.symm, hd.2.2.2.symm⟩
      · exact hM x hxM y hyM hxy
    have hq1_erase : q1 ∉ M.erase e := by
      intro h
      rw [Finset.mem_erase] at h
      exact hq1_notM h.2
    have hq2_erase : q2 ∉ M.erase e := by
      intro h
      rw [Finset.mem_erase] at h
      exact hq2_notM h.2
    have hq1_inner : q1 ∉ insert q2 (M.erase e) := by
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact hq12 h
      · exact hq1_erase h
    have hNcard : N.card = 4 := by
      unfold N
      rw [Finset.card_insert_of_notMem hq1_inner,
        Finset.card_insert_of_notMem hq2_erase,
        Finset.card_erase_of_mem heM, hMeq]
    have hleN := hmax N hNmatch
    omega

end GraphTools

namespace SmallTools
open Finset
open GraphTools

abbrev Block {n : ℕ} (G : SimpleGraph (Fin n)) (M : Finset (DrawingEdge G)) :=
  {e : DrawingEdge G // e ∈ M} ⊕ Unit

noncomputable def blockVertex {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)}
    (uEq : Fin 2 ≃ {v : Fin n // v ∈ unmatchedFinset G M})
    (bs : Block G M × Fin 2) : Fin n :=
  match bs.1 with
  | Sum.inl e => if bs.2.val = 0 then e.val.val.1 else e.val.val.2
  | Sum.inr _ => (uEq bs.2).val

lemma blockVertex_injective {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)} (hM : IsMatch G M)
    (uEq : Fin 2 ≃ {v : Fin n // v ∈ unmatchedFinset G M}) :
    Function.Injective (blockVertex (G := G) (M := M) uEq) := by
  intro p q hpq
  rcases p with ⟨bp, sp⟩
  rcases q with ⟨bq, sq⟩
  rcases bp with e | u
  · rcases bq with f | w
    · simp only [blockVertex] at hpq
      have hres := endpoint_inj_of_match G hM e.property f.property hpq
      have hef : e = f := Subtype.ext hres.1
      rw [hef, hres.2]
    · simp only [blockVertex] at hpq
      have hcov : IsCovered G M
          (if sp.val = 0 then e.val.val.1 else e.val.val.2) := by
        by_cases h0 : sp.val = 0
        · rw [if_pos h0]
          exact ⟨e.val, e.property, Or.inl rfl⟩
        · rw [if_neg h0]
          exact ⟨e.val, e.property, Or.inr rfl⟩
      have hnot : ¬ IsCovered G M (uEq sq).val :=
        (mem_unmatchedFinset G).mp (uEq sq).property
      exact absurd (hpq ▸ hcov) hnot
  · rcases bq with f | w
    · simp only [blockVertex] at hpq
      have hcov : IsCovered G M
          (if sq.val = 0 then f.val.val.1 else f.val.val.2) := by
        by_cases h0 : sq.val = 0
        · rw [if_pos h0]
          exact ⟨f.val, f.property, Or.inl rfl⟩
        · rw [if_neg h0]
          exact ⟨f.val, f.property, Or.inr rfl⟩
      have hnot : ¬ IsCovered G M (uEq sp).val :=
        (mem_unmatchedFinset G).mp (uEq sp).property
      exact absurd (hpq.symm ▸ hcov) hnot
    · simp only [blockVertex] at hpq
      have hsub : uEq sp = uEq sq := Subtype.ext hpq
      have hseq : sp = sq := uEq.injective hsub
      rw [hseq]

lemma blockVertex_surjective {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)}
    (uEq : Fin 2 ≃ {v : Fin n // v ∈ unmatchedFinset G M}) :
    Function.Surjective (blockVertex (G := G) (M := M) uEq) := by
  intro v
  by_cases hcov : IsCovered G M v
  · obtain ⟨e, he, hve⟩ := hcov
    rcases hve with hv1 | hv2
    · refine ⟨(Sum.inl ⟨e, he⟩, 0), ?_⟩
      simp [blockVertex, hv1]
    · refine ⟨(Sum.inl ⟨e, he⟩, 1), ?_⟩
      simp [blockVertex, hv2]
  · have hvU : v ∈ unmatchedFinset G M := by
      rw [mem_unmatchedFinset]
      exact hcov
    let s : Fin 2 := uEq.symm ⟨v, hvU⟩
    refine ⟨(Sum.inr (), s), ?_⟩
    simp only [blockVertex]
    have hs : uEq s = ⟨v, hvU⟩ := by simp [s]
    rw [hs]

noncomputable def blockEquiv {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)} (hM : IsMatch G M)
    (uEq : Fin 2 ≃ {v : Fin n // v ∈ unmatchedFinset G M}) :
    (Block G M × Fin 2) ≃ Fin n :=
  Equiv.ofBijective (blockVertex (G := G) (M := M) uEq)
    ⟨blockVertex_injective hM uEq, blockVertex_surjective uEq⟩

noncomputable def ordOf {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)} {B : ℕ}
    (ve : (Block G M × Fin 2) ≃ Fin n)
    (slot : Block G M ≃ Fin B) (flip : Block G M → Bool) (v : Fin n) : ℤ :=
  ((2 * (slot (ve.symm v).1).val +
    (if flip (ve.symm v).1 then 1 - (ve.symm v).2.val else (ve.symm v).2.val)) : ℤ)

lemma ordOf_injective {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)} {B : ℕ}
    (ve : (Block G M × Fin 2) ≃ Fin n)
    (slot : Block G M ≃ Fin B) (flip : Block G M → Bool) :
    Function.Injective (ordOf ve slot flip) := by
  intro u v h
  unfold ordOf at h
  have hpos : 2 * (slot (ve.symm u).1).val +
      (if flip (ve.symm u).1 then 1 - (ve.symm u).2.val else (ve.symm u).2.val) =
      2 * (slot (ve.symm v).1).val +
      (if flip (ve.symm v).1 then 1 - (ve.symm v).2.val else (ve.symm v).2.val) := by
    exact_mod_cast h
  let b1 := (ve.symm u).1
  let s1 := (ve.symm u).2
  let b2 := (ve.symm v).1
  let s2 := (ve.symm v).2
  let bu := if flip b1 then 1 - s1.val else s1.val
  let bv := if flip b2 then 1 - s2.val else s2.val
  have hbu_le : bu ≤ 1 := by
    simp only [bu]
    split_ifs with hf <;> omega
  have hbv_le : bv ≤ 1 := by
    simp only [bv]
    split_ifs with hf <;> omega
  have hpos' : 2 * (slot b1).val + bu = 2 * (slot b2).val + bv := by
    simpa [b1, b2, s1, s2, bu, bv] using hpos
  have hslot : (slot b1).val = (slot b2).val := by omega
  have hbits : bu = bv := by omega
  have hb_eq : b1 = b2 := slot.injective (Fin.ext hslot)
  have hf_eq : flip b1 = flip b2 := by rw [hb_eq]
  have hsval : s1.val = s2.val := by
    simp only [bu, bv] at hbits
    rw [← hf_eq] at hbits
    split_ifs at hbits <;> omega
  have hs_eq : s1 = s2 := Fin.ext hsval
  have hbs : (b1, s1) = (b2, s2) := Prod.ext hb_eq hs_eq
  exact ve.symm.injective hbs

lemma alt2_e_comm {a b c d : ℤ} : Alt2 a b c d ↔ Alt2 b a c d := by
  unfold Alt2
  rw [min_comm b a, max_comm b a]

lemma alt2_f_comm {a b c d : ℤ} : Alt2 a b c d ↔ Alt2 a b d c := by
  unfold Alt2
  rw [min_comm d c, max_comm d c]

lemma alt2_pair_comm {a b c d : ℤ} : Alt2 a b c d ↔ Alt2 c d a b := by
  unfold Alt2
  tauto

lemma not_alt2_swap_cases {a b c d : ℤ} (h : Alt2 a b c d) :
    ¬ Alt2 c b a d ∧ ¬ Alt2 d b c a ∧ ¬ Alt2 a c b d ∧ ¬ Alt2 a d c b := by
  refine ⟨not_alt2_swap h, ?_, ?_, ?_⟩
  · intro h2
    have h1 : Alt2 a b d c := (alt2_f_comm).mp h
    have hnot := not_alt2_swap (a := a) (b := b) (c := d) (d := c) h1
    have h2' : Alt2 d b a c := (alt2_f_comm).mpr h2
    exact hnot h2'
  · intro h3
    have h1 : Alt2 b a c d := (alt2_e_comm).mp h
    have hnot := not_alt2_swap (a := b) (b := a) (c := c) (d := d) h1
    have h3' : Alt2 c a b d := (alt2_e_comm).mp h3
    exact hnot h3'
  · intro h4
    have h1 : Alt2 b a d c :=
      (alt2_f_comm).mp ((alt2_e_comm).mp h)
    have hnot := not_alt2_swap (a := b) (b := a) (c := d) (d := c) h1
    have h4' : Alt2 d a b c :=
      (alt2_f_comm).mp ((alt2_e_comm).mp h4)
    exact hnot h4'

noncomputable def blockOf {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)}
    (ve : (Block G M × Fin 2) ≃ Fin n) (v : Fin n) : Block G M :=
  (ve.symm v).1

noncomputable def sideOf {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)}
    (ve : (Block G M × Fin 2) ≃ Fin n) (v : Fin n) : Fin 2 :=
  (ve.symm v).2

noncomputable def bitVal {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)}
    (flip : Block G M → Bool) (b : Block G M) (s : Fin 2) : ℕ :=
  if flip b then 1 - s.val else s.val

lemma bitVal_le_one {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)}
    (flip : Block G M → Bool) (b : Block G M) (s : Fin 2) :
    bitVal flip b s ≤ 1 := by
  unfold bitVal
  split_ifs <;> omega

lemma half_card_of_injection {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (T : α → α)
    (hinj : Function.Injective T)
    (hmap : ∀ x, P x → ¬ P (T x)) :
    2 * (Finset.univ.filter P).card ≤ Fintype.card α := by
  classical
  let A := Finset.univ.filter P
  let Bset := Finset.univ.filter (fun x => ¬ P x)
  have hAB : A.card + Bset.card = Fintype.card α := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset α)) (p := P)
    simpa [A, Bset, Finset.card_univ] using h
  have hle : A.card ≤ Bset.card := by
    refine Finset.card_le_card_of_injOn T ?_ ?_
    · intro x hx
      rw [Finset.mem_coe] at hx ⊢
      have hxP : P x := by simpa [A] using hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap x hxP⟩
    · intro x _ y _ hxy
      exact hinj hxy
  have hgoal : 2 * A.card ≤ Fintype.card α := by omega
  simpa [A] using hgoal

noncomputable def ordNat {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)} {B : ℕ}
    (ve : (Block G M × Fin 2) ≃ Fin n)
    (slot : Block G M ≃ Fin B) (flip : Block G M → Bool) (v : Fin n) : ℕ :=
  2 * (slot (blockOf ve v)).val +
    bitVal flip (blockOf ve v) (sideOf ve v)

lemma ordOf_eq_ordNat {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)} {B : ℕ}
    (ve : (Block G M × Fin 2) ≃ Fin n)
    (slot : Block G M ≃ Fin B) (flip : Block G M → Bool) (v : Fin n) :
    ordOf ve slot flip v = (ordNat ve slot flip v : ℤ) := by
  unfold ordOf ordNat blockOf sideOf bitVal
  rfl

lemma ordNat_update_flip_same_block {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)} {B : ℕ}
    (ve : (Block G M × Fin 2) ≃ Fin n)
    (slot : Block G M ≃ Fin B) (flip : Block G M → Bool)
    (b : Block G M) (x y : Fin n)
    (hx : blockOf ve x = b) (hy : blockOf ve y = b) (hxy : x ≠ y) :
    ordNat ve slot (Function.update flip b (!flip b)) x =
        ordNat ve slot flip y ∧
    ordNat ve slot (Function.update flip b (!flip b)) y =
        ordNat ve slot flip x := by
  have hsne : sideOf ve x ≠ sideOf ve y := by
    intro h
    have hpair : ve.symm x = ve.symm y :=
      Prod.ext (hx.trans hy.symm) h
    exact hxy (ve.symm.injective hpair)
  have hneval : (sideOf ve x).val ≠ (sideOf ve y).val := by
    intro h
    exact hsne (Fin.ext h)
  have hxlt := (sideOf ve x).isLt
  have hylt := (sideOf ve y).isLt
  have hsval : (sideOf ve y).val = 1 - (sideOf ve x).val := by omega
  have hbit1 : bitVal (Function.update flip b (!flip b)) b (sideOf ve x) =
      bitVal flip b (sideOf ve y) := by
    unfold bitVal
    rw [Function.update_self]
    cases hf : flip b <;> simp [hf] <;> omega
  have hbit2 : bitVal (Function.update flip b (!flip b)) b (sideOf ve y) =
      bitVal flip b (sideOf ve x) := by
    unfold bitVal
    rw [Function.update_self]
    cases hf : flip b <;> simp [hf] <;> omega
  constructor
  · unfold ordNat
    rw [hx, hy, hbit1]
  · unfold ordNat
    rw [hx, hy, hbit2]

lemma ordNat_update_flip_ne_block {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)} {B : ℕ}
    (ve : (Block G M × Fin 2) ≃ Fin n)
    (slot : Block G M ≃ Fin B) (flip : Block G M → Bool)
    (b : Block G M) (z : Fin n) (hz : blockOf ve z ≠ b) :
    ordNat ve slot (Function.update flip b (!flip b)) z =
      ordNat ve slot flip z := by
  unfold ordNat bitVal
  rw [Function.update_of_ne hz]

lemma alt2_ord_iff_block_slots {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)} {B : ℕ}
    (ve : (Block G M × Fin 2) ≃ Fin n)
    (slot : Block G M ≃ Fin B) (flip : Block G M → Bool)
    {x1 x2 x3 x4 : Fin n}
    (h12 : blockOf ve x1 ≠ blockOf ve x2)
    (h13 : blockOf ve x1 ≠ blockOf ve x3)
    (h14 : blockOf ve x1 ≠ blockOf ve x4)
    (h23 : blockOf ve x2 ≠ blockOf ve x3)
    (h24 : blockOf ve x2 ≠ blockOf ve x4)
    (h34 : blockOf ve x3 ≠ blockOf ve x4) :
    Alt2 (ordOf ve slot flip x1) (ordOf ve slot flip x2)
        (ordOf ve slot flip x3) (ordOf ve slot flip x4) ↔
      Alt2 ((slot (blockOf ve x1)).val : ℤ)
        ((slot (blockOf ve x2)).val : ℤ)
        ((slot (blockOf ve x3)).val : ℤ)
        ((slot (blockOf ve x4)).val : ℤ) := by
  let k1 : ℤ := ((slot (blockOf ve x1)).val : ℤ)
  let k2 : ℤ := ((slot (blockOf ve x2)).val : ℤ)
  let k3 : ℤ := ((slot (blockOf ve x3)).val : ℤ)
  let k4 : ℤ := ((slot (blockOf ve x4)).val : ℤ)
  let b1 : ℤ := (bitVal flip (blockOf ve x1) (sideOf ve x1) : ℤ)
  let b2 : ℤ := (bitVal flip (blockOf ve x2) (sideOf ve x2) : ℤ)
  let b3 : ℤ := (bitVal flip (blockOf ve x3) (sideOf ve x3) : ℤ)
  let b4 : ℤ := (bitVal flip (blockOf ve x4) (sideOf ve x4) : ℤ)
  have hk12 : k1 ≠ k2 := by
    intro h
    dsimp [k1, k2] at h
    have hnat : (slot (blockOf ve x1)).val = (slot (blockOf ve x2)).val := by
      exact_mod_cast h
    exact h12 (slot.injective (Fin.ext hnat))
  have hk13 : k1 ≠ k3 := by
    intro h
    dsimp [k1, k3] at h
    have hnat : (slot (blockOf ve x1)).val = (slot (blockOf ve x3)).val := by
      exact_mod_cast h
    exact h13 (slot.injective (Fin.ext hnat))
  have hk14 : k1 ≠ k4 := by
    intro h
    dsimp [k1, k4] at h
    have hnat : (slot (blockOf ve x1)).val = (slot (blockOf ve x4)).val := by
      exact_mod_cast h
    exact h14 (slot.injective (Fin.ext hnat))
  have hk23 : k2 ≠ k3 := by
    intro h
    dsimp [k2, k3] at h
    have hnat : (slot (blockOf ve x2)).val = (slot (blockOf ve x3)).val := by
      exact_mod_cast h
    exact h23 (slot.injective (Fin.ext hnat))
  have hk24 : k2 ≠ k4 := by
    intro h
    dsimp [k2, k4] at h
    have hnat : (slot (blockOf ve x2)).val = (slot (blockOf ve x4)).val := by
      exact_mod_cast h
    exact h24 (slot.injective (Fin.ext hnat))
  have hk34 : k3 ≠ k4 := by
    intro h
    dsimp [k3, k4] at h
    have hnat : (slot (blockOf ve x3)).val = (slot (blockOf ve x4)).val := by
      exact_mod_cast h
    exact h34 (slot.injective (Fin.ext hnat))
  have hb1 : 0 ≤ b1 ∧ b1 ≤ 1 := by
    constructor
    · simp [b1]
    · dsimp [b1]
      exact_mod_cast bitVal_le_one flip (blockOf ve x1) (sideOf ve x1)
  have hb2 : 0 ≤ b2 ∧ b2 ≤ 1 := by
    constructor
    · simp [b2]
    · dsimp [b2]
      exact_mod_cast bitVal_le_one flip (blockOf ve x2) (sideOf ve x2)
  have hb3 : 0 ≤ b3 ∧ b3 ≤ 1 := by
    constructor
    · simp [b3]
    · dsimp [b3]
      exact_mod_cast bitVal_le_one flip (blockOf ve x3) (sideOf ve x3)
  have hb4 : 0 ≤ b4 ∧ b4 ≤ 1 := by
    constructor
    · simp [b4]
    · dsimp [b4]
      exact_mod_cast bitVal_le_one flip (blockOf ve x4) (sideOf ve x4)
  have h1 : ordOf ve slot flip x1 = 2 * k1 + b1 := by
    rw [ordOf_eq_ordNat]
    unfold ordNat
    dsimp [k1, b1]
  have h2 : ordOf ve slot flip x2 = 2 * k2 + b2 := by
    rw [ordOf_eq_ordNat]
    unfold ordNat
    dsimp [k2, b2]
  have h3 : ordOf ve slot flip x3 = 2 * k3 + b3 := by
    rw [ordOf_eq_ordNat]
    unfold ordNat
    dsimp [k3, b3]
  have h4 : ordOf ve slot flip x4 = 2 * k4 + b4 := by
    rw [ordOf_eq_ordNat]
    unfold ordNat
    dsimp [k4, b4]
  rw [h1, h2, h3, h4]
  exact alt2_affine_iff hb1 hb2 hb3 hb4 hk12 hk13 hk14 hk23 hk24 hk34

lemma blockOf_eq_iff_of_two {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)}
    (ve : (Block G M × Fin 2) ≃ Fin n)
    {b : Block G M} {u v : Fin n}
    (hu : blockOf ve u = b) (hv : blockOf ve v = b) (huv : u ≠ v)
    (z : Fin n) : blockOf ve z = b ↔ z = u ∨ z = v := by
  constructor
  · intro hz
    have hsne : sideOf ve u ≠ sideOf ve v := by
      intro h
      have hpair : ve.symm u = ve.symm v := Prod.ext (hu.trans hv.symm) h
      exact huv (ve.symm.injective hpair)
    have hneval : (sideOf ve u).val ≠ (sideOf ve v).val := by
      intro h; exact hsne (Fin.ext h)
    have hult := (sideOf ve u).isLt
    have hvlt := (sideOf ve v).isLt
    have hzlt := (sideOf ve z).isLt
    have hz01 : (sideOf ve z).val = 0 ∨ (sideOf ve z).val = 1 := by omega
    have hu01 : (sideOf ve u).val = 0 ∨ (sideOf ve u).val = 1 := by omega
    have hv01 : (sideOf ve v).val = 0 ∨ (sideOf ve v).val = 1 := by omega
    have hsides : sideOf ve z = sideOf ve u ∨ sideOf ve z = sideOf ve v := by
      rcases hz01 with hz0 | hz1 <;> rcases hu01 with hu0 | hu1 <;>
        rcases hv01 with hv0 | hv1
      · exfalso; exact hneval (by rw [hu0, hv0])
      · left; exact Fin.ext (by rw [hz0, hu0])
      · right; exact Fin.ext (by rw [hz0, hv0])
      · exfalso; exact hneval (by rw [hu1, hv1])
      · exfalso; exact hneval (by rw [hu0, hv0])
      · right; exact Fin.ext (by rw [hz1, hv1])
      · left; exact Fin.ext (by rw [hz1, hu1])
      · exfalso; exact hneval (by rw [hu1, hv1])
    rcases hsides with hs | hs
    · left
      apply ve.symm.injective
      exact Prod.ext (hz.trans hu.symm) hs
    · right
      apply ve.symm.injective
      exact Prod.ext (hz.trans hv.symm) hs
  · rintro (rfl | rfl)
    · exact hu
    · exact hv

lemma not_alt2_of_adjacent {a b c d : ℤ}
    (h : a - b = 1 ∨ b - a = 1) : ¬ Alt2 a b c d := by
  intro hAlt
  rcases h with h | h
  · rcases hAlt with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩ <;>
    simp only [min_def, max_def] at x1 x2 x3 <;>
    split_ifs at x1 x2 x3 <;> omega
  · rcases hAlt with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩ <;>
    simp only [min_def, max_def] at x1 x2 x3 <;>
    split_ifs at x1 x2 x3 <;> omega

lemma ordOf_same_block_diff_one {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)} {B : ℕ}
    (ve : (Block G M × Fin 2) ≃ Fin n)
    (slot : Block G M ≃ Fin B) (flip : Block G M → Bool)
    {x y : Fin n} (hxy : x ≠ y) (hb : blockOf ve x = blockOf ve y) :
    ordOf ve slot flip x - ordOf ve slot flip y = 1 ∨
    ordOf ve slot flip y - ordOf ve slot flip x = 1 := by
  have hsne : sideOf ve x ≠ sideOf ve y := by
    intro h
    have hpair : ve.symm x = ve.symm y := Prod.ext hb h
    exact hxy (ve.symm.injective hpair)
  have hneval : (sideOf ve x).val ≠ (sideOf ve y).val := by
    intro h; exact hsne (Fin.ext h)
  have hxlt := (sideOf ve x).isLt
  have hylt := (sideOf ve y).isLt
  have hx01 : (sideOf ve x).val = 0 ∨ (sideOf ve x).val = 1 := by omega
  have hy01 : (sideOf ve y).val = 0 ∨ (sideOf ve y).val = 1 := by omega
  have hbits : (bitVal flip (blockOf ve x) (sideOf ve x) = 0 ∧
      bitVal flip (blockOf ve x) (sideOf ve y) = 1) ∨
      (bitVal flip (blockOf ve x) (sideOf ve x) = 1 ∧
      bitVal flip (blockOf ve x) (sideOf ve y) = 0) := by
    rcases hx01 with hx0 | hx1 <;> rcases hy01 with hy0 | hy1
    · exfalso; exact hneval (by omega)
    · cases hf : flip (blockOf ve x)
      · left; unfold bitVal; simp [hf, hx0, hy1]
      · right; unfold bitVal; simp [hf, hx0, hy1]
    · cases hf : flip (blockOf ve x)
      · right; unfold bitVal; simp [hf, hx1, hy0]
      · left; unfold bitVal; simp [hf, hx1, hy0]
    · exfalso; exact hneval (by omega)
  have hxval : ordOf ve slot flip x =
      ((2 * (slot (blockOf ve x)).val +
        bitVal flip (blockOf ve x) (sideOf ve x) : ℕ) : ℤ) := by
    rw [ordOf_eq_ordNat]
    rfl
  have hyval : ordOf ve slot flip y =
      ((2 * (slot (blockOf ve y)).val +
        bitVal flip (blockOf ve y) (sideOf ve y) : ℕ) : ℤ) := by
    rw [ordOf_eq_ordNat]
    rfl
  rcases hbits with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right
    rw [hxval, hyval, ← hb, h1, h2]
    omega
  · left
    rw [hxval, hyval, ← hb, h1, h2]
    omega

lemma not_alt2_same_block {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)} {B : ℕ}
    (ve : (Block G M × Fin 2) ≃ Fin n)
    (slot : Block G M ≃ Fin B) (flip : Block G M → Bool)
    {x y z w : Fin n} (hxy : x ≠ y) (hb : blockOf ve x = blockOf ve y) :
    ¬ Alt2 (ordOf ve slot flip x) (ordOf ve slot flip y)
        (ordOf ve slot flip z) (ordOf ve slot flip w) :=
  not_alt2_of_adjacent (ordOf_same_block_diff_one ve slot flip hxy hb)

lemma arr_alt_update_flip_not {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)} {B : ℕ}
    (ve : (Block G M × Fin 2) ≃ Fin n)
    (slot : Block G M ≃ Fin B) (flip : Block G M → Bool)
    (e f : DrawingEdge G)
    (hdisj : e.val.1 ≠ f.val.1 ∧ e.val.1 ≠ f.val.2 ∧
      e.val.2 ≠ f.val.1 ∧ e.val.2 ≠ f.val.2)
    (b : Block G M) (u v : Fin n)
    (hu : u = e.val.1 ∨ u = e.val.2)
    (hv : v = f.val.1 ∨ v = f.val.2)
    (hbu : blockOf ve u = b) (hbv : blockOf ve v = b) (huv : u ≠ v)
    (hAlt : Alt2 (ordOf ve slot flip e.val.1) (ordOf ve slot flip e.val.2)
      (ordOf ve slot flip f.val.1) (ordOf ve slot flip f.val.2)) :
    ¬ Alt2 (ordOf ve slot (Function.update flip b (!flip b)) e.val.1)
      (ordOf ve slot (Function.update flip b (!flip b)) e.val.2)
      (ordOf ve slot (Function.update flip b (!flip b)) f.val.1)
      (ordOf ve slot (Function.update flip b (!flip b)) f.val.2) := by
  have hswap_u : ordOf ve slot (Function.update flip b (!flip b)) u =
      ordOf ve slot flip v := by
    rw [ordOf_eq_ordNat, ordOf_eq_ordNat]
    rw [(ordNat_update_flip_same_block ve slot flip b u v hbu hbv huv).1]
  have hswap_v : ordOf ve slot (Function.update flip b (!flip b)) v =
      ordOf ve slot flip u := by
    rw [ordOf_eq_ordNat, ordOf_eq_ordNat]
    rw [(ordNat_update_flip_same_block ve slot flip b u v hbu hbv huv).2]
  have hiff := blockOf_eq_iff_of_two ve hbu hbv huv
  have hsame : ∀ z : Fin n, z ≠ u → z ≠ v →
      ordOf ve slot (Function.update flip b (!flip b)) z =
        ordOf ve slot flip z := by
    intro z hzu hzv
    have hblock_ne : blockOf ve z ≠ b := by
      intro hz
      rcases hiff z |>.mp hz with h | h
      · exact hzu h
      · exact hzv h
    rw [ordOf_eq_ordNat, ordOf_eq_ordNat]
    rw [ordNat_update_flip_ne_block ve slot flip b z hblock_ne]
  have he12 : e.val.1 ≠ e.val.2 := ne_of_lt e.property.1
  have hf12 : f.val.1 ≠ f.val.2 := ne_of_lt f.property.1
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · subst u; subst v
    have hsame_e2 := hsame e.val.2 he12.symm hdisj.2.2.1
    have hsame_f2 := hsame f.val.2 hdisj.2.1.symm hf12.symm
    rw [hswap_u, hsame_e2, hswap_v, hsame_f2]
    exact (not_alt2_swap_cases hAlt).1
  · subst u; subst v
    have hsame_e2 := hsame e.val.2 he12.symm hdisj.2.2.2
    have hsame_f1 := hsame f.val.1 hdisj.1.symm hf12
    rw [hswap_u, hsame_e2, hsame_f1, hswap_v]
    exact (not_alt2_swap_cases hAlt).2.1
  · subst u; subst v
    have hsame_e1 := hsame e.val.1 he12 hdisj.1
    have hsame_f2 := hsame f.val.2 hdisj.2.2.2.symm hf12.symm
    rw [hsame_e1, hswap_u, hswap_v, hsame_f2]
    exact (not_alt2_swap_cases hAlt).2.2.1
  · subst u; subst v
    have hsame_e1 := hsame e.val.1 he12 hdisj.2.1
    have hsame_f1 := hsame f.val.1 hdisj.2.2.1.symm hf12
    rw [hsame_e1, hswap_u, hsame_f1, hswap_v]
    exact (not_alt2_swap_cases hAlt).2.2.2

lemma arr_alt_swap_slot_not {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)} {B : ℕ}
    (ve : (Block G M × Fin 2) ≃ Fin n)
    (slot : Block G M ≃ Fin B) (flip : Block G M → Bool)
    (e f : DrawingEdge G)
    (h12 : blockOf ve e.val.1 ≠ blockOf ve e.val.2)
    (h13 : blockOf ve e.val.1 ≠ blockOf ve f.val.1)
    (h14 : blockOf ve e.val.1 ≠ blockOf ve f.val.2)
    (h23 : blockOf ve e.val.2 ≠ blockOf ve f.val.1)
    (h24 : blockOf ve e.val.2 ≠ blockOf ve f.val.2)
    (h34 : blockOf ve f.val.1 ≠ blockOf ve f.val.2)
    (hAlt : Alt2 (ordOf ve slot flip e.val.1) (ordOf ve slot flip e.val.2)
      (ordOf ve slot flip f.val.1) (ordOf ve slot flip f.val.2)) :
    let sw : Block G M ≃ Block G M :=
      Equiv.swap (blockOf ve e.val.1) (blockOf ve f.val.1)
    ¬ Alt2 (ordOf ve (sw.trans slot) flip e.val.1)
      (ordOf ve (sw.trans slot) flip e.val.2)
      (ordOf ve (sw.trans slot) flip f.val.1)
      (ordOf ve (sw.trans slot) flip f.val.2) := by
  intro sw hnew
  let A := blockOf ve e.val.1
  let C := blockOf ve f.val.1
  have hold := (alt2_ord_iff_block_slots ve slot flip h12 h13 h14 h23 h24 h34).mp hAlt
  have hnew' := (alt2_ord_iff_block_slots ve (sw.trans slot) flip
    h12 h13 h14 h23 h24 h34).mp hnew
  have hA : ((sw.trans slot (blockOf ve e.val.1)).val : ℤ) =
      ((slot (blockOf ve f.val.1)).val : ℤ) := by
    rw [Equiv.trans_apply]
    change ((slot (sw A)).val : ℤ) = ((slot C).val : ℤ)
    rw [show sw A = C from by simp [sw, A, C, Equiv.swap_apply_left]]
  have hC : ((sw.trans slot (blockOf ve f.val.1)).val : ℤ) =
      ((slot (blockOf ve e.val.1)).val : ℤ) := by
    rw [Equiv.trans_apply]
    change ((slot (sw C)).val : ℤ) = ((slot A).val : ℤ)
    rw [show sw C = A from by simp [sw, A, C, Equiv.swap_apply_right]]
  have hB : ((sw.trans slot (blockOf ve e.val.2)).val : ℤ) =
      ((slot (blockOf ve e.val.2)).val : ℤ) := by
    rw [Equiv.trans_apply]
    have hneA : blockOf ve e.val.2 ≠ blockOf ve e.val.1 := h12.symm
    have hneC : blockOf ve e.val.2 ≠ blockOf ve f.val.1 := h23
    rw [show sw (blockOf ve e.val.2) = blockOf ve e.val.2 from by
      simp [sw, Equiv.swap_apply_def, hneA, hneC]]
  have hD : ((sw.trans slot (blockOf ve f.val.2)).val : ℤ) =
      ((slot (blockOf ve f.val.2)).val : ℤ) := by
    rw [Equiv.trans_apply]
    have hneA : blockOf ve f.val.2 ≠ blockOf ve e.val.1 := h14.symm
    have hneC : blockOf ve f.val.2 ≠ blockOf ve f.val.1 := h34.symm
    rw [show sw (blockOf ve f.val.2) = blockOf ve f.val.2 from by
      simp [sw, Equiv.swap_apply_def, hneA, hneC]]
  rw [hA, hB, hC, hD] at hnew'
  exact not_alt2_swap hold hnew'

lemma toggle_flip_injective {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)} (b : Block G M) :
    Function.Injective (fun f : Block G M → Bool =>
      Function.update f b (!f b)) := by
  intro f g h
  funext z
  by_cases hz : z = b
  · subst z
    have hb := congrFun h b
    simp only [Function.update_self] at hb
    cases hf : f b <;> cases hg : g b <;> simp_all
  · have hz' := congrFun h z
    simpa [Function.update_of_ne hz] using hz'

lemma arr_half_card_le {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)} {B : ℕ}
    (ve : (Block G M × Fin 2) ≃ Fin n)
    (e f : DrawingEdge G)
    (hdisj : e.val.1 ≠ f.val.1 ∧ e.val.1 ≠ f.val.2 ∧
      e.val.2 ≠ f.val.1 ∧ e.val.2 ≠ f.val.2) :
    2 * (Finset.univ.filter (fun arr :
      (Block G M ≃ Fin B) × (Block G M → Bool) =>
        Alt2 (ordOf ve arr.1 arr.2 e.val.1) (ordOf ve arr.1 arr.2 e.val.2)
          (ordOf ve arr.1 arr.2 f.val.1) (ordOf ve arr.1 arr.2 f.val.2))).card ≤
      Fintype.card ((Block G M ≃ Fin B) × (Block G M → Bool)) := by
  classical
  let P : ((Block G M ≃ Fin B) × (Block G M → Bool)) → Prop :=
    fun arr => Alt2 (ordOf ve arr.1 arr.2 e.val.1)
      (ordOf ve arr.1 arr.2 e.val.2)
      (ordOf ve arr.1 arr.2 f.val.1)
      (ordOf ve arr.1 arr.2 f.val.2)
  by_cases he_int : blockOf ve e.val.1 = blockOf ve e.val.2
  · have hP : ∀ arr, ¬ P arr := by
      intro arr
      exact not_alt2_same_block ve arr.1 arr.2 (ne_of_lt e.property.1) he_int
    have hzero : (Finset.univ.filter P).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      exact hP x hx
    rw [hzero]
    simp
  · by_cases hf_int : blockOf ve f.val.1 = blockOf ve f.val.2
    · have hP : ∀ arr, ¬ P arr := by
        intro arr harr
        have hswap : Alt2 (ordOf ve arr.1 arr.2 f.val.1)
            (ordOf ve arr.1 arr.2 f.val.2)
            (ordOf ve arr.1 arr.2 e.val.1)
            (ordOf ve arr.1 arr.2 e.val.2) :=
          (alt2_pair_comm).mp harr
        exact not_alt2_same_block ve arr.1 arr.2
          (ne_of_lt f.property.1) hf_int hswap
      have hzero : (Finset.univ.filter P).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ hx
        exact hP x hx
      rw [hzero]
      simp
    · by_cases hsh : ∃ (u : Fin n), (u = e.val.1 ∨ u = e.val.2) ∧
          ∃ (v : Fin n), (v = f.val.1 ∨ v = f.val.2) ∧
            blockOf ve u = blockOf ve v
      · obtain ⟨u, hu, v, hv, hbuv⟩ := hsh
        have huv : u ≠ v := by
          intro h
          rcases hu with hu | hu <;> rcases hv with hv | hv
          · exact hdisj.1 (hu.symm.trans (h.trans hv))
          · exact hdisj.2.1 (hu.symm.trans (h.trans hv))
          · exact hdisj.2.2.1 (hu.symm.trans (h.trans hv))
          · exact hdisj.2.2.2 (hu.symm.trans (h.trans hv))
        let b : Block G M := blockOf ve u
        let T : ((Block G M ≃ Fin B) × (Block G M → Bool)) → _ :=
          fun arr => (arr.1, Function.update arr.2 b (!arr.2 b))
        have hTinj : Function.Injective T := by
          intro x y hxy
          have hfst := congrArg Prod.fst hxy
          have hsnd := congrArg Prod.snd hxy
          exact Prod.ext hfst (toggle_flip_injective b hsnd)
        have hmap : ∀ x, P x → ¬ P (T x) := by
          intro x hx
          exact arr_alt_update_flip_not ve x.1 x.2 e f hdisj b u v hu hv
            rfl hbuv.symm huv hx
        exact half_card_of_injection P T hTinj hmap
      · have h12 : blockOf ve e.val.1 ≠ blockOf ve e.val.2 := he_int
        have h34 : blockOf ve f.val.1 ≠ blockOf ve f.val.2 := hf_int
        have h13 : blockOf ve e.val.1 ≠ blockOf ve f.val.1 := by
          intro h
          exact hsh ⟨e.val.1, Or.inl rfl, f.val.1, Or.inl rfl, h⟩
        have h14 : blockOf ve e.val.1 ≠ blockOf ve f.val.2 := by
          intro h
          exact hsh ⟨e.val.1, Or.inl rfl, f.val.2, Or.inr rfl, h⟩
        have h23 : blockOf ve e.val.2 ≠ blockOf ve f.val.1 := by
          intro h
          exact hsh ⟨e.val.2, Or.inr rfl, f.val.1, Or.inl rfl, h⟩
        have h24 : blockOf ve e.val.2 ≠ blockOf ve f.val.2 := by
          intro h
          exact hsh ⟨e.val.2, Or.inr rfl, f.val.2, Or.inr rfl, h⟩
        let sw : Block G M ≃ Block G M :=
          Equiv.swap (blockOf ve e.val.1) (blockOf ve f.val.1)
        let T : ((Block G M ≃ Fin B) × (Block G M → Bool)) → _ :=
          fun arr => (sw.trans arr.1, arr.2)
        have htrans_inj : Function.Injective
            (fun s : Block G M ≃ Fin B => sw.trans s) := by
          intro s t hst
          apply Equiv.ext
          intro c
          have hc := congrArg
            (fun g : Block G M ≃ Fin B => g (sw.symm c)) hst
          simpa [Equiv.trans_apply] using hc
        have hTinj : Function.Injective T := by
          intro x y hxy
          have hfst := htrans_inj (congrArg Prod.fst hxy)
          have hsnd := congrArg Prod.snd hxy
          exact Prod.ext hfst hsnd
        have hmap : ∀ x, P x → ¬ P (T x) := by
          intro x hx
          exact arr_alt_swap_slot_not ve x.1 x.2 e f
            h12 h13 h14 h23 h24 h34 hx
        exact half_card_of_injection P T hTinj hmap

lemma page_same_half {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    2 * (Finset.univ.filter (fun pg : Fin m → Bool => pg i = pg j)).card ≤
      Fintype.card (Fin m → Bool) := by
  classical
  refine half_card_of_injection (fun pg : Fin m → Bool => pg i = pg j)
    (fun pg => Function.update pg i (!pg i)) ?hinj ?hmap
  · intro f g h
    funext z
    by_cases hz : z = i
    · subst z
      have hb := congrFun h i
      simp only [Function.update_self] at hb
      cases hf : f i <;> cases hg : g i <;> simp_all
    · have hb := congrFun h z
      simpa [Function.update_of_ne hz] using hb
  · intro pg hpg hT
    simp only [Function.update_self] at hT
    rw [Function.update_of_ne (Ne.symm hij)] at hT
    rw [hpg] at hT
    cases hp : pg i <;> simp_all

lemma exists_arr_page_small {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)} {B m : ℕ}
    (ve : (Block G M × Fin 2) ≃ Fin n)
    (ixE : DrawingEdge G ≃ Fin m)
    (Ppair : Finset (Fin m × Fin m))
    (hgood : ∀ p ∈ Ppair, p.1 ≠ p.2 ∧
      (ixE.symm p.1).val.1 ≠ (ixE.symm p.2).val.1 ∧
      (ixE.symm p.1).val.1 ≠ (ixE.symm p.2).val.2 ∧
      (ixE.symm p.1).val.2 ≠ (ixE.symm p.2).val.1 ∧
      (ixE.symm p.1).val.2 ≠ (ixE.symm p.2).val.2)
    (hPcard : Ppair.card ≤ 47)
    (hArrPos : 0 < Fintype.card
      ((Block G M ≃ Fin B) × (Block G M → Bool))) :
    ∃ arr : (Block G M ≃ Fin B) × (Block G M → Bool),
      ∃ pg : Fin m → Bool,
        (Ppair.filter (fun p =>
          Alt2 (ordOf ve arr.1 arr.2 (ixE.symm p.1).val.1)
            (ordOf ve arr.1 arr.2 (ixE.symm p.1).val.2)
            (ordOf ve arr.1 arr.2 (ixE.symm p.2).val.1)
            (ordOf ve arr.1 arr.2 (ixE.symm p.2).val.2) ∧
          pg p.1 = pg p.2)).card ≤ 11 := by
  classical
  let Arr := (Block G M ≃ Fin B) × (Block G M → Bool)
  let Page := Fin m → Bool
  let altArr : Fin m × Fin m → Finset Arr := fun p =>
    Finset.univ.filter (fun arr : Arr =>
      Alt2 (ordOf ve arr.1 arr.2 (ixE.symm p.1).val.1)
        (ordOf ve arr.1 arr.2 (ixE.symm p.1).val.2)
        (ordOf ve arr.1 arr.2 (ixE.symm p.2).val.1)
        (ordOf ve arr.1 arr.2 (ixE.symm p.2).val.2))
  let pageEq : Fin m × Fin m → Finset Page := fun p =>
    Finset.univ.filter (fun pg : Page => pg p.1 = pg p.2)
  let cond : Fin m × Fin m → Arr × Page → Prop := fun p ω =>
    Alt2 (ordOf ve ω.1.1 ω.1.2 (ixE.symm p.1).val.1)
      (ordOf ve ω.1.1 ω.1.2 (ixE.symm p.1).val.2)
      (ordOf ve ω.1.1 ω.1.2 (ixE.symm p.2).val.1)
      (ordOf ve ω.1.1 ω.1.2 (ixE.symm p.2).val.2) ∧
    ω.2 p.1 = ω.2 p.2
  let crossCount : Arr × Page → ℕ := fun ω =>
    (Ppair.filter (fun p => cond p ω)).card
  have hfour : ∀ p ∈ Ppair,
      4 * ((altArr p).card * (pageEq p).card) ≤
        Fintype.card Arr * Fintype.card Page := by
    intro p hp
    obtain ⟨hne, h12, h13, h23, h24⟩ := hgood p hp
    have hdisj : (ixE.symm p.1).val.1 ≠ (ixE.symm p.2).val.1 ∧
        (ixE.symm p.1).val.1 ≠ (ixE.symm p.2).val.2 ∧
        (ixE.symm p.1).val.2 ≠ (ixE.symm p.2).val.1 ∧
        (ixE.symm p.1).val.2 ≠ (ixE.symm p.2).val.2 :=
      ⟨h12, h13, h23, h24⟩
    have ha := arr_half_card_le (B := B) ve (ixE.symm p.1) (ixE.symm p.2) hdisj
    have hpg := page_same_half hne
    calc 4 * ((altArr p).card * (pageEq p).card)
        = (2 * (altArr p).card) * (2 * (pageEq p).card) := by ring
      _ ≤ Fintype.card Arr * Fintype.card Page := Nat.mul_le_mul ha hpg
  have hsum : ∑ ω : Arr × Page, crossCount ω =
      ∑ p ∈ Ppair, (altArr p).card * (pageEq p).card := by
    have hstep1 : ∀ ω : Arr × Page, crossCount ω =
        ∑ p ∈ Ppair, (if cond p ω then (1 : ℕ) else 0) := by
      intro ω
      dsimp [crossCount]
      rw [Finset.card_filter]
    calc ∑ ω : Arr × Page, crossCount ω
        = ∑ ω : Arr × Page,
            ∑ p ∈ Ppair, (if cond p ω then (1 : ℕ) else 0) := by
          apply Finset.sum_congr rfl
          intro ω _
          exact hstep1 ω
      _ = ∑ p ∈ Ppair,
            ∑ ω : Arr × Page, (if cond p ω then (1 : ℕ) else 0) := by
          rw [Finset.sum_comm]
      _ = ∑ p ∈ Ppair, (altArr p).card * (pageEq p).card := by
          apply Finset.sum_congr rfl
          intro p _
          rw [Fintype.sum_prod_type]
          have hinner : ∀ arr : Arr,
              ∑ pg : Page, (if cond p (arr, pg) then (1 : ℕ) else 0) =
                if Alt2 (ordOf ve arr.1 arr.2 (ixE.symm p.1).val.1)
                    (ordOf ve arr.1 arr.2 (ixE.symm p.1).val.2)
                    (ordOf ve arr.1 arr.2 (ixE.symm p.2).val.1)
                    (ordOf ve arr.1 arr.2 (ixE.symm p.2).val.2)
                  then (pageEq p).card else 0 := by
            intro arr
            by_cases hAlt : Alt2 (ordOf ve arr.1 arr.2 (ixE.symm p.1).val.1)
                (ordOf ve arr.1 arr.2 (ixE.symm p.1).val.2)
                (ordOf ve arr.1 arr.2 (ixE.symm p.2).val.1)
                (ordOf ve arr.1 arr.2 (ixE.symm p.2).val.2)
            · have hsum_eq :
                  ∑ pg : Page, (if cond p (arr, pg) then (1 : ℕ) else 0) =
                    ∑ pg : Page,
                      (if pg p.1 = pg p.2 then (1 : ℕ) else 0) := by
                apply Finset.sum_congr rfl
                intro pg _
                by_cases hh : pg p.1 = pg p.2
                · have hc : cond p (arr, pg) := ⟨hAlt, hh⟩
                  simp [hc, hh]
                · have hc : ¬ cond p (arr, pg) := fun h => hh h.2
                  simp [hc, hh]
              rw [hsum_eq, if_pos hAlt]
              unfold pageEq
              rw [Finset.card_filter]
            · have hfalse : ∀ pg : Page, ¬ cond p (arr, pg) :=
                fun pg hc => hAlt hc.1
              rw [if_neg hAlt]
              simp [hfalse]
          rw [Finset.sum_congr rfl (fun arr _ => hinner arr)]
          have houter : ∑ arr : Arr,
              (if Alt2 (ordOf ve arr.1 arr.2 (ixE.symm p.1).val.1)
                  (ordOf ve arr.1 arr.2 (ixE.symm p.1).val.2)
                  (ordOf ve arr.1 arr.2 (ixE.symm p.2).val.1)
                  (ordOf ve arr.1 arr.2 (ixE.symm p.2).val.2)
                then (pageEq p).card else 0) =
              (altArr p).card * (pageEq p).card := by
            have hcard : (altArr p).card =
                ∑ arr : Arr,
                  (if Alt2 (ordOf ve arr.1 arr.2 (ixE.symm p.1).val.1)
                      (ordOf ve arr.1 arr.2 (ixE.symm p.1).val.2)
                      (ordOf ve arr.1 arr.2 (ixE.symm p.2).val.1)
                      (ordOf ve arr.1 arr.2 (ixE.symm p.2).val.2)
                    then (1 : ℕ) else 0) := by
              unfold altArr
              rw [Finset.card_filter]
            rw [hcard, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro arr _
            by_cases hAlt : Alt2 (ordOf ve arr.1 arr.2 (ixE.symm p.1).val.1)
                (ordOf ve arr.1 arr.2 (ixE.symm p.1).val.2)
                (ordOf ve arr.1 arr.2 (ixE.symm p.2).val.1)
                (ordOf ve arr.1 arr.2 (ixE.symm p.2).val.2)
            · simp [hAlt]
            · simp [hAlt]
          exact houter
  have hsum_bound : 4 * ∑ ω : Arr × Page, crossCount ω ≤
      Ppair.card * (Fintype.card Arr * Fintype.card Page) := by
    rw [hsum]
    calc 4 * ∑ p ∈ Ppair, (altArr p).card * (pageEq p).card
        = ∑ p ∈ Ppair, 4 * ((altArr p).card * (pageEq p).card) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ _p ∈ Ppair,
            (Fintype.card Arr * Fintype.card Page) :=
          Finset.sum_le_sum hfour
      _ = Ppair.card * (Fintype.card Arr * Fintype.card Page) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hPagePos : 0 < Fintype.card Page := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨fun _ => false⟩
  have hΩpos : 0 < Fintype.card Arr * Fintype.card Page :=
    Nat.mul_pos hArrPos hPagePos
  by_contra hno
  push_neg at hno
  have hge : ∀ ω : Arr × Page, 12 ≤ crossCount ω := by
    intro ω
    dsimp [crossCount, cond]
    have h := hno ω.1 ω.2
    omega
  have hsum_ge : 12 * Fintype.card (Arr × Page) ≤
      ∑ ω : Arr × Page, crossCount ω := by
    calc 12 * Fintype.card (Arr × Page)
        = ∑ _ω : Arr × Page, (12 : ℕ) := by
          simp [Finset.sum_const, mul_comm]
      _ ≤ ∑ ω : Arr × Page, crossCount ω :=
          Finset.sum_le_sum (fun ω _ => hge ω)
  have htotal : Fintype.card (Arr × Page) =
      Fintype.card Arr * Fintype.card Page := Fintype.card_prod _ _
  have hcontr : 48 * (Fintype.card Arr * Fintype.card Page) ≤
      Ppair.card * (Fintype.card Arr * Fintype.card Page) := by
    calc 48 * (Fintype.card Arr * Fintype.card Page)
        = 4 * (12 * Fintype.card (Arr × Page)) := by
          rw [htotal]; ring
      _ ≤ 4 * ∑ ω : Arr × Page, crossCount ω :=
          Nat.mul_le_mul_left 4 hsum_ge
      _ ≤ Ppair.card * (Fintype.card Arr * Fintype.card Page) := hsum_bound
  have hlt : Ppair.card * (Fintype.card Arr * Fintype.card Page) <
      48 * (Fintype.card Arr * Fintype.card Page) := by
    have hltc : Ppair.card < 48 := by omega
    exact Nat.mul_lt_mul_of_pos_right hltc hΩpos
  exact (not_lt_of_ge hcontr) hlt

def DisjEnds {n : ℕ} {G : SimpleGraph (Fin n)} (e f : DrawingEdge G) : Prop :=
  e.val.1 ≠ f.val.1 ∧ e.val.1 ≠ f.val.2 ∧
  e.val.2 ≠ f.val.1 ∧ e.val.2 ≠ f.val.2

def BadPairFor {n : ℕ} {G : SimpleGraph (Fin n)}
    (M : Finset (DrawingEdge G)) {m : ℕ}
    (ixE : DrawingEdge G ≃ Fin m) (v : Fin n) (p : Fin m × Fin m) : Prop :=
  p.1 < p.2 ∧ ixE.symm p.1 ∉ M ∧ ixE.symm p.2 ∉ M ∧
  ¬ DisjEnds (ixE.symm p.1) (ixE.symm p.2) ∧
  (v = (ixE.symm p.1).val.1 ∨ v = (ixE.symm p.1).val.2) ∧
  (v = (ixE.symm p.2).val.1 ∨ v = (ixE.symm p.2).val.2)

lemma mem_endpoints_eq_of_cases {n : ℕ} {G : SimpleGraph (Fin n)}
    {e : DrawingEdge G} {v p w : Fin n}
    (hv : v = e.val.1 ∨ v = e.val.2) (hp : p = e.val.1 ∨ p = e.val.2)
    (hvp : v ≠ p) (hw : w = e.val.1 ∨ w = e.val.2) :
    w = v ∨ w = p := by
  rcases hv with hv | hv <;> rcases hp with hp | hp
  · exfalso; exact hvp (hv.trans hp.symm)
  · rcases hw with hw | hw
    · left; exact hw.trans hv.symm
    · right; exact hw.trans hp.symm
  · rcases hw with hw | hw
    · right; exact hw.trans hp.symm
    · left; exact hw.trans hv.symm
  · exfalso; exact hvp (hv.trans hp.symm)

lemma exists_two_other_neighbors {n : ℕ} {G : SimpleGraph (Fin n)}
    {v p : Fin n} (hadj : G.Adj v p) (hdeg : G.degree v = 3) :
    ∃ w1 w2 : Fin n, w1 ≠ w2 ∧ G.Adj v w1 ∧ G.Adj v w2 ∧
      w1 ≠ p ∧ w2 ≠ p := by
  classical
  have hp_mem : p ∈ G.neighborFinset v := by
    rw [SimpleGraph.mem_neighborFinset]
    exact hadj
  have herase : ((G.neighborFinset v).erase p).card = 2 := by
    rw [Finset.card_erase_of_mem hp_mem,
      SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨w1, w2, hne, hset⟩ := Finset.card_eq_two.mp herase
  have hw1mem : w1 ∈ (G.neighborFinset v).erase p := by
    rw [hset]; simp
  have hw2mem : w2 ∈ (G.neighborFinset v).erase p := by
    rw [hset]; simp
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw1mem hw2mem
  exact ⟨w1, w2, hne, hw1mem.2, hw2mem.2, hw1mem.1, hw2mem.1⟩

lemma covered_vertex_has_badPair {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)} {m : ℕ}
    (ixE : DrawingEdge G ≃ Fin m) (hM : IsMatch G M)
    (hreg : G.IsRegularOfDegree 3) {v : Fin n}
    (hv : v ∈ coveredFinset G M) :
    ∃ p : Fin m × Fin m, BadPairFor M ixE v p := by
  classical
  have hcov : IsCovered G M v := (mem_coveredFinset G).mp hv
  obtain ⟨e, heM, hve⟩ := hcov
  let mate : Fin n := if v = e.val.1 then e.val.2 else e.val.1
  have hmate : mate = e.val.1 ∨ mate = e.val.2 := by
    by_cases hv1 : v = e.val.1
    · right; simp [mate, hv1]
    · left; have hv2 : v = e.val.2 := by
        rcases hve with h | h
        · exact absurd h hv1
        · exact h
      simp [mate, hv1]
  have hadj : G.Adj v mate := by
    by_cases hv1 : v = e.val.1
    · have hm : mate = e.val.2 := by simp [mate, hv1]
      rw [hm, hv1]
      exact e.property.2
    · have hv2 : v = e.val.2 := by
        rcases hve with h | h
        · exact absurd h hv1
        · exact h
      have hm : mate = e.val.1 := by simp [mate, hv1]
      rw [hm, hv2]
      exact e.property.2.symm
  have hvm : v ≠ mate := G.ne_of_adj hadj
  have hdeg : G.degree v = 3 := hreg.degree_eq v
  obtain ⟨w1, w2, hw12, hvw1, hvw2, hw1m, hw2m⟩ :=
    exists_two_other_neighbors hadj hdeg
  let q1 : DrawingEdge G := edgeOfAdj G hvw1 (G.ne_of_adj hvw1)
  let q2 : DrawingEdge G := edgeOfAdj G hvw2 (G.ne_of_adj hvw2)
  have hq1_v : v = q1.val.1 ∨ v = q1.val.2 := by
    simpa [q1] using edgeOfAdj_u G hvw1 (G.ne_of_adj hvw1)
  have hq1_w1 : w1 = q1.val.1 ∨ w1 = q1.val.2 := by
    simpa [q1] using edgeOfAdj_v G hvw1 (G.ne_of_adj hvw1)
  have hq2_v : v = q2.val.1 ∨ v = q2.val.2 := by
    simpa [q2] using edgeOfAdj_u G hvw2 (G.ne_of_adj hvw2)
  have hq2_w2 : w2 = q2.val.1 ∨ w2 = q2.val.2 := by
    simpa [q2] using edgeOfAdj_v G hvw2 (G.ne_of_adj hvw2)
  have hq1_notM : q1 ∉ M := by
    intro hq1M
    have heq : q1 = e := match_eq_of_share G hM hq1M heM hq1_v hve
    have hw1e : w1 = e.val.1 ∨ w1 = e.val.2 := by
      rcases hq1_w1 with h | h
      · left; rw [h]; exact congrArg (fun x : DrawingEdge G => x.val.1) heq
      · right; rw [h]; exact congrArg (fun x : DrawingEdge G => x.val.2) heq
    have hw1vp := mem_endpoints_eq_of_cases hve hmate hvm hw1e
    rcases hw1vp with h | h
    · exact (G.ne_of_adj hvw1).symm h
    · exact hw1m h
  have hq2_notM : q2 ∉ M := by
    intro hq2M
    have heq : q2 = e := match_eq_of_share G hM hq2M heM hq2_v hve
    have hw2e : w2 = e.val.1 ∨ w2 = e.val.2 := by
      rcases hq2_w2 with h | h
      · left; rw [h]; exact congrArg (fun x : DrawingEdge G => x.val.1) heq
      · right; rw [h]; exact congrArg (fun x : DrawingEdge G => x.val.2) heq
    have hw2vp := mem_endpoints_eq_of_cases hve hmate hvm hw2e
    rcases hw2vp with h | h
    · exact (G.ne_of_adj hvw2).symm h
    · exact hw2m h
  have hq12 : q1 ≠ q2 := by
    intro hqeq
    have hw1q2 : w1 = q2.val.1 ∨ w1 = q2.val.2 := by
      rcases hq1_w1 with h | h
      · left; rw [h]; exact congrArg (fun x : DrawingEdge G => x.val.1) hqeq
      · right; rw [h]; exact congrArg (fun x : DrawingEdge G => x.val.2) hqeq
    have hw1vp := mem_endpoints_eq_of_cases hq2_v hq2_w2
      (G.ne_of_adj hvw2) hw1q2
    rcases hw1vp with h | h
    · exact (G.ne_of_adj hvw1).symm h
    · exact hw12 h
  have hi12 : ixE q1 ≠ ixE q2 := fun h => hq12 (ixE.injective h)
  let p : Fin m × Fin m :=
    if ixE q1 < ixE q2 then (ixE q1, ixE q2) else (ixE q2, ixE q1)
  have hp_lt : p.1 < p.2 := by
    dsimp [p]
    split_ifs with hlt
    · exact hlt
    · exact lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hi12)
  have hp_left : ixE.symm p.1 = q1 ∨ ixE.symm p.1 = q2 := by
    dsimp [p]
    split_ifs
    · left; simp
    · right; simp
  have hp_right : ixE.symm p.2 = q1 ∨ ixE.symm p.2 = q2 := by
    dsimp [p]
    split_ifs
    · right; simp
    · left; simp
  have hp1_notM : ixE.symm p.1 ∉ M := by
    rcases hp_left with h | h <;> rw [h] <;> assumption
  have hp2_notM : ixE.symm p.2 ∉ M := by
    rcases hp_right with h | h <;> rw [h] <;> assumption
  have hp_v_left : v = (ixE.symm p.1).val.1 ∨
      v = (ixE.symm p.1).val.2 := by
    rcases hp_left with h | h
    · rw [h]; exact hq1_v
    · rw [h]; exact hq2_v
  have hp_v_right : v = (ixE.symm p.2).val.1 ∨
      v = (ixE.symm p.2).val.2 := by
    rcases hp_right with h | h
    · rw [h]; exact hq1_v
    · rw [h]; exact hq2_v
  have hp_not_disj : ¬ DisjEnds (ixE.symm p.1) (ixE.symm p.2) := by
    intro hd
    rcases hp_v_left with h1 | h1 <;> rcases hp_v_right with h2 | h2
    · exact hd.1 (h1.symm.trans h2)
    · exact hd.2.1 (h1.symm.trans h2)
    · exact hd.2.2.1 (h1.symm.trans h2)
    · exact hd.2.2.2 (h1.symm.trans h2)
  refine ⟨p, hp_lt, hp1_notM, hp2_notM, hp_not_disj, hp_v_left, hp_v_right⟩

noncomputable def badPair {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)} {m : ℕ}
    (ixE : DrawingEdge G ≃ Fin m) (hM : IsMatch G M)
    (hreg : G.IsRegularOfDegree 3)
    (v : {v : Fin n // v ∈ coveredFinset G M}) : Fin m × Fin m :=
  Classical.choose (covered_vertex_has_badPair ixE hM hreg v.property)

lemma badPair_spec {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)} {m : ℕ}
    (ixE : DrawingEdge G ≃ Fin m) (hM : IsMatch G M)
    (hreg : G.IsRegularOfDegree 3)
    (v : {v : Fin n // v ∈ coveredFinset G M}) :
    BadPairFor M ixE v.val (badPair ixE hM hreg v) :=
  Classical.choose_spec (covered_vertex_has_badPair ixE hM hreg v.property)

lemma badPair_injective {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)} {m : ℕ}
    (ixE : DrawingEdge G ≃ Fin m) (hM : IsMatch G M)
    (hreg : G.IsRegularOfDegree 3) :
    Function.Injective (badPair (M := M) ixE hM hreg) := by
  intro v w hvw
  apply Subtype.ext
  by_contra hne
  let p := badPair ixE hM hreg v
  have hvw' : badPair ixE hM hreg w = p := hvw.symm
  have hv_spec := badPair_spec (M := M) ixE hM hreg v
  have hw_spec := badPair_spec (M := M) ixE hM hreg w
  rw [hvw'] at hw_spec
  obtain ⟨hlt, _, _, _, hv_a, hv_b⟩ := hv_spec
  obtain ⟨_, _, _, _, hw_a, hw_b⟩ := hw_spec
  have hvals : v.val ≠ w.val := hne
  let a := ixE.symm p.1
  let b := ixE.symm p.2
  have hab : a = b := by
    exact edge_eq_of_two_vertices (G := G) hvals hv_a hw_a hv_b hw_b
  have hp12 : p.1 = p.2 := by
    have h := congrArg (fun e : DrawingEdge G => ixE e) hab
    simpa [a, b] using h
  exact (ne_of_lt hlt) hp12

lemma disjoint_pairs_card_le {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Finset (DrawingEdge G)} {m r : ℕ}
    (ixE : DrawingEdge G ≃ Fin m) (hM : IsMatch G M)
    (hreg : G.IsRegularOfDegree 3) (hMcard : M.card = r)
    (hm : m = 3 * r + 3) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    let Eidx : Finset (Fin m) :=
      Finset.univ \ M.image (fun e : DrawingEdge G => ixE e)
    let Ppair : Finset (Fin m × Fin m) :=
      (Eidx ×ˢ Eidx).filter (fun p =>
        p.1 < p.2 ∧ DisjEnds (ixE.symm p.1) (ixE.symm p.2))
    Ppair.card ≤ 47 := by
  classical
  intro Eidx Ppair
  let Mimg : Finset (Fin m) := M.image (fun e : DrawingEdge G => ixE e)
  have hMimg : Mimg.card = r := by
    dsimp [Mimg]
    rw [Finset.card_image_of_injective _ (fun a b h => ixE.injective h), hMcard]
  have hEcard : Eidx.card = 2 * r + 3 := by
    dsimp [Eidx, Mimg]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    rw [Finset.card_univ, Fintype.card_fin]
    have hrimg : (M.image (fun e : DrawingEdge G => ixE e)).card = r := by
      rw [Finset.card_image_of_injective _ (fun a b h => ixE.injective h), hMcard]
    rw [hrimg]
    omega
  let Total : Finset (Fin m × Fin m) :=
    (Eidx ×ˢ Eidx).filter (fun p => p.1 < p.2)
  have hPpair_eq : Ppair = Total.filter
      (fun p => DisjEnds (ixE.symm p.1) (ixE.symm p.2)) := by
    dsimp [Ppair, Total]
    ext p
    simp [and_assoc]
  have hTotalCard : Total.card = (2 * r + 3).choose 2 := by
    dsimp [Total]
    rw [show ((Eidx ×ˢ Eidx).filter (fun p : Fin m × Fin m => p.1 < p.2)).card =
        Eidx.card.choose 2 from Finset.card_product_filter_lt (s := Eidx)]
    rw [hEcard]
  let bad : {v : Fin n // v ∈ coveredFinset G M} → Fin m × Fin m :=
    badPair (M := M) ixE hM hreg
  let BadImg : Finset (Fin m × Fin m) := Finset.univ.image bad
  have hBadCard : BadImg.card = 2 * r := by
    dsimp [BadImg]
    rw [Finset.card_image_of_injective _ (badPair_injective (M := M) ixE hM hreg)]
    rw [Finset.card_attach, coveredFinset_card G hM, hMcard]
  have hnotimg : ∀ i : Fin m, ixE.symm i ∉ M →
      i ∉ M.image (fun e : DrawingEdge G => ixE e) := by
    intro i hi hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨e, he, hie⟩ := hmem
    apply hi
    have : ixE.symm i = e := by
      rw [← hie]
      simp
    rw [this]
    exact he
  have hBadSub : BadImg ⊆ Total \ Ppair := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨v, _, rfl⟩ := hp
    have hvspec := badPair_spec (M := M) ixE hM hreg v
    obtain ⟨hlt, h1M, h2M, hnotdisj, _, _⟩ := hvspec
    have h1E : (bad v).1 ∈ Eidx := by
      dsimp [Eidx]
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_univ _, hnotimg _ h1M⟩
    have h2E : (bad v).2 ∈ Eidx := by
      dsimp [Eidx]
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_univ _, hnotimg _ h2M⟩
    have hTot : bad v ∈ Total := by
      dsimp [Total]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h1E, h2E⟩, hlt⟩
    have hNotP : bad v ∉ Ppair := by
      intro hP
      have hD : DisjEnds (ixE.symm (bad v).1)
          (ixE.symm (bad v).2) := by
        have hmem := Finset.mem_filter.mp hP
        exact hmem.2.2
      exact hnotdisj hD
    exact Finset.mem_sdiff.mpr ⟨hTot, hNotP⟩
  have hPsub : Ppair ⊆ Total := by
    intro p hp
    rw [hPpair_eq] at hp
    exact (Finset.mem_filter.mp hp).1
  have hsplit := Finset.card_sdiff_add_card_eq_card hPsub
  have hBadLe := Finset.card_le_card hBadSub
  have hsum : Ppair.card + 2 * r ≤ (2 * r + 3).choose 2 := by
    omega
  rw [Nat.choose_two_right] at hsum
  interval_cases r <;> norm_num at hsum ⊢ <;> omega

lemma not_alt2_of_endpoint_eq {a b c d : ℤ}
    (h : a = c ∨ a = d ∨ b = c ∨ b = d) : ¬ Alt2 a b c d := by
  intro hA
  rcases h with h | h | h | h <;> rw [h] at hA <;>
    unfold Alt2 at hA <;>
    simp only [min_def, max_def] at hA <;>
    split_ifs at hA <;> omega

lemma edge_eq_of_ord_minmax_eq {n : ℕ} {G : SimpleGraph (Fin n)}
    (ord : Fin n ↪ ℤ) {e f : DrawingEdge G}
    (hmin : min (ord e.val.1) (ord e.val.2) =
      min (ord f.val.1) (ord f.val.2))
    (hmax : max (ord e.val.1) (ord e.val.2) =
      max (ord f.val.1) (ord f.val.2)) :
    e = f := by
  have he : ord e.val.1 ≠ ord e.val.2 := by
    intro h; exact (ne_of_lt e.property.1) (ord.injective h)
  have hf : ord f.val.1 ≠ ord f.val.2 := by
    intro h; exact (ne_of_lt f.property.1) (ord.injective h)
  rcases lt_or_gt_of_ne he with he_lt | he_gt <;>
    rcases lt_or_gt_of_ne hf with hf_lt | hf_gt
  · rw [min_eq_left (le_of_lt he_lt)] at hmin
    rw [min_eq_left (le_of_lt hf_lt)] at hmin
    rw [max_eq_right (le_of_lt he_lt)] at hmax
    rw [max_eq_right (le_of_lt hf_lt)] at hmax
    apply Subtype.ext
    apply Prod.ext
    · exact ord.injective hmin
    · exact ord.injective hmax
  · rw [min_eq_left (le_of_lt he_lt)] at hmin
    rw [min_eq_right (le_of_lt hf_gt)] at hmin
    rw [max_eq_right (le_of_lt he_lt)] at hmax
    rw [max_eq_left (le_of_lt hf_gt)] at hmax
    have h1 : e.val.1 = f.val.2 := ord.injective hmin
    have h2 : e.val.2 = f.val.1 := ord.injective hmax
    exfalso
    have hflt := f.property.1
    rw [← h1, ← h2] at hflt
    exact not_lt_of_gt hflt e.property.1
  · rw [min_eq_right (le_of_lt he_gt)] at hmin
    rw [min_eq_left (le_of_lt hf_lt)] at hmin
    rw [max_eq_left (le_of_lt he_gt)] at hmax
    rw [max_eq_right (le_of_lt hf_lt)] at hmax
    have h1 : e.val.2 = f.val.1 := ord.injective hmin
    have h2 : e.val.1 = f.val.2 := ord.injective hmax
    exfalso
    have helt := e.property.1
    rw [h1, h2] at helt
    exact not_lt_of_gt f.property.1 helt
  · rw [min_eq_right (le_of_lt he_gt)] at hmin
    rw [min_eq_right (le_of_lt hf_gt)] at hmin
    rw [max_eq_left (le_of_lt he_gt)] at hmax
    rw [max_eq_left (le_of_lt hf_gt)] at hmax
    apply Subtype.ext
    apply Prod.ext
    · exact ord.injective hmax
    · exact ord.injective hmin
lemma book_arc_of_matching {n r : ℕ} (hn : n = 2 * r + 2)
    (G : SimpleGraph (Fin n)) (hreg : G.IsRegularOfDegree 3)
    (M : Finset (DrawingEdge G)) (hM : IsMatch G M) (hMcard : M.card = r)
    (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    ∃ A : BookArc G, ∃ C : Finset (Fin A.m × Fin A.m),
      C.card ≤ 11 ∧
      (∀ i j : Fin A.m, i < j → A.page i = A.page j →
        (((A.b i).1 < (A.b j).1 ∧ (A.b j).1 < (A.b i).2 ∧
            (A.b i).2 < (A.b j).2) ∨
         ((A.b j).1 < (A.b i).1 ∧ (A.b i).1 < (A.b j).2 ∧
            (A.b j).2 < (A.b i).2)) →
        (i, j) ∈ C) := by
  classical
  let m := Fintype.card (DrawingEdge G)
  let ixE : DrawingEdge G ≃ Fin m := Fintype.equivFin (DrawingEdge G)
  have hm : m = 3 * r + 3 := by
    have h := card_drawingEdge_eq_three (G := G) hreg
    dsimp [m]
    have hdiv : 3 * n / 2 = 3 * r + 3 := by
      rw [hn]
      omega
    rw [h, hdiv]
  let U := {v : Fin n // v ∈ unmatchedFinset G M}
  have hUcard : Fintype.card U = 2 := by
    have huc := unmatchedFinset_card G hM
    have hcardU : Fintype.card U = (unmatchedFinset G M).card :=
      Fintype.card_coe (unmatchedFinset G M)
    have hsub : n - 2 * M.card = 2 := by omega
    exact hcardU.trans (huc.trans hsub)
  let uEq : Fin 2 ≃ U := (Fintype.equivFinOfCardEq hUcard).symm
  let ve : (Block G M × Fin 2) ≃ Fin n :=
    blockEquiv (G := G) (M := M) hM uEq
  let B := r + 1
  have hBlockCard : Fintype.card (Block G M) = B := by
    dsimp [Block, B]
    rw [Fintype.card_sum]
    have h1 : Fintype.card {e : DrawingEdge G // e ∈ M} = r := by
      rw [Fintype.card_coe, hMcard]
    simp [h1]
  let baseSlot : Block G M ≃ Fin B := Fintype.equivFinOfCardEq hBlockCard
  have hArrPos : 0 < Fintype.card
      ((Block G M ≃ Fin B) × (Block G M → Bool)) := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨(baseSlot, fun _ => false)⟩
  let Mimg : Finset (Fin m) := M.image (fun e : DrawingEdge G => ixE e)
  let Eidx : Finset (Fin m) := Finset.univ \ Mimg
  let Ppair : Finset (Fin m × Fin m) :=
    (Eidx ×ˢ Eidx).filter (fun p =>
      p.1 < p.2 ∧ DisjEnds (ixE.symm p.1) (ixE.symm p.2))
  have hPcard : Ppair.card ≤ 47 := by
    have h := disjoint_pairs_card_le (G := G) (M := M) (r := r)
      ixE hM hreg hMcard hm hr1 hr4
    simpa [Ppair, Eidx, Mimg] using h
  have hgood : ∀ p ∈ Ppair,
      p.1 ≠ p.2 ∧
      (ixE.symm p.1).val.1 ≠ (ixE.symm p.2).val.1 ∧
      (ixE.symm p.1).val.1 ≠ (ixE.symm p.2).val.2 ∧
      (ixE.symm p.1).val.2 ≠ (ixE.symm p.2).val.1 ∧
      (ixE.symm p.1).val.2 ≠ (ixE.symm p.2).val.2 := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨_, hlt, hdisj⟩ := hp
    exact ⟨ne_of_lt hlt, hdisj.1, hdisj.2.1, hdisj.2.2.1, hdisj.2.2.2⟩
  obtain ⟨arr, pg, hcross⟩ :=
    exists_arr_page_small (B := B) (m := m) ve ixE Ppair hgood hPcard hArrPos
  let ordEmb : Fin n ↪ ℤ :=
    ⟨ordOf ve arr.1 arr.2, ordOf_injective ve arr.1 arr.2⟩
  let bFun : Fin m → ℤ × ℤ := fun i =>
    let e := ixE.symm i
    (min (ordEmb e.val.1) (ordEmb e.val.2),
      max (ordEmb e.val.1) (ordEmb e.val.2))
  have hbne : ∀ i j : Fin m, i < j → bFun i ≠ bFun j := by
    intro i j hij hEq
    have hmin : min (ordEmb (ixE.symm i).val.1)
        (ordEmb (ixE.symm i).val.2) =
        min (ordEmb (ixE.symm j).val.1)
        (ordEmb (ixE.symm j).val.2) := by
      simpa [bFun] using congrArg Prod.fst hEq
    have hmax : max (ordEmb (ixE.symm i).val.1)
        (ordEmb (ixE.symm i).val.2) =
        max (ordEmb (ixE.symm j).val.1)
        (ordEmb (ixE.symm j).val.2) := by
      simpa [bFun] using congrArg Prod.snd hEq
    have hedge : ixE.symm i = ixE.symm j :=
      edge_eq_of_ord_minmax_eq ordEmb hmin hmax
    have hji : i = j := ixE.symm.injective hedge
    exact (ne_of_lt hij) hji
  let A : BookArc G :=
    { m := m
      ord := ordEmb
      ix := ⟨fun e => ixE e, ixE.injective⟩
      b := bFun
      page := pg
      hb := by
        intro e
        simp [bFun]
      hbne := hbne }
  let C : Finset (Fin m × Fin m) :=
    Ppair.filter (fun p =>
      Alt2 (ordOf ve arr.1 arr.2 (ixE.symm p.1).val.1)
        (ordOf ve arr.1 arr.2 (ixE.symm p.1).val.2)
        (ordOf ve arr.1 arr.2 (ixE.symm p.2).val.1)
        (ordOf ve arr.1 arr.2 (ixE.symm p.2).val.2) ∧
      pg p.1 = pg p.2)
  have hCcard : C.card ≤ 11 := by
    simpa [C, ordEmb] using hcross
  have block_of_mem : ∀ {e : DrawingEdge G}, e ∈ M →
      blockOf ve e.val.1 = blockOf ve e.val.2 := by
    intro e he
    have h0 : ve (Sum.inl ⟨e, he⟩, (0 : Fin 2)) = e.val.1 := by
      change blockVertex (G := G) (M := M) uEq
        (Sum.inl ⟨e, he⟩, (0 : Fin 2)) = e.val.1
      simp [blockVertex]
    have h1 : ve (Sum.inl ⟨e, he⟩, (1 : Fin 2)) = e.val.2 := by
      change blockVertex (G := G) (M := M) uEq
        (Sum.inl ⟨e, he⟩, (1 : Fin 2)) = e.val.2
      simp [blockVertex]
    have hb0 : blockOf ve e.val.1 = Sum.inl ⟨e, he⟩ := by
      unfold blockOf
      rw [← h0, ve.symm_apply_apply]
    have hb1 : blockOf ve e.val.2 = Sum.inl ⟨e, he⟩ := by
      unfold blockOf
      rw [← h1, ve.symm_apply_apply]
    exact hb0.trans hb1.symm
  refine ⟨A, C, hCcard, ?_⟩
  intro i j hij hpage hAlt
  let e := ixE.symm i
  let f := ixE.symm j
  have hAlt2 : Alt2 (ordOf ve arr.1 arr.2 e.val.1)
      (ordOf ve arr.1 arr.2 e.val.2)
      (ordOf ve arr.1 arr.2 f.val.1)
      (ordOf ve arr.1 arr.2 f.val.2) := by
    have h' := hAlt
    dsimp [A, bFun, ordEmb] at h'
    unfold Alt2
    simpa only [e, f] using h'
  have hpage' : pg i = pg j := by simpa [A] using hpage
  have h_e_notM : e ∉ M := by
    intro heM
    have hblock := block_of_mem heM
    exact not_alt2_same_block ve arr.1 arr.2
      (by exact_mod_cast e.property.1.ne) hblock hAlt2
  have h_f_notM : f ∉ M := by
    intro hfM
    have hblock := block_of_mem hfM
    have hAlt2swap : Alt2 (ordOf ve arr.1 arr.2 f.val.1)
        (ordOf ve arr.1 arr.2 f.val.2)
        (ordOf ve arr.1 arr.2 e.val.1)
        (ordOf ve arr.1 arr.2 e.val.2) :=
      (alt2_pair_comm).mp hAlt2
    exact not_alt2_same_block ve arr.1 arr.2
      (by exact_mod_cast f.property.1.ne) hblock hAlt2swap
  have h_notimg : ∀ (k : Fin m), ixE.symm k ∉ M → k ∉ Mimg := by
    intro k hk hmem
    dsimp [Mimg] at hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨q, hqM, hqk⟩ := hmem
    apply hk
    have : ixE.symm k = q := by rw [← hqk]; simp
    rw [this]
    exact hqM
  have hiE : i ∈ Eidx := by
    dsimp [Eidx]
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ _, h_notimg i h_e_notM⟩
  have hjE : j ∈ Eidx := by
    dsimp [Eidx]
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_univ _, h_notimg j h_f_notM⟩
  have hdisj : DisjEnds e f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have ho : ordEmb e.val.1 = ordEmb f.val.1 := by rw [h]
      exact not_alt2_of_endpoint_eq (Or.inl ho) hAlt2
    · intro h
      have ho : ordEmb e.val.1 = ordEmb f.val.2 := by rw [h]
      exact not_alt2_of_endpoint_eq (Or.inr (Or.inl ho)) hAlt2
    · intro h
      have ho : ordEmb e.val.2 = ordEmb f.val.1 := by rw [h]
      exact not_alt2_of_endpoint_eq (Or.inr (Or.inr (Or.inl ho))) hAlt2
    · intro h
      have ho : ordEmb e.val.2 = ordEmb f.val.2 := by rw [h]
      exact not_alt2_of_endpoint_eq (Or.inr (Or.inr (Or.inr ho))) hAlt2
  have hpair : (i, j) ∈ Ppair := by
    dsimp [Ppair]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hiE, hjE⟩, hij, hdisj⟩
  dsimp [C]
  exact Finset.mem_filter.mpr
    ⟨hpair, by simpa [ordEmb, e, f] using hAlt2, hpage'⟩

lemma exists_matching_small {n r : ℕ} (G : SimpleGraph (Fin n))
    (hreg : G.IsRegularOfDegree 3) (hceil : 10 * r ≤ 3 * n + 9) :
    ∃ M : Finset (DrawingEdge G), IsMatch G M ∧ M.card = r := by
  classical
  obtain ⟨M0, hM0, hmax⟩ := exists_max_matching G
  have hlow := max_matching_card_lower G hM0 hmax hreg
  have hrle : r ≤ M0.card := by omega
  obtain ⟨M, hsub, hcard⟩ := Finset.exists_subset_card_eq hrle
  exact ⟨M, isMatch_subset G hM0 hsub, hcard⟩

lemma small_book_arc (n : ℕ) (G : SimpleGraph (Fin n))
    (hreg : G.IsRegularOfDegree 3) (hn : n ≤ 10) :
    ∃ A : BookArc G, ∃ C : Finset (Fin A.m × Fin A.m),
      C.card ≤ 11 ∧
      (∀ i j : Fin A.m, i < j → A.page i = A.page j →
        (((A.b i).1 < (A.b j).1 ∧ (A.b j).1 < (A.b i).2 ∧
            (A.b i).2 < (A.b j).2) ∨
         ((A.b j).1 < (A.b i).1 ∧ (A.b i).1 < (A.b j).2 ∧
            (A.b j).2 < (A.b i).2)) →
        (i, j) ∈ C) := by
  classical
  have htwice : 2 * G.edgeFinset.card = 3 * n := by
    have hds := G.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : Fin n, G.degree v = 3 * n := by
      calc ∑ v : Fin n, G.degree v = ∑ _v : Fin n, 3 := by
            apply Finset.sum_congr rfl
            intro v _
            exact hreg.degree_eq v
        _ = 3 * n := by simp [mul_comm]
    rw [← hds]
    exact hsum
  interval_cases n
  · haveI : IsEmpty (DrawingEdge G) := by
      refine ⟨fun e => ?_⟩
      exact Fin.elim0 e.val.1
    let A : BookArc G :=
      { m := 0
        ord := ⟨fun v => Fin.elim0 v, by intro a; exact Fin.elim0 a⟩
        ix := ⟨fun e => isEmptyElim e, by intro e; exact isEmptyElim e⟩
        b := fun i => Fin.elim0 i
        page := fun i => Fin.elim0 i
        hb := by intro e; exact isEmptyElim e
        hbne := by intro i; exact Fin.elim0 i }
    refine ⟨A, ∅, by simp, ?_⟩
    intro i
    exact Fin.elim0 i
  · exfalso; omega
  · exfalso
    have hdeg := hreg.degree_eq (0 : Fin 2)
    have hlt := SimpleGraph.degree_lt_card_verts (G := G) (0 : Fin 2)
    simp at hlt
    omega
  · exfalso; omega
  · obtain ⟨M, hM, hMcard⟩ :=
      exists_matching_small (n := 4) (r := 1) G hreg (by norm_num)
    exact book_arc_of_matching (n := 4) (r := 1) (by norm_num) G hreg
      M hM hMcard (by norm_num) (by norm_num)
  · exfalso; omega
  · obtain ⟨M, hM, hMcard⟩ :=
      exists_matching_small (n := 6) (r := 2) G hreg (by norm_num)
    exact book_arc_of_matching (n := 6) (r := 2) (by norm_num) G hreg
      M hM hMcard (by norm_num) (by norm_num)
  · exfalso; omega
  · obtain ⟨M, hM, hMcard⟩ :=
      exists_matching_small (n := 8) (r := 3) G hreg (by norm_num)
    exact book_arc_of_matching (n := 8) (r := 3) (by norm_num) G hreg
      M hM hMcard (by norm_num) (by norm_num)
  · exfalso; omega
  · obtain ⟨M, hM, hMcard⟩ := exists_matching_four_ten G hreg
    exact book_arc_of_matching (n := 10) (r := 4) (by norm_num) G hreg
      M hM hMcard (by norm_num) (by norm_num)

end SmallTools

end ScratchH3

theorem OMA.solution : OMA.R_arxiv_1804_10336_R1.H3 := by
  unfold OMA.R_arxiv_1804_10336_R1.H3
  dsimp only
  intro n G hreg h
  rcases h with hn | hbook
  · obtain ⟨A, C, hCcard, hC⟩ :=
      ScratchH3.SmallTools.small_book_arc n G hreg hn
    exact ScratchH3.BookArc.book_implies_draws A C hCcard hC
  · rcases hbook with ⟨m, ord, ix, b, page, C, hb, hbne, hCcard, hC⟩
    let A : ScratchH3.BookArc G :=
      { m := m
        ord := ord
        ix := ix
        b := b
        page := page
        hb := hb
        hbne := hbne }
    exact ScratchH3.BookArc.book_implies_draws A C hCcard hC
