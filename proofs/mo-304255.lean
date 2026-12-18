import OMAStatements.S_mo_304255

open Set Filter Cardinal Polynomial
open scoped Topology Cardinal

namespace OMA.M304255

abbrev Plane := ℝ × ℝ
abbrev Space := Submodule ℚ Plane

noncomputable def psi (t : ℝ) := |t| / (1 + |t|)
noncomputable def phi (v : Plane) := v.1 + psi v.2

lemma psi_eq (t : ℝ) : psi t = 1 - 1 / (1 + |t|) := by
  unfold psi
  have h : 0 < 1 + |t| := by positivity
  field_simp
  ring

lemma psi_nn (t : ℝ) : 0 ≤ psi t := by unfold psi; positivity

lemma psi_lt (t : ℝ) : psi t < 1 := by
  unfold psi
  exact (div_lt_one (by positivity)).2 (by linarith)

lemma psi_add (u v : ℝ) : psi (u + v) ≤ psi u + psi v := by
  have one {z s : ℝ} (hz : 0 ≤ z) (hs : z ≤ s) : z / (1 + s) ≤ z / (1 + z) :=
    div_le_div_of_nonneg_left hz (by positivity) (by linarith)
  have hp : |u + v| ≤ |u| + |v| := abs_add_le _ _
  have h₁ : |u+v| / (1+|u+v|) ≤ (|u|+|v|) / (1+(|u|+|v|)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  unfold psi
  exact h₁.trans (by
    rw [add_div]
    exact add_le_add (one (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)))
      (one (abs_nonneg _) (le_add_of_nonneg_left (abs_nonneg _))))

structure Good (W : Space) : Prop where
  vert : ∀ w ∈ W, (w : Plane).1 = 0 → w = 0
  rat : ∀ w ∈ W, ∀ q : ℚ, (w : Plane).2 = q → w = 0
  inj : ∀ w ∈ W, ∀ v ∈ W, 0 < (w : Plane).1 → 0 < (v : Plane).1 → phi w = phi v → w = v

lemma Good.first {W : Space} (h : Good W) {u v : Plane} (hu : u ∈ W) (hv : v ∈ W)
    (he : u.1 = v.1) : u = v := by
  apply sub_eq_zero.mp
  exact h.vert (u - v) (W.sub_mem hu hv) (sub_eq_zero.mpr he)

lemma good_bot : Good (⊥ : Space) := by
  have hz (w : Plane) (hw : w ∈ (⊥ : Space)) : w = 0 := by simpa using hw
  exact ⟨fun w hw _ => hz w hw, fun w hw _ _ => hz w hw,
    fun w hw v hv _ _ _ => (hz w hw).trans (hz v hv).symm⟩

lemma Good.mono {W V : Space} (h : Good V) (hle : W ≤ V) : Good W :=
  ⟨fun w hw => h.vert w (hle hw), fun w hw => h.rat w (hle hw),
    fun w hw v hv => h.inj w (hle hw) v (hle hv)⟩

noncomputable def grow (W : Space) (p : Plane) := W ⊔ Submodule.span ℚ {p}

lemma grow_mem {W : Space} {p v : Plane} : v ∈ grow W p ↔ ∃ w ∈ W, ∃ q : ℚ, w + q • p = v := by
  rw [grow, Submodule.mem_sup]
  constructor
  · rintro ⟨w, hw, z, hz, h⟩
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨w, hw, q, h⟩
  · rintro ⟨w, hw, q, rfl⟩
    exact ⟨w, hw, q • p, Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), rfl⟩

lemma grow_le {W V : Space} {p : Plane} (hW : W ≤ V) (hp : p ∈ V) : grow W p ≤ V :=
  sup_le hW (Submodule.span_le.mpr (by simpa))

lemma grow_point (W : Space) (p : Plane) : p ∈ grow W p :=
  (le_sup_right : Submodule.span ℚ {p} ≤ grow W p) (Submodule.subset_span (by simp))

lemma le_grow (W : Space) (p : Plane) : W ≤ grow W p := le_sup_left

lemma coords (w p : Plane) (q : ℚ) : (w + q • p).1 = w.1 + (q : ℝ) * p.1 ∧
    (w + q • p).2 = w.2 + (q : ℝ) * p.2 := by
  simp [Rat.smul_def]

lemma small_grow {W : Space} (hW : #W < 𝔠) (p : Plane) : #(grow W p) < 𝔠 := by
  classical
  have hs : Function.Surjective (fun v : W × ℚ => (⟨v.1.1 + v.2 • p,
      grow_mem.mpr ⟨v.1.1, v.1.2, v.2, rfl⟩⟩ : grow W p)) := by
    rintro ⟨x, hx⟩
    obtain ⟨w, hw, q, h⟩ := grow_mem.mp hx
    exact ⟨(⟨w, hw⟩, q), Subtype.ext h⟩
  apply (mk_le_of_surjective hs).trans_lt
  simpa using mul_lt_of_lt aleph0_lt_continuum.le hW
    ((mk_le_aleph0 (α := ℚ)).trans_lt aleph0_lt_continuum)

lemma small_span {S : Set Plane} (hS : #S < 𝔠) : #(Submodule.span ℚ S) < 𝔠 := by
  classical
  by_cases hne : Nonempty S
  · letI := hne
    have h : #(Submodule.span ℚ S) ≤ #(S →₀ ℚ) := by
      rw [Finsupp.span_eq_range_linearCombination]
      exact mk_range_le
    apply h.trans_lt
    rw [mk_finsupp_of_infinite']
    exact max_lt hS ((mk_le_aleph0 (α := ℚ)).trans_lt aleph0_lt_continuum)
  · have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp (fun hs => hne (Set.nonempty_coe_sort.mpr hs))
    rw [he, Submodule.span_empty, Cardinal.mk_eq_one (↥(⊥ : Space))]
    exact one_lt_aleph0.trans aleph0_lt_continuum

def Generic (K : Subfield ℝ) (t : ℝ) : Prop :=
  ∀ p : ℝ[X], p ∈ liftsRing K.subtype → p.eval t = 0 → p = 0

lemma generic_of_trans {K : Subfield ℝ} {t : ℝ} (h : ¬ IsAlgebraic K t) : Generic K t := by
  intro p hp he
  obtain ⟨q, rfl⟩ := (mem_lifts p).1 ((lifts_iff_liftsRing _ _).2 hp)
  by_contra hn
  apply h
  refine ⟨q, ?_, ?_⟩
  · intro hq
    simp [hq] at hn
  · rw [eval_map] at he
    rw [aeval_def]
    change q.eval₂ K.subtype t = 0
    exact he

lemma exists_generic (s : Set ℝ) (hs : #s < 𝔠) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, Generic (Subfield.closure s) t := by
  classical
  by_contra! h
  let K := Subfield.closure s
  have hK : #K < 𝔠 := lt_of_le_of_lt (Subfield.cardinalMk_closure_le_max s)
    (max_lt hs aleph0_lt_continuum)
  let f : Ioo a b → { x : ℝ // IsAlgebraic K x } := fun x => ⟨x.1, by
    by_contra hh
    exact h x.1 x.2 (generic_of_trans hh)⟩
  have hi : # (Ioo a b) ≤ # { x : ℝ // IsAlgebraic K x } :=
    mk_le_of_injective (f := f) (fun _ _ hxy => Subtype.ext (congrArg (fun x : {x : ℝ // IsAlgebraic K x} => x.1) hxy))
  rw [mk_Ioo_real hab] at hi
  exact (not_lt_of_ge (hi.trans (Algebraic.cardinalMk_le_max K ℝ))) (max_lt hK aleph0_lt_continuum)

lemma liftC {K : Subfield ℝ} {a : ℝ} (ha : a ∈ K) : C a ∈ liftsRing K.subtype := by
  apply (lifts_iff_liftsRing _ _).mp
  exact (mem_lifts _).2 ⟨C (⟨a, ha⟩ : K), by simp⟩

lemma liftX (K : Subfield ℝ) : (X : ℝ[X]) ∈ liftsRing K.subtype := by
  apply (lifts_iff_liftsRing _ _).mp
  exact (mem_lifts _).2 ⟨X, by simp⟩

lemma generic_not_mem {K : Subfield ℝ} {t : ℝ} (h : Generic K t) : t ∉ K := by
  intro ht
  have hp := h (X - C t) (sub_mem (liftX K) (liftC ht)) (by simp)
  have hc := congrArg (fun p : ℝ[X] => p.coeff 1) hp
  simp at hc

structure Form (K : Subfield ℝ) where
  c : ℝ
  h : ℝ
  d : ℝ
  e : ℝ
  j : ℝ
  hc : c ∈ K
  hh : h ∈ K
  hd : d ∈ K
  he : e ∈ K
  hj : j ∈ K
  hd0 : d ≠ 0
  active : j = 1 ∧ e ≠ 0 ∨ j = 0 ∧ d = 1 ∧ e = 0

noncomputable def Form.value {K : Subfield ℝ} (f : Form K) (t : ℝ) :=
  f.c + f.h / t - f.j / (f.d + f.e * t)

noncomputable def Form.poly {K : Subfield ℝ} (f : Form K) : ℝ[X] := C f.d + C f.e * X

@[simp] lemma epoly {K : Subfield ℝ} (f : Form K) (z : ℝ) : f.poly.eval z = f.d + f.e * z := by
  simp [Form.poly]

lemma fpoly_mem {K : Subfield ℝ} (f : Form K) : f.poly ∈ liftsRing K.subtype :=
  add_mem (liftC f.hd) (mul_mem (liftC f.he) (liftX K))

lemma form_unique {K : Subfield ℝ} {t : ℝ} (ht : Generic K t) (ht0 : t ≠ 0)
    (f g : Form K) (hf : f.d + f.e * t ≠ 0) (hg : g.d + g.e * t ≠ 0)
    (hv : f.value t = g.value t) : f.c = g.c ∧ f.h = g.h ∧ f.j = g.j := by
  let Q := C (f.c - g.c) * f.poly * g.poly - C f.j * g.poly + C g.j * f.poly
  let P := X * Q + C (f.h - g.h) * f.poly * g.poly
  have hp : P = 0 := by
    apply ht
    · exact add_mem (mul_mem (liftX K) (add_mem (sub_mem (mul_mem (mul_mem (liftC (sub_mem f.hc g.hc)) (fpoly_mem f)) (fpoly_mem g)) (mul_mem (liftC f.hj) (fpoly_mem g))) (mul_mem (liftC g.hj) (fpoly_mem f)))) (mul_mem (mul_mem (liftC (sub_mem f.hh g.hh)) (fpoly_mem f)) (fpoly_mem g))
    · simp [P, Q]
      unfold Form.value at hv
      have hf' : f.d + t*f.e ≠ 0 := by simpa only [mul_comm t f.e] using hf
      have hg' : g.d + t*g.e ≠ 0 := by simpa only [mul_comm t g.e] using hg
      field_simp [ht0, hf, hg, hf', hg'] at hv
      linear_combination hv
  have hzero := congrArg (eval (0 : ℝ)) hp
  have hh : f.h = g.h := by
    simpa [P, f.hd0, g.hd0, sub_eq_zero] using hzero
  have hQ : Q = 0 := by simpa [P, hh, X_ne_zero] using hp
  have hq (z : ℝ) : (f.c - g.c) * (f.d + f.e * z) * (g.d + g.e * z) - f.j * (g.d + g.e * z) + g.j * (f.d + f.e * z) = 0 := by
    simpa [Q] using congrArg (eval z) hQ
  have hab : (f.c - g.c) * f.e * g.e = 0 := by
    have a := hq 1
    have b := hq (-1)
    have c := hq 0
    linear_combination (a + b - 2 * c) / 2
  rcases f.active with ⟨fj, fe⟩ | ⟨fj, fd, fe⟩ <;>
    rcases g.active with ⟨gj, ge⟩ | ⟨gj, gd, ge⟩
  · exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hab).resolve_right ge)).resolve_right fe), hh, fj.trans gj.symm⟩
  · exfalso
    have heq : f.d + f.e * (-f.d / f.e) = 0 := by field_simp; ring
    simpa [heq, fj, gj, gd, ge] using hq (-f.d / f.e)
  · exfalso
    have heq : g.d + g.e * (-g.d / g.e) = 0 := by field_simp; ring
    simpa [heq, fj, gj, fd, fe] using hq (-g.d / g.e)
  · exact ⟨by simpa [fj, gj, fd, gd, fe, ge, sub_eq_zero] using hq 0, hh, fj.trans gj.symm⟩

noncomputable def param (a k t : ℝ) : Plane := (a + k / t, t - 1)

def Mode (W : Space) (a k t : ℝ) :=
  (k = 0 ∧ ∀ w ∈ W, (w : Plane).1 ≠ a) ∨
  (k = 1 ∧ 0 < (param a k t).1 ∧ ∀ w ∈ W, 0 < (w : Plane).1 → phi w ≠ a + 1)

def Normal (w : Plane) (q : ℚ) (a k c h j : ℝ) :=
  (j = 1 ∧ q ≠ 0 ∧ c = w.1 + (q : ℝ) * a + 1 ∧ h = (q : ℝ) * k) ∨
  (j = 0 ∧ q = 0 ∧ c = phi w ∧ h = 0) ∨
  (j = 0 ∧ w = 0 ∧ (q = 1 ∨ q = -1) ∧ c = (q : ℝ) * a + 1 ∧ h = (q : ℝ) * k - 1)

lemma rat_in (K : Subfield ℝ) (q : ℚ) : (q : ℝ) ∈ K := by
  rw [Rat.cast_def]
  exact div_mem (intCast_mem K _) (natCast_mem K _)

lemma abs_variant (v : ℝ) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ |v| = s * v := by
  rcases le_total 0 v with hv | hv
  · exact ⟨1, Or.inl rfl, by simp [abs_of_nonneg hv]⟩
  · exact ⟨-1, Or.inr rfl, by simp [abs_of_nonpos hv]⟩

lemma phi_mem {K : Subfield ℝ} {w : Plane} (ha : w.1 ∈ K) (hb : w.2 ∈ K) : phi w ∈ K := by
  have habs : |w.2| ∈ K := by
    obtain ⟨s, hs, he⟩ := abs_variant w.2
    rw [he]
    apply mul_mem _ hb
    rcases hs with rfl | rfl <;> simp
  exact add_mem ha (div_mem habs (add_mem (one_mem K) habs))

lemma makeForm {W : Space} {K : Subfield ℝ} (hW : Good W)
    {w : Plane} (hw : w ∈ W) (hu : w.1 ∈ K) (hv : w.2 ∈ K)
    (q : ℚ) {a k t : ℝ} (ha : a ∈ K) (hk : k ∈ K) (_ht : 1 < t) :
    ∃ f : Form K, f.d + f.e * t ≠ 0 ∧ f.value t = phi (w + q • param a k t) ∧
      Normal w q a k f.c f.h f.j := by
  by_cases hq : q = 0
  · subst q
    refine ⟨⟨phi w, 0, 1, 0, 0, phi_mem hu hv, zero_mem K, one_mem K, zero_mem K, zero_mem K, one_ne_zero, Or.inr ⟨rfl, rfl, rfl⟩⟩, ?_⟩
    simp [Form.value, Normal]
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hqK : (q : ℝ) ∈ K := rat_in K q
  obtain ⟨s, hs, habs⟩ := abs_variant (w.2 + (q : ℝ) * (t-1))
  have hsK : s ∈ K := by rcases hs with rfl | rfl <;> simp
  let d := 1 + s * (w.2 - (q : ℝ))
  let e := s * (q : ℝ)
  have hdK : d ∈ K := add_mem (one_mem K) (mul_mem hsK (sub_mem hv hqK))
  have heK : e ∈ K := mul_mem hsK hqK
  have he0 : e ≠ 0 := mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) hqr
  have hdt : d + e * t = 1 + |w.2 + (q : ℝ) * (t - 1)| := by rw [habs]; dsimp [d,e]; ring
  have hdt0 : d + e * t ≠ 0 := by rw [hdt]; positivity
  let c := w.1 + (q : ℝ) * a + 1
  let h := (q : ℝ) * k
  have hc : c ∈ K := add_mem (add_mem hu (mul_mem hqK ha)) (one_mem K)
  have hh : h ∈ K := mul_mem hqK hk
  have hval : phi (w + q • param a k t) = c + h / t - 1 / (d + e * t) := by
    rw [phi, (coords w _ q).1, (coords w _ q).2, psi_eq, hdt]
    dsimp [param, c, h]
    ring
  by_cases hd : d = 0
  · obtain ⟨hw0, hqs⟩ : w = 0 ∧ (q = 1 ∨ q = -1) := by
      rcases hs with rfl | rfl
      · have hr : w.2 = ((q - 1 : ℚ) : ℝ) := by push_cast; dsimp [d] at hd; linarith
        have hzero := hW.rat w hw (q - 1) hr
        rw [hzero] at hr
        have hq1 : (q : ℝ) = 1 := by change (0 : ℝ) = _ at hr; push_cast at hr; linarith
        exact ⟨hzero, Or.inl (by exact_mod_cast hq1)⟩
      · have hr : w.2 = ((q + 1 : ℚ) : ℝ) := by push_cast; dsimp [d] at hd; linarith
        have hzero := hW.rat w hw (q + 1) hr
        rw [hzero] at hr
        have hq1 : (q : ℝ) = -1 := by change (0 : ℝ) = _ at hr; push_cast at hr; linarith
        exact ⟨hzero, Or.inr (by exact_mod_cast hq1)⟩
    have he1 : e = 1 := by
      dsimp [d] at hd
      rw [hw0] at hd
      simp only [Prod.snd_zero, zero_sub, mul_neg] at hd
      dsimp [e]
      linarith
    have hc' : c = (q : ℝ) * a + 1 := by simp [c, hw0]
    refine ⟨⟨c, h - 1, 1, 0, 0, hc, sub_mem hh (one_mem K), one_mem K, zero_mem K, zero_mem K, one_ne_zero, Or.inr ⟨rfl, rfl, rfl⟩⟩, ?_, ?_, Or.inr (Or.inr ⟨rfl, hw0, hqs, hc', rfl⟩)⟩
    · simp
    · rw [hval, hd, he1]
      simp [Form.value, sub_div]
      ring
  · exact ⟨⟨c, h, d, e, 1, hc, hh, hdK, heK, one_mem K, hd, Or.inl ⟨rfl, he0⟩⟩,
      hdt0, hval.symm, Or.inl ⟨rfl, hq, rfl, rfl⟩⟩

lemma compareForms {W : Space} (hW : Good W) {a k t : ℝ} (hm : Mode W a k t)
    {u v : Plane} (hu : u ∈ W) (hv : v ∈ W) {q r : ℚ} {c h j : ℝ}
    (hp : 0 < (u + q • param a k t).1) (hs : 0 < (v + r • param a k t).1)
    (hn : Normal u q a k c h j) (hn' : Normal v r a k c h j) :
    (u + q • param a k t).1 = (v + r • param a k t).1 := by
  rw [(coords u _ q).1, (coords v _ r).1]
  change u.1 + (q : ℝ) * (a + k / t) = v.1 + (r : ℝ) * (a + k / t)
  simp only [mul_add, ← mul_div_assoc, ← add_assoc]
  have oldnew {w : Plane} (hw : w ∈ W) (hwpos : 0 < w.1) {s : ℚ} (hsgn : s = 1 ∨ s = -1)
      (hh : 0 = (s : ℝ) * k - 1) (hc : phi w = (s : ℝ) * a + 1) : False := by
    rcases hm with ⟨hk, _⟩ | ⟨hk, _, hy⟩
    · norm_num [hk] at hh
    · rcases hsgn with rfl | rfl
      · apply hy w hw hwpos
        simpa using hc
      · norm_num [hk] at hh
  rcases hn with ⟨hj, _, hc, hh⟩ | ⟨hj, rfl, hc, hh⟩ | ⟨hj, rfl, hsg, hc, hh⟩ <;>
    rcases hn' with ⟨hj', _, hc', hh'⟩ | ⟨hj', rfl, hc', hh'⟩ | ⟨hj', rfl, hsg', hc', hh'⟩ <;>
    try { exfalso; linarith only [hj, hj'] }
  · rw [hh.symm.trans hh']
    congr 1
    linarith only [hc, hc']
  · simp only [zero_smul, add_zero] at hp hs
    have he := hW.inj u hu v hv hp hs (hc.symm.trans hc')
    rw [he]
  · exact (oldnew hu (by simpa using hp) hsg' (hh.symm.trans hh') (hc.symm.trans hc')).elim
  · exact (oldnew hv (by simpa using hs) hsg (hh'.symm.trans hh) (hc'.symm.trans hc)).elim
  · simp only [Prod.fst_zero, zero_add]
    have he : (q : ℝ) * k = (r : ℝ) * k := by linarith only [hh, hh']
    rw [he]
    congr 1
    linarith only [hc, hc']

lemma shift_vert {W : Space} {K : Subfield ℝ} (hW : Good W)
    {a k t : ℝ} (ha : a ∈ K) (ht : t ∉ K) (hm : Mode W a k t)
    {w : Plane} (hw : w ∈ W) (hu : w.1 ∈ K) (q : ℚ)
    (he : (w + q • param a k t).1 = 0) : w + q • param a k t = 0 := by
  by_cases hq : q = 0
  · subst q
    simp only [zero_smul, add_zero] at he ⊢
    exact hW.vert w hw he
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have he' : a + k / t = -w.1 / (q : ℝ) := by
    apply (eq_div_iff hqr).mpr
    rw [(coords w _ q).1] at he
    change w.1 + (q : ℝ) * (a + k / t) = 0 at he
    linarith only [he]
  rcases hm with ⟨rfl, hx⟩ | ⟨rfl, _, _⟩
  · exfalso
    apply hx ((-(q⁻¹) : ℚ) • w) (W.smul_mem _ hw)
    simp only [zero_div, add_zero] at he'
    simp [Rat.smul_def, he', div_eq_mul_inv, mul_comm]
  · exfalso
    apply ht
    have hh : 1 / t ∈ K := by
      have hh := sub_mem (div_mem (neg_mem hu) (rat_in K q)) ha
      rw [← he', add_sub_cancel_left] at hh
      exact hh
    simpa [one_div] using inv_mem hh

lemma shift_rat {W : Space} {K : Subfield ℝ} (hW : Good W)
    {a k t : ℝ} (ht : t ∉ K) {w : Plane} (hw : w ∈ W) (hu : w.2 ∈ K) (q r : ℚ)
    (he : (w + q • param a k t).2 = (r : ℝ)) : w + q • param a k t = 0 := by
  by_cases hq : q = 0
  · subst q
    simp only [zero_smul, add_zero] at he ⊢
    exact hW.rat w hw r he
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  exfalso
  apply ht
  have ht' : t - 1 = ((r : ℝ) - w.2) / (q : ℝ) := by
    apply (eq_div_iff hqr).mpr
    rw [(coords w _ q).2] at he
    change w.2 + (q : ℝ) * (t - 1) = (r : ℝ) at he
    linarith only [he]
  rw [← sub_add_cancel t 1, ht']
  exact add_mem (div_mem (sub_mem (rat_in K r) hu) (rat_in K q)) (one_mem K)

def coeffs (W : Space) (a : ℝ) : Set ℝ := insert a ((range (fun w : W => w.1.1)) ∪ (range (fun w : W => w.1.2)))

lemma small_coeffs {W : Space} (hw : #W < 𝔠) (a : ℝ) : #(coeffs W a) < 𝔠 := by
  unfold coeffs
  apply mk_insert_le.trans_lt
  apply add_lt_of_lt aleph0_lt_continuum.le _ (one_lt_aleph0.trans aleph0_lt_continuum)
  apply (mk_union_le _ _).trans_lt
  exact add_lt_of_lt aleph0_lt_continuum.le (mk_range_le.trans_lt hw) (mk_range_le.trans_lt hw)

lemma grow_good {W : Space} (hW : Good W) {a k t : ℝ}
    (hg : Generic (Subfield.closure (coeffs W a)) t) (ht : 1 < t)
    (hm : Mode W a k t) : Good (grow W (param a k t)) := by
  let K := Subfield.closure (coeffs W a)
  have ha : a ∈ K := Subfield.subset_closure (by simp [coeffs])
  have hk : k ∈ K := by
    rcases hm with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;> simp
  have hu (w : Plane) (hw : w ∈ W) : w.1 ∈ K := by
    apply Subfield.subset_closure
    exact mem_insert_of_mem _ (Or.inl ⟨⟨w,hw⟩, rfl⟩)
  have hv (w : Plane) (hw : w ∈ W) : w.2 ∈ K := by
    apply Subfield.subset_closure
    exact mem_insert_of_mem _ (Or.inr ⟨⟨w,hw⟩, rfl⟩)
  have hnt : t ∉ K := generic_not_mem hg
  have hV : ∀ w ∈ grow W (param a k t), w.1 = 0 → w = 0 := by
    intro w hw hwz
    obtain ⟨u, hu', q, rfl⟩ := grow_mem.mp hw
    exact shift_vert hW ha hnt hm hu' (hu u hu') q hwz
  refine ⟨hV, ?_, ?_⟩
  · intro w hw r hwr
    obtain ⟨u, hu', q, rfl⟩ := grow_mem.mp hw
    exact shift_rat hW hnt hu' (hv u hu') q r hwr
  · intro w hw v hv' hwp hvp he
    have hfirst : w.1 = v.1 := by
      obtain ⟨u, hu', q, rfl⟩ := grow_mem.mp hw
      obtain ⟨z, hz', r, rfl⟩ := grow_mem.mp hv'
      obtain ⟨f, hf, hfval, hfn⟩ := makeForm hW hu' (hu u hu') (hv u hu') q ha hk ht
      obtain ⟨g, hgg, hgval, hgn⟩ := makeForm hW hz' (hu z hz') (hv z hz') r ha hk ht
      obtain ⟨hc, hh, hj⟩ := form_unique hg (by linarith) f g hf hgg (hfval.trans (he.trans hgval.symm))
      rw [← hc, ← hh, ← hj] at hgn
      exact compareForms hW hm hu' hz' hwp hvp hfn hgn
    exact sub_eq_zero.mp (hV (w-v) ((grow W (param a k t)).sub_mem hw hv') (sub_eq_zero.mpr hfirst))

lemma extend_first {W : Space} (hW : Good W) (hs : #W < 𝔠) (a : ℝ) :
    ∃ p : Plane, p.1 = a ∧ Good (grow W p) := by
  classical
  by_cases ha : ∃ w ∈ W, (w : Plane).1 = a
  · obtain ⟨w,hw,he⟩ := ha
    exact ⟨w,he,hW.mono (grow_le le_rfl hw)⟩
  · obtain ⟨t, ht, hg⟩ := exists_generic (coeffs W a) (small_coeffs hs a) (show (1 : ℝ) < 2 by norm_num)
    refine ⟨param a 0 t, by simp [param], grow_good hW hg ht.1 (Or.inl ⟨rfl, ?_⟩)⟩
    exact fun w hw he => ha ⟨w,hw,he⟩

lemma param_image {y t : ℝ} (ht : 1 < t) : phi (param (y-1) 1 t) = y := by
  have ht0 : t ≠ 0 := by linarith
  unfold phi param psi
  dsimp only
  rw [abs_of_nonneg (sub_nonneg.mpr ht.le)]
  have h : 1 + (t-1) = t := by ring
  rw [h]
  field_simp [ht0]
  ring

lemma param_pos {y t : ℝ} (hy : 0 < y) (ht : t ∈ Ioo 1 (1+y)) :
    0 < (param (y-1) 1 t).1 := by
  change 0 < y - 1 + 1/t
  have ht0 : 0 < t := zero_lt_one.trans ht.1
  have h : (t - 1) / t < y := (div_lt_iff₀ ht0).2 (by nlinarith [ht.2, mul_pos hy (sub_pos.mpr ht.1)])
  have hh : (t - 1) / t = 1 - 1 / t := by rw [sub_div, div_self ht0.ne']
  rw [hh] at h
  linarith

lemma extend_value {W : Space} (hW : Good W) (hs : #W < 𝔠) {y : ℝ} (hy : 0 < y) :
    ∃ p : Plane, 0 < p.1 ∧ phi p = y ∧ Good (grow W p) := by
  classical
  by_cases ha : ∃ w ∈ W, 0 < (w : Plane).1 ∧ phi w = y
  · obtain ⟨w,hw,hp,he⟩ := ha
    exact ⟨w,hp,he,hW.mono (grow_le le_rfl hw)⟩
  · obtain ⟨t, ht, hg⟩ := exists_generic (coeffs W (y-1)) (small_coeffs hs _) (show (1 : ℝ) < 1+y by linarith)
    refine ⟨param (y-1) 1 t, param_pos hy ht, param_image ht.1, grow_good hW hg ht.1 (Or.inr ⟨rfl, param_pos hy ht, ?_⟩)⟩
    intro w hw hwpos he
    apply ha
    exact ⟨w,hw,hwpos,by linarith⟩

lemma good_iSup {ι : Type} (f : ι → Space) (hd : Directed (· ≤ ·) f) (hg : ∀ i, Good (f i)) :
    Good (⨆ i, f i) := by
  cases isEmpty_or_nonempty ι with
  | inl hi =>
    have he : (⨆ i, f i) = ⊥ := le_antisymm (iSup_le fun i => (hi.false i).elim) bot_le
    rw [he]
    exact good_bot
  | inr hi =>
    letI := hi
    constructor
    · intro w hw
      obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed f hd).mp hw
      exact (hg i).vert w hi
    · intro w hw
      obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed f hd).mp hw
      exact (hg i).rat w hi
    · intro w hw v hv
      obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed f hd).mp hw
      obtain ⟨j, hj⟩ := (Submodule.mem_iSup_of_directed f hd).mp hv
      obtain ⟨k, hik, hjk⟩ := hd i j
      exact (hg k).inj w (hik hi) v (hjk hj)

abbrev Ix := (Cardinal.ord (𝔠 : Cardinal.{0})).ToType

noncomputable def generators {ι : Type} (f : ι → Plane × Plane) : Set Plane :=
  range fun z : ι × Bool => if z.2 then (f z.1).1 else (f z.1).2

noncomputable def sp {ι : Type} (f : ι → Plane × Plane) : Space := Submodule.span ℚ (generators f)

lemma gen1 {ι : Type} (f : ι → Plane × Plane) (i : ι) : (f i).1 ∈ sp f := by
  apply Submodule.subset_span
  exact ⟨(i,true), rfl⟩

lemma gen2 {ι : Type} (f : ι → Plane × Plane) (i : ι) : (f i).2 ∈ sp f := by
  apply Submodule.subset_span
  exact ⟨(i,false), rfl⟩

lemma sp_le {ι : Type} {V : Space} (f : ι → Plane × Plane)
    (h : ∀ i, (f i).1 ∈ V ∧ (f i).2 ∈ V) : sp f ≤ V := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,b⟩,rfl⟩
  cases b
  · exact (h i).2
  · exact (h i).1

lemma small_past (i : Ix) (f : Iio i → Plane × Plane) : #(sp f) < 𝔠 := by
  apply small_span
  refine mk_range_le.trans_lt ?_
  have h := Cardinal.mk_Iio_lt i (by rw [mk_ord_toType, Ordinal.type_toType])
  have hi : #(Iio i) < 𝔠 := by simpa only [mk_ord_toType] using h
  have hb : #Bool < 𝔠 := by
    rw [mk_bool]
    exact (by exact_mod_cast (natCast_lt_aleph0 (n := 2)) : (2 : Cardinal) < ℵ₀).trans aleph0_lt_continuum
  simpa using mul_lt_of_lt aleph0_lt_continuum.le hi hb

noncomputable def finish (W : Space) (pq : Plane × Plane) := grow (grow W pq.1) pq.2

def Stage (W : Space) (a : ℝ) (pq : Plane × Plane) : Prop :=
  Good (finish W pq) ∧ pq.1.1 = a ∧ (0 < a → 0 < pq.2.1 ∧ phi pq.2 = a)

lemma can_stage (W : Space) (hW : Good W) (hs : #W < 𝔠) (a : ℝ) : ∃ pq, Stage W a pq := by
  obtain ⟨p,hp,hG⟩ := extend_first hW hs a
  by_cases ha : 0 < a
  · obtain ⟨q,hq,hφ,hG'⟩ := extend_value hG (small_grow hs p) ha
    exact ⟨(p,q),hG',hp,fun _ => ⟨hq,hφ⟩⟩
  · exact ⟨(p,0),hG.mono (grow_le le_rfl (Submodule.zero_mem _)),hp,fun h => (ha h).elim⟩

noncomputable def pick (W : Space) (a : ℝ) : Plane × Plane := by
  classical
  exact if h : Good W ∧ #W < 𝔠 then Classical.choose (can_stage W h.1 h.2 a) else 0

lemma pick_spec {W : Space} (h : Good W) (hsmall : #W < 𝔠) (a : ℝ) :
    Stage W a (pick W a) := by
  classical
  unfold pick
  rw [dif_pos ⟨h,hsmall⟩]
  exact Classical.choose_spec (can_stage W h hsmall a)

noncomputable def recPoints (e : Ix → ℝ) : Ix → Plane × Plane :=
  (wellFounded_lt (α := Ix)).fix (fun i f => pick (sp (fun j : Iio i => f j (Set.mem_Iio.mp j.2))) (e i))

noncomputable def past (f : Ix → Plane × Plane) (i : Ix) := sp (fun j : Iio i => f j)

lemma rec_eq (e : Ix → ℝ) (i : Ix) :
    recPoints e i = pick (past (recPoints e) i) (e i) := by
  conv_lhs => unfold recPoints
  rw [WellFounded.fix_eq]
  rfl

set_option maxHeartbeats 1000000 in
lemma finish_le_past (f : Ix → Plane × Plane) {i j : Ix} (hij : i < j) :
    finish (past f i) (f i) ≤ past f j := by
  change grow (grow (past f i) (f i).1) (f i).2 ≤ past f j
  have hj1 : (f i).1 ∈ past f j := gen1 (fun k : Iio j => f k) ⟨i, hij⟩
  have hj2 : (f i).2 ∈ past f j := gen2 (fun k : Iio j => f k) ⟨i, hij⟩
  have hle : past f i ≤ past f j := by
    apply sp_le
    intro k
    let l : Iio j := ⟨k, (Set.mem_Iio.mp k.2).trans hij⟩
    exact ⟨gen1 (fun k : Iio j => f k) l, gen2 (fun k : Iio j => f k) l⟩
  exact grow_le (grow_le hle hj1) hj2

lemma le_finish (W : Space) (p : Plane × Plane) : W ≤ finish W p :=
  (le_grow W p.1).trans (le_grow _ p.2)

lemma finish1 (W : Space) (p : Plane × Plane) : p.1 ∈ finish W p :=
  (le_grow _ p.2) (grow_point W p.1)

lemma finish2 (W : Space) (p : Plane × Plane) : p.2 ∈ finish W p :=
  grow_point _ _

lemma finishes_mono (f : Ix → Plane × Plane) : Monotone (fun i => finish (past f i) (f i)) := by
  intro i j h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (finish_le_past f h).trans (le_finish _ _)

set_option maxHeartbeats 1000000 in
lemma stages (e : Ix → ℝ) (i : Ix) : Stage (past (recPoints e) i) (e i) (recPoints e i) := by
  refine (wellFounded_lt (α := Ix)).induction
    (C := fun i => Stage (past (recPoints e) i) (e i) (recPoints e i)) i ?_
  intro i ih
  let f := recPoints e
  have hd : Directed (· ≤ ·) (fun j : Iio i => finish (past f j) (f j)) := by
    intro j k
    rcases le_total j.1 k.1 with hj | hk
    · exact ⟨k, finishes_mono f hj, le_rfl⟩
    · exact ⟨j, le_rfl, finishes_mono f hk⟩
  have hG := good_iSup _ hd (fun j : Iio i => (ih j.1 (Set.mem_Iio.mp j.2)).1)
  have hle : past f i ≤ ⨆ j : Iio i, finish (past f j) (f j) := by
    apply sp_le
    intro j
    have hj := le_iSup (fun j : Iio i => finish (past f j) (f j)) j
    exact ⟨hj (finish1 _ _), hj (finish2 _ _)⟩
  have hp : Good (past f i) := hG.mono hle
  have hs : #(past f i) < 𝔠 := small_past i (fun j : Iio i => f j)
  exact (congrArg (Stage (past f i) (e i)) (rec_eq e i)).mpr (pick_spec hp hs _)

lemma full : ∃ W : Space, Good W ∧ (∀ x : ℝ, ∃ w ∈ W, w.1 = x) ∧
    ∀ y : ℝ, 0 < y → ∃ w ∈ W, 0 < w.1 ∧ phi w = y := by
  classical
  obtain ⟨e⟩ : Nonempty (Ix ≃ ℝ) := Cardinal.eq.mp (by rw [mk_ord_toType, mk_real])
  let f := recPoints e
  let W := ⨆ i : Ix, finish (past f i) (f i)
  have hG : Good W := good_iSup _ (finishes_mono f).directed_le (fun i => (stages e i).1)
  refine ⟨W,hG,?_,?_⟩
  · intro x
    obtain ⟨i,rfl⟩ := e.surjective x
    exact ⟨(f i).1, (le_iSup (fun i : Ix => finish (past f i) (f i)) i) (finish1 _ _), (stages e i).2.1⟩
  · intro y hy
    obtain ⟨i,rfl⟩ := e.surjective y
    exact ⟨(f i).2, (le_iSup (fun i : Ix => finish (past f i) (f i)) i) (finish2 _ _), (stages e i).2.2 hy⟩

lemma dens {W : Space} {u v : Plane} (hu : u ∈ W) (hv : v ∈ W)
    (hu1 : u.1 = 1) (hdet : v.2 - v.1 * u.2 ≠ 0) : Dense (W : Set Plane) := by
  let L : Plane → Plane := fun b => (b.1 + b.2*v.1, b.1*u.2 + b.2*v.2)
  have hcont : Continuous L := by dsimp [L]; fun_prop
  have hsur : Function.Surjective L := by
    intro z
    let b := (z.2 - z.1*u.2) / (v.2 - v.1*u.2)
    have hb : b * (v.2 - v.1*u.2) = z.2 - z.1*u.2 := (div_mul_cancel₀ _ hdet)
    refine ⟨(z.1-b*v.1, b), Prod.ext ?_ ?_⟩
    · change z.1-b*v.1 + b*v.1 = z.1
      ring
    · change (z.1-b*v.1)*u.2 + b*v.2 = z.2
      linear_combination hb
  have hr : DenseRange (Rat.cast : ℚ → ℝ) := Rat.denseRange_cast
  have hL : DenseRange (L ∘ Prod.map (Rat.cast : ℚ → ℝ) (Rat.cast : ℚ → ℝ)) :=
    hsur.denseRange.comp (hr.prodMap hr) hcont
  apply hL.mono
  rintro _ ⟨⟨p,q⟩, rfl⟩
  have he : L (Prod.map (Rat.cast : ℚ → ℝ) (Rat.cast : ℚ → ℝ) (p,q)) = p • u + q • v := by
    ext <;> simp [L, hu1, Rat.smul_def]
  rw [Function.comp_apply, he]
  exact W.add_mem (W.smul_mem p hu) (W.smul_mem q hv)

lemma graph_dense {W : Space} (hG : Good W) (hd : ∀ x : ℝ, ∃ w ∈ W, w.1 = x) : Dense (W : Set Plane) := by
  obtain ⟨u,hu,hux⟩ := hd 1
  have huy : u.2 ≠ 0 := by
    intro hy
    have h0 := hG.rat u hu 0 (by simpa using hy)
    simp [h0] at hux
  obtain ⟨v,hv,hvx⟩ := hd (u.2⁻¹)
  apply dens hu hv hux
  intro he
  have hvy : v.2 = 1 := by rw [sub_eq_zero.mp he, hvx, inv_mul_cancel₀ huy]
  have h0 := hG.rat v hv 1 (by simpa using hvy)
  have hz : 0 = u.2 := by simpa [h0] using hvx
  exact huy hz.symm

lemma arb_pos {W : Space} (hW : Dense (W : Set Plane)) {δ R : ℝ} (hδ : 0 < δ) :
    ∃ w ∈ W, w.1 ∈ Ioo 0 δ ∧ R < w.2 := by
  have ho : IsOpen (Ioo 0 δ ×ˢ Ioi R) := isOpen_Ioo.prod isOpen_Ioi
  have hne : (Ioo 0 δ ×ˢ Ioi R).Nonempty := ⟨(δ / 2, R+1), ⟨by constructor <;> linarith, by simp⟩⟩
  obtain ⟨w, hw, hw'⟩ := hW.inter_open_nonempty (Ioo 0 δ ×ˢ Ioi R) ho hne
  exact ⟨w, hw', hw⟩

lemma revent {P : ℝ → Prop} : (∀ᶠ x in 𝓝[>] (0 : ℝ), P x) ↔
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → x < δ → P x := by
  change {x | P x} ∈ 𝓝[>] (0 : ℝ) ↔ _
  rw [mem_nhdsGT_iff_exists_Ioo_subset]
  exact exists_congr (fun δ => and_congr_right (fun _ =>
    ⟨fun h x hx hx' => h ⟨hx,hx'⟩, fun h x hx => h x hx.1 hx.2⟩))

lemma ends (f : ℝ → ℝ) (hle : ∀ x : ℝ, 0 < x → x ≤ f x)
    (sur : SurjOn f (Ioi 0) (Ioi 0))
    (hub : ∀ x : ℝ, 0 < x → f x < x + 1)
    (hhigh : ∀ δ b : ℝ, 0 < δ → b < 1 → ∃ x : ℝ, 0 < x ∧ x < δ ∧ b < f x) :
    liminf (fun x => (f x : EReal)) (𝓝[>] (0 : ℝ)) = 0 ∧
    limsup (fun x => (f x : EReal)) (𝓝[>] (0 : ℝ)) = 1 := by
  let g : ℝ → EReal := fun x => f x
  change liminf g _ = 0 ∧ limsup g _ = 1
  constructor
  · rw [liminf_eq]
    apply le_antisymm
    · apply sSup_le
      intro a ha
      by_contra! h
      obtain ⟨b, hb, hb'⟩ := EReal.lt_iff_exists_real_btwn.mp h
      have hb0 : 0 < b := by exact_mod_cast hb
      obtain ⟨δ, hδ, hd⟩ := revent.mp ha
      let ε : ℝ := min b δ / 2
      have hε : 0 < ε := half_pos (lt_min hb0 hδ)
      obtain ⟨x,hx,hfx⟩ := sur (show ε ∈ Ioi 0 from hε)
      have hxδ : x < δ := calc
        x ≤ f x := hle x hx
        _ = ε := hfx
        _ < min b δ := half_lt_self (lt_min hb0 hδ)
        _ ≤ δ := min_le_right _ _
      have hgb : g x < (b : EReal) := by
        change (f x : EReal) < _
        rw [hfx, EReal.coe_lt_coe_iff]
        exact (half_lt_self (lt_min hb0 hδ)).trans_le (min_le_left _ _)
      exact (not_lt_of_ge (hd x hx hxδ)) (hgb.trans hb')
    · apply le_sSup
      apply revent.mpr
      refine ⟨1, zero_lt_one, fun x hx _ => ?_⟩
      change (0 : EReal) ≤ (f x : EReal)
      exact_mod_cast (hx.le.trans (hle x hx))
  · rw [limsup_eq]
    apply le_antisymm
    · by_contra! h
      obtain ⟨b, hb, hb'⟩ := EReal.lt_iff_exists_real_btwn.mp h
      have hb1 : 1 < b := by exact_mod_cast hb
      have hU : (b : EReal) ∈ {a | ∀ᶠ x in 𝓝[>] (0 : ℝ), g x ≤ a} := by
        apply revent.mpr
        refine ⟨b-1, sub_pos.mpr hb1, fun x hp hx => ?_⟩
        change (f x : EReal) ≤ _
        rw [EReal.coe_le_coe_iff]
        linarith [hub x hp]
      exact (not_lt_of_ge (sInf_le hU)) hb'
    · apply le_sInf
      intro a ha
      by_contra! h
      obtain ⟨b,hb,hb'⟩ := EReal.lt_iff_exists_real_btwn.mp h
      have hb1 : b < 1 := by exact_mod_cast hb'
      obtain ⟨δ,hδ,hd⟩ := revent.mp ha
      obtain ⟨x,hxp,hxδ,hx⟩ := hhigh δ b hδ hb1
      have hbg : (b : EReal) < g x := by
        change _ < (f x : EReal)
        exact_mod_cast hx
      exact (not_lt_of_ge (hd x hxp hxδ)) (hb.trans hbg)

end OMA.M304255

open OMA.M304255 in
theorem OMA.solution : type_of% @OMA.S_mo_304255.main := by
  classical
  obtain ⟨W,hG,hdom,himg⟩ := full
  let w (x : ℝ) : Plane := Classical.choose (hdom x)
  have hw (x : ℝ) : w x ∈ W := (Classical.choose_spec (hdom x)).1
  have hx (x : ℝ) : (w x).1 = x := (Classical.choose_spec (hdom x)).2
  have huniq {v : Plane} (hv : v ∈ W) : w v.1 = v := hG.first (hw _) hv (hx _)
  let f (x : ℝ) : ℝ := phi (w x)
  have hle (x : ℝ) : x ≤ f x := by
    dsimp [f, phi]
    rw [hx]
    exact le_add_of_nonneg_right (psi_nn _)
  have hsur : SurjOn f (Ioi 0) (Ioi 0) := by
    intro y hy
    obtain ⟨v,hv,hvpos,hvy⟩ := himg y hy
    refine ⟨v.1, hvpos, ?_⟩
    change phi (w v.1) = y
    rwa [huniq hv]
  refine ⟨f, ⟨?_, ?_, hsur⟩, ?_, ?_⟩
  · intro x hp
    exact (show 0 < x from hp).trans_le (hle x)
  · intro x hxp y hyp he
    have hpos (z : ℝ) (hz : z ∈ Ioi 0) : 0 < (w z).1 := by rwa [hx]
    have hh := hG.inj _ (hw x) _ (hw y) (hpos x hxp) (hpos y hyp) he
    simpa only [hx] using congrArg Prod.fst hh
  · intro x y _ _
    have he : w (x + y) = w x + w y := by
      apply hG.first (hw _) (W.add_mem (hw _) (hw _))
      simp [hx]
    change phi (w (x + y)) ≤ phi (w x) + phi (w y)
    rw [he]
    simp only [phi, Prod.fst_add, Prod.snd_add]
    linarith only [psi_add (w x).2 (w y).2]
  · refine ends f (fun x _ => hle x) hsur ?_ ?_
    · intro x _
      change phi (w x) < x + 1
      rw [phi, hx]
      linarith only [psi_lt (w x).2]
    · intro δ b hδ hb
      obtain ⟨v,hv,hvx,hvy⟩ := arb_pos (graph_dense hG hdom) (R := max 0 (b / (1-b))) hδ
      have hv₀ : 0 < v.2 := (le_max_left _ _).trans_lt hvy
      have h' : b < v.2 * (1-b) := (div_lt_iff₀ (sub_pos.mpr hb)).mp ((le_max_right _ _).trans_lt hvy)
      have hψ : b < psi v.2 := by
        unfold psi
        rw [abs_of_pos hv₀]
        apply (lt_div_iff₀ (by positivity)).mpr
        linarith only [h']
      refine ⟨v.1,hvx.1,hvx.2,?_⟩
      change b < phi (w v.1)
      rw [huniq hv, phi]
      linarith only [hψ,hvx.1]
