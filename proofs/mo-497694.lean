import OMAStatements.S_mo_497694
import Mathlib

-- Credit: @pankajarm
-- Proof: local representatives of a regular map glue to one homogeneous triple (UFD argument),
-- composition gives G(F(v)) = c v, forcing linear maps, which cannot send collinear points
-- outside Y.

open MvPolynomial OMA.S_mo_497694

namespace X183G

variable {k : Type} [Field k]

lemma hom_scale {f : MvPolynomial (Fin 3) k} {d : ℕ} (hf : f.IsHomogeneous d) (c : k)
    (v : Fin 3 → k) : eval (fun i => c * v i) f = c ^ d * eval v f := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hd := hf (mem_support_iff.mp hm)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : ∑ i ∈ m.support, m i = d := by
    rw [← hd, Finsupp.weight_apply]
    simp [Finsupp.sum]
  rw [this]; ring

def pm (v : P2Vec k) : P2 k := Quotient.mk (P2Setoid k) v

lemma rel_iff (v : P2Vec k) (w : Fin 3 → k) (hw : w ≠ 0) :
    pm v = mkP2 w hw ↔ ∃ c : k, c ≠ 0 ∧ ∀ i, w i = c * v.1 i := by
  unfold mkP2 pm
  exact Quotient.eq (r := P2Setoid k)

lemma rel_iff' (v w : P2Vec k) :
    pm v = pm w ↔
      ∃ c : k, c ≠ 0 ∧ ∀ i, w.1 i = c * v.1 i := by
  unfold pm
  exact Quotient.eq (r := P2Setoid k)

lemma vec_ne (v : P2Vec k) : v.1 0 ≠ 0 ∨ v.1 1 ≠ 0 ∨ v.1 2 ≠ 0 := by
  by_contra h
  push Not at h
  apply v.2; funext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2]

lemma vanish_iff {f : MvPolynomial (Fin 3) k} {d : ℕ} (hf : f.IsHomogeneous d) (v : P2Vec k) :
    VanishesAt f (pm v) ↔ eval v.1 f = 0 := by
  constructor
  · intro h; exact h v rfl
  · intro h w hw
    obtain ⟨c, hc, hcw⟩ := (rel_iff' w v).mp hw
    have : v.1 = fun i => c * w.1 i := funext hcw
    rw [this, hom_scale hf] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hc)

lemma mem100 (v : P2Vec k) : pm v = pt100 k ↔ v.1 1 = 0 ∧ v.1 2 = 0 := by
  rw [pt100, rel_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    have h1 := h 1; have h2 := h 2
    simp at h1 h2
    exact ⟨h1.resolve_left hc, h2.resolve_left hc⟩
  · rintro ⟨h1, h2⟩
    have h0 : v.1 0 ≠ 0 := by
      rcases vec_ne v with h | h | h
      · exact h
      · exact absurd h1 h
      · exact absurd h2 h
    refine ⟨(v.1 0)⁻¹, inv_ne_zero h0, fun i => ?_⟩
    fin_cases i <;> simp [h0, h1, h2]

lemma mem010 (v : P2Vec k) : pm v = pt010 k ↔ v.1 0 = 0 ∧ v.1 2 = 0 := by
  rw [pt010, rel_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    have h1 := h 0; have h2 := h 2
    simp at h1 h2
    exact ⟨h1.resolve_left hc, h2.resolve_left hc⟩
  · rintro ⟨h1, h2⟩
    have h0 : v.1 1 ≠ 0 := by
      rcases vec_ne v with h | h | h
      · exact absurd h1 h
      · exact h
      · exact absurd h2 h
    refine ⟨(v.1 1)⁻¹, inv_ne_zero h0, fun i => ?_⟩
    fin_cases i <;> simp [h0, h1, h2]

lemma mem001 (v : P2Vec k) : pm v = pt001 k ↔ v.1 0 = 0 ∧ v.1 1 = 0 := by
  rw [pt001, rel_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    have h1 := h 0; have h2 := h 1
    simp at h1 h2
    exact ⟨h1.resolve_left hc, h2.resolve_left hc⟩
  · rintro ⟨h1, h2⟩
    have h0 : v.1 2 ≠ 0 := by
      rcases vec_ne v with h | h | h
      · exact absurd h1 h
      · exact absurd h2 h
      · exact h
    refine ⟨(v.1 2)⁻¹, inv_ne_zero h0, fun i => ?_⟩
    fin_cases i <;> simp [h0, h1, h2]

lemma mem110 (v : P2Vec k) : pm v = pt110 k ↔ v.1 0 = v.1 1 ∧ v.1 2 = 0 := by
  rw [pt110, rel_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp at h0 h1 h2
    refine ⟨?_, h2.resolve_left hc⟩
    have : c * v.1 0 = c * v.1 1 := by rw [← h0, ← h1]
    exact mul_left_cancel₀ hc this
  · rintro ⟨h1, h2⟩
    have h0 : v.1 0 ≠ 0 := by
      rcases vec_ne v with h | h | h
      · exact h
      · rw [h1]; exact h
      · exact absurd h2 h
    refine ⟨(v.1 0)⁻¹, inv_ne_zero h0, fun i => ?_⟩
    fin_cases i <;> simp [h0, ← h1, h2]

end X183G

namespace X183G

variable {k : Type} [Field k]

lemma exists_rep (p : P2 k) : ∃ v : P2Vec k, pm v = p :=
  Quotient.exists_rep (s := P2Setoid k) p

lemma closed_of (S : Set (MvPolynomial (Fin 3) k)) (hS : ∀ f ∈ S, ∃ d, f.IsHomogeneous d)
    (Z : Set (P2 k)) (hZ : ∀ v : P2Vec k, pm v ∈ Z ↔ ∀ f ∈ S, eval v.1 f = 0) :
    IsZariskiClosed Z := by
  refine ⟨S, hS, ?_⟩
  ext p
  obtain ⟨v, rfl⟩ := exists_rep p
  · rw [hZ v]
    simp only [Set.mem_setOf_eq]
    refine forall₂_congr (fun f hf => ?_)
    obtain ⟨d, hd⟩ := hS f hf
    exact (vanish_iff hd v).symm

lemma hX2 : ∃ d, (X 2 : MvPolynomial (Fin 3) k).IsHomogeneous d := ⟨1, isHomogeneous_X _ _⟩
lemma hXX (i j : Fin 3) : ∃ d, (X i * X j : MvPolynomial (Fin 3) k).IsHomogeneous d :=
  ⟨2, (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)⟩
lemma hXXX : ∃ d, (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 3) k).IsHomogeneous d :=
  ⟨3, ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).mul
    ((isHomogeneous_X _ _).sub (isHomogeneous_X _ _))⟩

lemma open_X : IsZariskiOpen (X_collinear k) := by
  unfold IsZariskiOpen X_collinear
  rw [compl_compl]
  refine closed_of {X 2, X 0 * X 1 * (X 0 - X 1)} ?_ _ ?_
  · intro f hf
    rcases hf with rfl | hf
    · exact hX2
    · rw [Set.mem_singleton_iff] at hf; subst hf; exact hXXX
  · intro v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mem100, mem010, mem110,
      forall_eq_or_imp, forall_eq, eval_X, map_mul, map_sub, mul_eq_zero, sub_eq_zero]
    tauto

lemma open_Y : IsZariskiOpen (Y_noncollinear k) := by
  unfold IsZariskiOpen Y_noncollinear
  rw [compl_compl]
  refine closed_of {X 0 * X 1, X 1 * X 2, X 0 * X 2} ?_ _ ?_
  · intro f hf
    rcases hf with rfl | rfl | hf
    · exact hXX _ _
    · exact hXX _ _
    · rw [Set.mem_singleton_iff] at hf; subst hf; exact hXX _ _
  · intro v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mem100, mem010, mem001,
      forall_eq_or_imp, forall_eq, eval_X, map_mul, mul_eq_zero]
    tauto

lemma open_U : IsZariskiOpen (U_common k) := by
  unfold IsZariskiOpen U_common
  rw [compl_compl]
  refine closed_of {X 0 * X 1 * (X 0 - X 1), X 0 * X 2, X 1 * X 2} ?_ _ ?_
  · intro f hf
    rcases hf with rfl | rfl | hf
    · exact hXXX
    · exact hXX _ _
    · rw [Set.mem_singleton_iff] at hf; subst hf; exact hXX _ _
  · intro v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mem100, mem010, mem001, mem110,
      forall_eq_or_imp, forall_eq, eval_X, map_mul, map_sub, mul_eq_zero, sub_eq_zero]
    tauto

lemma pt001_eq : pt001 k = pm ⟨![0, 0, 1], fun h => one_ne_zero (congrFun h 2)⟩ := rfl
lemma pt110_eq : pt110 k = pm ⟨![1, 1, 0], fun h => one_ne_zero (congrFun h 0)⟩ := rfl

lemma d001_100 : pt001 k ≠ pt100 k := by rw [pt001_eq, Ne, mem100]; simp
lemma d001_010 : pt001 k ≠ pt010 k := by rw [pt001_eq, Ne, mem010]; simp
lemma d001_110 : pt001 k ≠ pt110 k := by rw [pt001_eq, Ne, mem110]; simp
lemma d110_100 : pt110 k ≠ pt100 k := by rw [pt110_eq, Ne, mem100]; simp
lemma d110_010 : pt110 k ≠ pt010 k := by rw [pt110_eq, Ne, mem010]; simp
lemma d110_001 : pt110 k ≠ pt001 k := by rw [pt110_eq, Ne, mem001]; simp

lemma reg_id : IsRegularMorphism (U_common k) (U_common k) id := by
  intro p
  refine ⟨U_common k, subset_rfl, 1, X, open_U, p.2, fun i => isHomogeneous_X _ _, ?_⟩
  intro q hq v hv
  have hne : (fun i => eval v.1 (X i : MvPolynomial (Fin 3) k)) ≠ 0 := by
    simpa using v.2
  refine ⟨hne, ?_⟩
  simp only [id]
  rw [← hv]; unfold mkP2; congr 1; apply Subtype.ext; funext i; simp

lemma parts8 : IsZariskiOpen (X_collinear k) ∧
    IsZariskiOpen (Y_noncollinear k) ∧
    IsZariskiOpen (U_common k) ∧
    U_common k ⊆ X_collinear k ∧
    U_common k ⊆ Y_noncollinear k ∧
    X_collinear k \ U_common k = {pt001 k} ∧
    Y_noncollinear k \ U_common k = {pt110 k} ∧
    AreIsomorphic (U_common k) (U_common k) := by
  refine ⟨open_X, open_Y, open_U, ?_, ?_, ?_, ?_, ⟨id, id, reg_id, reg_id, fun _ => rfl, fun _ => rfl⟩⟩
  · intro x hx; simp only [U_common, X_collinear, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx ⊢; tauto
  · intro x hx; simp only [U_common, Y_noncollinear, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx ⊢; tauto
  · ext x
    simp only [U_common, X_collinear, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · intro h; tauto
    · rintro rfl
      have := (d001_100 (k := k)); have := (d001_010 (k := k)); have := (d001_110 (k := k))
      tauto
  · ext x
    simp only [U_common, Y_noncollinear, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · intro h; tauto
    · rintro rfl
      have := (d110_100 (k := k)); have := (d110_010 (k := k)); have := (d110_001 (k := k))
      tauto

end X183G

namespace X183G

variable {k : Type} [Field k]

abbrev Tri (k : Type) [Field k] := Fin 3 → MvPolynomial (Fin 3) k

noncomputable def evT (F : Tri k) (v : Fin 3 → k) : Fin 3 → k := fun i => eval v (F i)

def Wedge (F G : Tri k) : Prop := ∀ i j, F i * G j = F j * G i

def Rep (U V : Set (P2 k)) (φ : U → V) (F : Tri k) : Prop :=
  ∀ (x : U) (v : P2Vec k), pm v = x.1 → ∃ hne : evT F v.1 ≠ 0, (φ x).1 = mkP2 (evT F v.1) hne

lemma mkP2_eq (a b : Fin 3 → k) (ha : a ≠ 0) (hb : b ≠ 0) :
    mkP2 a ha = mkP2 b hb ↔ ∃ c : k, c ≠ 0 ∧ ∀ i, b i = c * a i :=
  rel_iff' ⟨a, ha⟩ ⟨b, hb⟩

lemma open_basic {W : Set (P2 k)} (hW : IsZariskiOpen W) {p : P2 k} (hp : p ∈ W) :
    ∃ h : MvPolynomial (Fin 3) k, h ≠ 0 ∧ ∀ v : P2Vec k, eval v.1 h ≠ 0 → pm v ∈ W := by
  obtain ⟨S, _, hS⟩ := hW
  have hp' : p ∉ Wᶜ := fun h => h hp
  rw [hS] at hp'
  simp only [Set.mem_setOf_eq, not_forall] at hp'
  obtain ⟨f, hf, hnv⟩ := hp'
  refine ⟨f, ?_, ?_⟩
  · rintro rfl; exact hnv (fun w _ => map_zero _)
  · intro v hv
    by_contra hc
    have : pm v ∈ Wᶜ := hc
    rw [hS] at this
    exact hv (this f hf v rfl)

lemma wedge_symm {F G : Tri k} (h : Wedge F G) : Wedge G F := by
  intro i j; have := h j i; linear_combination this

lemma local_wedge [Infinite k] {U V : Set (P2 k)} {φ : U → V}
    {W W' : Set (P2 k)} (hW : W ⊆ U) (hW' : W' ⊆ U) (oW : IsZariskiOpen W) (oW' : IsZariskiOpen W')
    {p p' : P2 k} (hp : p ∈ W) (hp' : p' ∈ W') (f f' : Tri k)
    (rf : ∀ (q : P2 k) (hq : q ∈ W) (v : P2Vec k), Quotient.mk (P2Setoid k) v = q →
      ∃ hne : (fun i => eval v.1 (f i)) ≠ 0, (φ ⟨q, hW hq⟩).1 = mkP2 (fun i => eval v.1 (f i)) hne)
    (rf' : ∀ (q : P2 k) (hq : q ∈ W') (v : P2Vec k), Quotient.mk (P2Setoid k) v = q →
      ∃ hne : (fun i => eval v.1 (f' i)) ≠ 0, (φ ⟨q, hW' hq⟩).1 = mkP2 (fun i => eval v.1 (f' i)) hne) :
    Wedge f f' := by
  obtain ⟨h, hh0, hh⟩ := open_basic oW hp
  obtain ⟨h', hh0', hh'⟩ := open_basic oW' hp'
  intro i j
  have key : (f i * f' j - f j * f' i) * (h * h' * X 0) = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_mul, map_sub, eval_X, map_zero]
    by_cases h1 : eval x h = 0
    · simp [h1]
    by_cases h2 : eval x h' = 0
    · simp [h2]
    by_cases h3 : x 0 = 0
    · simp [h3]
    have hx : x ≠ 0 := fun hx => h3 (by simp [hx])
    set v : P2Vec k := ⟨x, hx⟩
    have m1 := hh v h1
    have m2 := hh' v h2
    obtain ⟨n1, e1⟩ := rf (pm v) m1 v rfl
    obtain ⟨n2, e2⟩ := rf' (pm v) m2 v rfl
    rw [e1] at e2
    obtain ⟨c, _, hc⟩ := (mkP2_eq _ _ n1 n2).mp e2
    have hci := hc i; have hcj := hc j
    rw [hci, hcj]; ring
  have hne : h * h' * X 0 ≠ 0 := mul_ne_zero (mul_ne_zero hh0 hh0') (X_ne_zero _)
  have := (mul_eq_zero.mp key).resolve_right hne
  exact sub_eq_zero.mp this

lemma wedge_trans {F f' f0 : Tri k} (h1 : Wedge F f0) (h2 : Wedge f' f0) (h0 : f0 ≠ 0) :
    Wedge F f' := by
  obtain ⟨a, ha⟩ : ∃ a, f0 a ≠ 0 := by
    by_contra hc; push Not at hc; exact h0 (funext hc)
  intro i j
  have e : (F i * f' j) * (f0 a * f0 a) = (F j * f' i) * (f0 a * f0 a) := by
    have a1 := h1 i a; have a2 := h2 j a; have a3 := h1 j a; have a4 := h2 i a
    calc (F i * f' j) * (f0 a * f0 a) = (F i * f0 a) * (f' j * f0 a) := by ring
      _ = (F a * f0 i) * (f' a * f0 j) := by rw [a1, a2]
      _ = (F j * f0 a) * (f' i * f0 a) := by rw [a3, a4]; ring
      _ = (F j * f' i) * (f0 a * f0 a) := by ring
  exact mul_right_cancel₀ (mul_ne_zero ha ha) e

lemma ufd_div (F f' : Tri k) (hF : ∀ p : MvPolynomial (Fin 3) k, Prime p → ∃ j, ¬ p ∣ F j)
    (hF0 : F ≠ 0) (r : MvPolynomial (Fin 3) k) :
    ∀ s, (∀ j, r * f' j = s * F j) → r ∣ s := by
  induction r using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    intro s hs
    obtain ⟨a, ha⟩ : ∃ a, F a ≠ 0 := by
      by_contra hc; push Not at hc; exact hF0 (funext hc)
    have := hs a
    rw [zero_mul] at this
    have : s = 0 := (mul_eq_zero.mp this.symm).resolve_right ha
    rw [this]
  | h₂ x hx => intro s _; exact hx.dvd
  | h₃ a p _ hp ih =>
    intro s hs
    obtain ⟨j0, hj0⟩ := hF p hp
    have hd : p ∣ s * F j0 := ⟨a * f' j0, by rw [← hs j0]; ring⟩
    obtain ⟨s', rfl⟩ := (hp.dvd_or_dvd hd).resolve_right hj0
    have : ∀ j, a * f' j = s' * F j := by
      intro j
      have := hs j
      have hp0 : p ≠ 0 := hp.ne_zero
      apply mul_left_cancel₀ hp0
      rw [← mul_assoc, this]; ring
    exact mul_dvd_mul_left p (ih s' this)

lemma comp_mul_top (p g : MvPolynomial (Fin 3) k) (a b : ℕ) (hp : p.totalDegree ≤ a)
    (hg : g.totalDegree ≤ b) :
    homogeneousComponent (a + b) (p * g) = homogeneousComponent a p * homogeneousComponent b g := by
  classical
  ext m
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  split_ifs with hm
  · refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hdeg : x.1.degree + x.2.degree = a + b := by rw [← map_add, hx, hm]
    by_cases h1 : coeff x.1 p = 0
    · simp [h1]
    by_cases h2 : coeff x.2 g = 0
    · simp [h2]
    have l1 := (le_totalDegree (mem_support_iff.mpr h1)).trans hp
    have l2 := (le_totalDegree (mem_support_iff.mpr h2)).trans hg
    rw [show (x.1.sum fun _ e => e) = x.1.degree from rfl] at l1
    rw [show (x.2.sum fun _ e => e) = x.2.degree from rfl] at l2
    have e1 : x.1.degree = a := by omega
    have e2 : x.2.degree = b := by omega
    simp [e1, e2]
  · symm
    apply Finset.sum_eq_zero
    intro x hx
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    split_ifs with h1 h2
    · exfalso; apply hm; rw [← hx, map_add, h1, h2]
    · simp
    · simp
    · simp

lemma descent (F : Tri k) (d : ℕ) (hF : ∀ i, (F i).IsHomogeneous d) (hF0 : F ≠ 0)
    (p : MvPolynomial (Fin 3) k) (hp : Prime p) (hdiv : ∀ j, p ∣ F j) :
    ∃ d' < d, ∃ g : Tri k, ∃ c : MvPolynomial (Fin 3) k, c ≠ 0 ∧ (∀ i, (g i).IsHomogeneous d') ∧
      g ≠ 0 ∧ ∀ i, F i = c * g i := by
  choose g hg using hdiv
  obtain ⟨j0, hj0⟩ : ∃ a, F a ≠ 0 := by
    by_contra hc; push Not at hc; exact hF0 (funext hc)
  have hp0 : p ≠ 0 := hp.ne_zero
  set a := p.totalDegree
  have ha : 1 ≤ a := by
    by_contra h0
    have : p.totalDegree = 0 := by omega
    have hc := totalDegree_eq_zero_iff_eq_C.mp this
    have hc0 : coeff 0 p ≠ 0 := by intro h; apply hp0; rw [hc, h]; simp
    apply hp.not_unit; rw [hc]; exact (isUnit_iff_ne_zero.mpr hc0).map C
  have hdeg : ∀ j, F j ≠ 0 → (g j).totalDegree = d - a ∧ a ≤ d := by
    intro j hj
    have hg0 : g j ≠ 0 := by rintro h; apply hj; rw [hg j, h, mul_zero]
    have := totalDegree_mul_of_isDomain hp0 hg0
    rw [← hg j, (hF j).totalDegree hj] at this
    omega
  have had := (hdeg j0 hj0).2
  have hrep : ∀ j, F j = homogeneousComponent a p * homogeneousComponent (d - a) (g j) := by
    intro j
    by_cases hj : F j = 0
    · have : g j = 0 := by
        have := hg j; rw [hj] at this
        exact (mul_eq_zero.mp this.symm).resolve_left hp0
      rw [hj, this]; simp
    · rw [← comp_mul_top p (g j) a (d - a) le_rfl (hdeg j hj).1.le, ← hg j,
        show a + (d - a) = d by omega, homogeneousComponent_eq_self (hF j)]
  have hc0 : homogeneousComponent a p ≠ 0 := by
    intro h; apply hj0; rw [hrep j0, h, zero_mul]
  refine ⟨d - a, by omega, fun j => homogeneousComponent (d - a) (g j),
    homogeneousComponent a p, hc0, fun i => homogeneousComponent_isHomogeneous _ _, ?_, hrep⟩
  intro h
  apply hj0; rw [hrep j0, show homogeneousComponent (d - a) (g j0) = 0 from congrFun h j0, mul_zero]

end X183G

namespace X183G

variable {k : Type} [Field k]

theorem global_rep [Infinite k] {U V : Set (P2 k)} {φ : U → V} (hφ : IsRegularMorphism U V φ)
    (p0 : U) : ∃ d, ∃ F : Tri k, (∀ i, (F i).IsHomogeneous d) ∧ Rep U V φ F := by
  classical
  obtain ⟨W0, hW0, d0, f0, oW0, mW0, hom0, rep0⟩ := hφ p0
  obtain ⟨v0, hv0⟩ := exists_rep p0.1
  have f0ne : f0 ≠ 0 := by
    obtain ⟨hne, _⟩ := rep0 p0.1 mW0 v0 hv0
    intro h; apply hne; funext i; simp [h]
  have hex : ∃ n, ∃ F : Tri k, (∀ i, (F i).IsHomogeneous n) ∧ F ≠ 0 ∧ Wedge F f0 :=
    ⟨d0, f0, hom0, f0ne, fun i j => mul_comm _ _⟩
  obtain ⟨F, hF, hF0, hFw⟩ := Nat.find_spec hex
  have noprime : ∀ p : MvPolynomial (Fin 3) k, Prime p → ∃ j, ¬ p ∣ F j := by
    intro p hp; by_contra hc; push Not at hc
    obtain ⟨d', hd', g, c, hc0, hg, hg0, hFg⟩ := descent F _ hF hF0 p hp hc
    apply Nat.find_min hex hd'
    refine ⟨g, hg, hg0, ?_⟩
    intro i j; apply mul_left_cancel₀ hc0; have := hFw i j; rw [hFg i, hFg j] at this
    linear_combination this
  refine ⟨Nat.find hex, F, hF, ?_⟩
  intro x v hv
  obtain ⟨W, hW, d', f', oW, mW, hom', rep'⟩ := hφ x
  have w1 : Wedge f' f0 := local_wedge hW hW0 oW oW0 mW mW0 f' f0 rep' rep0
  have w2 : Wedge F f' := wedge_trans hFw w1 f0ne
  obtain ⟨a, ha⟩ : ∃ a, F a ≠ 0 := by
    by_contra hc; push Not at hc; exact hF0 (funext hc)
  have hdiv : F a ∣ f' a := ufd_div F f' noprime hF0 (F a) (f' a)
    (fun j => by rw [w2 a j]; ring)
  obtain ⟨μ, hμ⟩ := hdiv
  have hf' : ∀ j, f' j = μ * F j := by
    intro j; apply mul_left_cancel₀ ha; rw [w2 a j, hμ]; ring
  obtain ⟨hne', e'⟩ := rep' x.1 mW v hv
  have hev : (fun i => eval v.1 (f' i)) = fun i => eval v.1 μ * evT F v.1 i := by
    funext i; simp [hf' i, evT]
  have hμ0 : eval v.1 μ ≠ 0 := by
    intro h0; apply hne'; rw [hev]; funext i; simp [h0]
  have hF' : evT F v.1 ≠ 0 := by
    intro h0; apply hne'; rw [hev]; funext i; simp [congrFun h0 i]
  refine ⟨hF', ?_⟩
  change (φ ⟨x.1, hW mW⟩).1 = _
  rw [e', mkP2_eq]
  refine ⟨(eval v.1 μ)⁻¹, inv_ne_zero hμ0, fun i => ?_⟩
  simp only [evT, hf' i, map_mul]; field_simp

lemma eval_bind (F : Tri k) (g : MvPolynomial (Fin 3) k) (v : Fin 3 → k) :
    eval v (bind₁ F g) = eval (evT F v) g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p i hp => simp [hp, evT]

lemma uni_eval (P : MvPolynomial (Fin 3) k) (w : Fin 3 → k) (j : Fin 3) (t : k) :
    Polynomial.eval t (MvPolynomial.aeval
      (fun i => if i = j then Polynomial.X else Polynomial.C (w i)) P) =
      eval (Function.update w j t) P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, hp, aeval_X, eval_X]
    congr 1
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi, Function.update_of_ne hi]

lemma line_const [IsAlgClosed k] (P : MvPolynomial (Fin 3) k) (w : Fin 3 → k) (j : Fin 3)
    (h : ∀ t, eval (Function.update w j t) P ≠ 0) :
    ∀ t, eval (Function.update w j t) P = eval (Function.update w j 0) P := by
  classical
  set q : Polynomial k := MvPolynomial.aeval
    (fun i => if i = j then Polynomial.X else Polynomial.C (w i)) P
  have hq : ∀ t, q.eval t = eval (Function.update w j t) P := fun t => uni_eval P w j t
  have hdeg : q.degree = 0 := by
    by_contra hd
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root q hd
    exact h t (by rw [← hq]; exact ht)
  intro t
  rw [← hq, ← hq, Polynomial.eq_C_of_degree_eq_zero hdeg]; simp

lemma const2 [IsAlgClosed k] (P : MvPolynomial (Fin 3) k) (h : ∀ a b : k, eval ![a, b, 1] P ≠ 0) :
    ∀ a b : k, eval ![a, b, 1] P = eval ![0, 0, 1] P := by
  intro a b
  have e1 : ∀ t, Function.update ![a, b, 1] 0 t = ![t, b, 1] := by
    intro t; funext i; fin_cases i <;> simp
  have e2 : ∀ t, Function.update ![0, b, 1] 1 t = ![0, t, 1] := by
    intro t; funext i; fin_cases i <;> simp
  have h1 := line_const P ![a, b, 1] 0 (fun t => by rw [e1]; exact h t b) a
  have h2 := line_const P ![0, b, 1] 1 (fun t => by rw [e2]; exact h 0 t) b
  rw [e1, e1] at h1; rw [e2, e2] at h2
  rw [h1, h2]

lemma lin_add {p : MvPolynomial (Fin 3) k} (hp : p.IsHomogeneous 1) (v w : Fin 3 → k) :
    eval (v + w) p = eval v p + eval w p := by
  have : p ∈ MvPolynomial.homogeneousSubmodule (Fin 3) k 1 := hp
  rw [homogeneousSubmodule_one_eq_span_X, Submodule.mem_span_range_iff_exists_fun] at this
  obtain ⟨c, rfl⟩ := this
  simp [Finset.sum_add_distrib, mul_add]

def One3 (u : Fin 3 → k) : Prop := (u 1 = 0 ∧ u 2 = 0) ∨ (u 0 = 0 ∧ u 2 = 0) ∨ (u 0 = 0 ∧ u 1 = 0)

lemma nz3 (u : Fin 3 → k) (hu : u ≠ 0) : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := vec_ne ⟨u, hu⟩

lemma prop_of (a b : Fin 3 → k) (ha : a ≠ 0) (hb : b ≠ 0) (Za : One3 a) (Zb : One3 b)
    (Zab : One3 (a + b)) : ∃ c : k, ∀ i, b i = c * a i := by
  unfold One3 at Za Zb Zab
  simp only [Pi.add_apply] at Zab
  have na := nz3 a ha; have nb := nz3 b hb
  rcases Za with ⟨a1, a2⟩ | ⟨a0, a2⟩ | ⟨a0, a1⟩ <;>
  rcases Zb with ⟨b1, b2⟩ | ⟨b0, b2⟩ | ⟨b0, b1⟩
  · have h0 : a 0 ≠ 0 := by simp_all
    exact ⟨b 0 / a 0, fun i => by fin_cases i <;> simp [a1, a2, b1, b2, h0]⟩
  · exfalso; simp_all
  · exfalso; simp_all
  · exfalso; simp_all
  · have h0 : a 1 ≠ 0 := by simp_all
    exact ⟨b 1 / a 1, fun i => by fin_cases i <;> simp [a0, a2, b0, b2, h0]⟩
  · exfalso; simp_all
  · exfalso; simp_all
  · exfalso; simp_all
  · have h0 : a 2 ≠ 0 := by simp_all
    exact ⟨b 2 / a 2, fun i => by fin_cases i <;> simp [a0, a1, b0, b1, h0]⟩

end X183G

namespace X183G

variable {k : Type} [Field k]

lemma inX (v : P2Vec k) (hv : v.1 2 ≠ 0) : pm v ∈ X_collinear k := by
  simp only [X_collinear, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨fun h => hv ((mem100 v).mp h).2, fun h => hv ((mem010 v).mp h).2,
    fun h => hv ((mem110 v).mp h).2⟩

theorem not_iso [IsAlgClosed k] : ¬ AreIsomorphic (X_collinear k) (Y_noncollinear k) := by
  classical
  rintro ⟨φ, ψ, hφ, hψ, hψφ, _⟩
  have p001X : pt001 k ∈ X_collinear k := by
    simp only [X_collinear, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨d001_100, d001_010, d001_110⟩
  have p110Y : pt110 k ∈ Y_noncollinear k := by
    simp only [Y_noncollinear, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or]
    exact ⟨d110_100, d110_010, d110_001⟩
  obtain ⟨d, F, hF, rF⟩ := global_rep hφ ⟨_, p001X⟩
  obtain ⟨e, G, hG, rG⟩ := global_rep hψ ⟨_, p110Y⟩
  set Q : Tri k := fun i => bind₁ F (G i) with hQdef
  have hQ : ∀ i, (Q i).IsHomogeneous (d * e) := fun i => by
    have := (hG i).aeval F hF
    rwa [aeval_eq_bind₁] at this
  have evQ : ∀ v, evT Q v = evT G (evT F v) := fun v => funext fun i => eval_bind F (G i) v
  have S2 : ∀ v : P2Vec k, pm v ∈ X_collinear k →
      evT Q v.1 ≠ 0 ∧ ∃ c : k, c ≠ 0 ∧ ∀ i, evT Q v.1 i = c * v.1 i := by
    intro v hv
    obtain ⟨h1, e1⟩ := rF ⟨pm v, hv⟩ v rfl
    obtain ⟨h2, e2⟩ := rG (φ ⟨pm v, hv⟩) ⟨evT F v.1, h1⟩ e1.symm
    rw [hψφ] at e2
    rw [evQ]
    exact ⟨h2, (rel_iff v _ h2).mp e2⟩
  have S3 : ∀ i j, Q i * X j = Q j * X i := by
    intro i j
    have : (Q i * X j - Q j * X i) * X 2 = 0 := by
      apply MvPolynomial.funext; intro x
      simp only [map_mul, map_sub, eval_X, map_zero]
      by_cases hx : x 2 = 0
      · simp [hx]
      have hx0 : x ≠ 0 := fun h => hx (by simp [h])
      obtain ⟨_, c, _, hc⟩ := S2 ⟨x, hx0⟩ (inX ⟨x, hx0⟩ hx)
      have ci := hc i; have cj := hc j
      simp only [evT] at ci cj
      rw [ci, cj]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (X_ne_zero _))
  set κ := eval ![0, 0, 1] (Q 2) with hκ
  have S4 : ∀ a b : k, eval ![a, b, 1] (Q 2) ≠ 0 := by
    intro a b
    have hv : (![a, b, 1] : Fin 3 → k) ≠ 0 := fun h => one_ne_zero (congrFun h 2)
    obtain ⟨_, c, hc0, hc⟩ := S2 ⟨_, hv⟩ (inX ⟨_, hv⟩ (by simp))
    have := hc 2; simp only [evT] at this; rw [this]; simpa using hc0
  have κne : κ ≠ 0 := S4 0 0
  have hconst := const2 (Q 2) S4
  have S5 : Q 2 = C κ * X 2 ^ (d * e) := by
    have : (Q 2 - C κ * X 2 ^ (d * e)) * X 2 = 0 := by
      apply MvPolynomial.funext; intro x
      simp only [map_mul, map_sub, eval_X, map_zero, map_pow, eval_C]
      by_cases hx : x 2 = 0
      · simp [hx]
      have hsc := hom_scale (hQ 2) (x 2) ![x 0 / x 2, x 1 / x 2, 1]
      have hxe : (fun i => x 2 * (![x 0 / x 2, x 1 / x 2, 1] : Fin 3 → k) i) = x := by
        funext i; fin_cases i <;> simp [hx, mul_div_cancel₀]
      rw [hxe, hconst] at hsc
      rw [hsc]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (X_ne_zero _))
  have hm1 : 1 ≤ d * e := by
    by_contra h0
    have hm0 : d * e = 0 := by omega
    have h := S3 0 2
    rw [S5, hm0, pow_zero, mul_one] at h
    have h' := congrArg (eval ![1, 0, 0]) h
    simp at h'
    exact κne h'.symm
  have S6 : ∀ i, Q i = C κ * X 2 ^ (d * e - 1) * X i := by
    intro i
    have h := S3 i 2
    rw [S5] at h
    apply mul_right_cancel₀ (X_ne_zero (2 : Fin 3) : (X 2 : MvPolynomial (Fin 3) k) ≠ 0)
    rw [h]
    obtain ⟨n, hn⟩ : ∃ n, d * e = n + 1 := ⟨d * e - 1, by omega⟩
    rw [hn, show n + 1 - 1 = n by omega]; ring
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  have hm : d * e = 1 := by
    by_contra hne
    have hv : (![1, t, 0] : Fin 3 → k) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    have inv : pm ⟨_, hv⟩ ∈ X_collinear k := by
      simp only [X_collinear, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        not_or, mem100, mem010, mem110]
      simp [ht.1, Ne.symm ht.2]
    obtain ⟨hQ0, _⟩ := S2 _ inv
    apply hQ0; funext i; simp only [evT]; rw [S6 i]
    obtain ⟨n, hn⟩ : ∃ n, d * e - 1 = n + 1 := ⟨d * e - 2, by omega⟩
    rw [hn]; simp
  have hd1 : d = 1 := Nat.eq_one_of_mul_eq_one_right hm
  have he1 : e = 1 := Nat.eq_one_of_mul_eq_one_left hm
  have Qv : ∀ v : Fin 3 → k, evT G (evT F v) = fun i => κ * v i := by
    intro v; rw [← evQ]; funext i; simp only [evT]; rw [S6 i, hm]; simp
  have S8 : ∀ r : P2Vec k, pm r ∉ X_collinear k → evT F r.1 ≠ 0 ∧ One3 (evT F r.1) := by
    intro r hr
    have hu : evT F r.1 ≠ 0 := by
      intro h0
      have h := Qv r.1
      rw [h0] at h
      have hz : evT G 0 = 0 := by
        funext i
        have := hom_scale (hG i) 0 0
        rw [he1] at this
        simp only [evT, Pi.zero_apply]
        simpa using this
      rw [hz] at h
      apply r.2; funext i
      have := congrFun h i
      simp only [Pi.zero_apply] at this
      exact (mul_eq_zero.mp this.symm).resolve_left κne
    refine ⟨hu, ?_⟩
    by_cases hY : pm ⟨evT F r.1, hu⟩ ∈ Y_noncollinear k
    · exfalso
      obtain ⟨h2, e2⟩ := rG ⟨_, hY⟩ ⟨evT F r.1, hu⟩ rfl
      apply hr
      have : pm r = (ψ ⟨_, hY⟩).1 := by
        rw [e2]
        exact (rel_iff r _ h2).mpr ⟨κ, κne, fun i => by rw [Qv]⟩
      rw [this]; exact (ψ _).2
    · simp only [Y_noncollinear, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        not_not] at hY
      rcases hY with h | h | h
      · exact Or.inl ((mem100 _).mp h)
      · exact Or.inr (Or.inl ((mem010 _).mp h))
      · exact Or.inr (Or.inr ((mem001 _).mp h))
  have notX : ∀ r : P2Vec k, r.1 2 = 0 → (r.1 1 = 0 ∨ r.1 0 = 0 ∨ r.1 0 = r.1 1) →
      pm r ∉ X_collinear k := by
    intro r h2 h
    simp only [X_collinear, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_not,
      mem100, mem010, mem110]
    tauto
  have v0 : (![1, 0, 0] : Fin 3 → k) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have v1 : (![0, 1, 0] : Fin 3 → k) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  have v01 : (![1, 1, 0] : Fin 3 → k) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  obtain ⟨ha, Za⟩ := S8 ⟨_, v0⟩ (notX _ (by simp) (by simp))
  obtain ⟨hb, Zb⟩ := S8 ⟨_, v1⟩ (notX _ (by simp) (by simp))
  obtain ⟨_, Zab⟩ := S8 ⟨_, v01⟩ (notX _ (by simp) (by simp))
  have hadd : evT F ![1, 1, 0] = evT F ![1, 0, 0] + evT F ![0, 1, 0] := by
    have e3 : (![1, 1, 0] : Fin 3 → k) = ![1, 0, 0] + ![0, 1, 0] := by
      funext j; fin_cases j <;> simp
    funext i; simp only [evT, Pi.add_apply]
    rw [e3, lin_add (hd1 ▸ hF i)]
  simp only at Zab ha hb Za Zb
  rw [hadd] at Zab
  obtain ⟨c, hc⟩ := prop_of _ _ ha hb Za Zb Zab
  have hGb : evT G (evT F ![0, 1, 0]) = fun i => c * evT G (evT F ![1, 0, 0]) i := by
    have hb' : evT F ![0, 1, 0] = fun i => c * evT F ![1, 0, 0] i := funext hc
    rw [hb']; funext i; simp only [evT]; rw [hom_scale (hG i), he1, pow_one]; rfl
  rw [Qv, Qv] at hGb
  have := congrFun hGb 1
  simp at this
  exact κne this

end X183G

theorem OMA.solution : type_of% @OMA.S_mo_497694.main := by
  intro k _ _
  exact ⟨X183G.open_X, X183G.open_Y, X183G.open_U, X183G.parts8.2.2.2.1, X183G.parts8.2.2.2.2.1,
    X183G.parts8.2.2.2.2.2.1, X183G.parts8.2.2.2.2.2.2.1, X183G.parts8.2.2.2.2.2.2.2,
    X183G.not_iso⟩
