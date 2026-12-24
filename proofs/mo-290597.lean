import OMAStatements.S_mo_290597
open OMA.S_mo_290597 Finset Filter Topology
noncomputable section
namespace Aux290597
variable {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]

lemma evsum {α : Type} (s : Finset α) (f : α → Form n) (x : Point n) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => simp [h, ih]

lemma shift (f : Form n) (x v : Point n) (t : ℝ) :
    f (t • v + x) = t * f.linear v + f x := by simpa using f.map_vadd x (t • v)

lemma base (f : Form n) (x : Point n) : f x = f.linear x + f 0 := by
  simpa using f.map_vadd (0 : Point n) x

lemma pick (p : ι → Form n) (x : Point n) : ∃ i, value p x = p i x := by
  obtain ⟨i, _, e⟩ := mem_image.mp (min'_mem _ (univ_nonempty.image (fun i => p i x)))
  exact ⟨i, e.symm⟩

lemma vle (p : ι → Form n) (x : Point n) (i : ι) : value p x ≤ p i x :=
  min'_le _ _ (mem_image_of_mem _ (mem_univ i))

omit [Nonempty ι] in
lemma near (p : ι → Form n) (x v : Point n) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, p i x < p j x → p i (t • v + x) < p j (t • v + x) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  simp only [shift]
  by_cases h : p i x < p j x
  · have e : ∀ᶠ t : ℝ in 𝓝 0, t * (p i).linear v + p i x < t * (p j).linear v + p j x :=
      (continuous_id.mul continuous_const |>.add continuous_const).continuousAt.eventually_lt
        (continuous_id.mul continuous_const |>.add continuous_const).continuousAt (by simpa)
    exact e.mono fun _ ht _ => ht
  · simp [h]

lemma generic (p : ι → Form n) (f : Form n) (z : Point n) (hz : f z = 0) :
    ∃ x, f x = 0 ∧ ∀ i j, p i x = p j x → ∀ y, f y = 0 → p i y = p j y := by
  classical
  let S := fun x : Point n => univ.filter fun ij : ι × ι => p ij.1 x < p ij.2 x
  let A := univ.filter fun s : Finset (ι × ι) => ∃ x, f x = 0 ∧ S x = s
  obtain ⟨s, hs, hmax⟩ := A.exists_max_image Finset.card ⟨S z, mem_filter.mpr ⟨mem_univ _, z,hz,rfl⟩⟩
  obtain ⟨x,hx,rfl⟩ := (mem_filter.mp hs).2
  have hm : ∀ u, f u = 0 → (S u).card ≤ (S x).card :=
    fun u hu => hmax _ (mem_filter.mpr ⟨mem_univ _,u,hu,rfl⟩)
  refine ⟨x,hx,fun i j e y hy => ?_⟩
  obtain ⟨t, ht, hp⟩ := ((near p x (y-x)).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)).exists
  let u := t • (y-x) + x
  change f x = 0 at hx
  have hu : f u = 0 := by
    dsimp [u]
    rw [shift, map_sub, hx]
    linear_combination t * (hy - hx - base f y + base f x)
  have sub : S x ⊆ S u := fun a ha => mem_filter.mpr
    ⟨mem_univ _, ht _ _ (mem_filter.mp ha).2⟩
  have eq := eq_of_subset_of_card_le sub (hm u hu)
  have ee : p i u = p j u := by
    have hh : ∀ a b, p a u < p b u → p a x < p b x := by
      intro a b hab
      have hh : (a,b) ∈ S u := mem_filter.mpr ⟨mem_univ _, hab⟩
      rw [← eq] at hh
      exact (mem_filter.mp hh).2
    exact le_antisymm (le_of_not_gt fun h => (hh _ _ h).ne e.symm)
      (le_of_not_gt fun h => (hh _ _ h).ne e)
  dsimp [u] at ee
  rw [shift, shift, e, add_left_inj] at ee
  have he := mul_left_cancel₀ hp.ne' ee
  rw [map_sub,map_sub] at he
  linarith [base (p i) y, base (p j) y, base (p i) x, base (p j) x]

variable {k : ℕ}

lemma strict (l r : Fin k → Form n) (a : Fin k) (x v : Point n)
    (h : l a x = r a x) (hv : (l a).linear v - (r a).linear v = 1)
    (t : ℝ) (ht : 0 < t) :
    (∑ i, min (l i (t • v + x)) (r i (t • v + x))) +
    (∑ i, min (l i (t • -v + x)) (r i (t • -v + x))) <
    2 * ∑ i, min (l i x) (r i x) := by
  rw [← sum_add_distrib, mul_sum]
  simp only [shift, map_neg]
  apply sum_lt_sum
  · intro i _
    rcases le_total (l i x) (r i x) with e|e
    · rw [min_eq_left e]
      exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans (by ring_nf; exact le_rfl)
    · rw [min_eq_right e]
      exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans (by ring_nf; exact le_rfl)
  · refine ⟨a, mem_univ _, ?_⟩
    rw [h, min_self]
    apply lt_of_le_of_lt (add_le_add (min_le_right _ _) (min_le_left _ _))
    nlinarith [congrArg (t * ·) hv]

lemma represent (p : ι → Form n) (l r : Fin k → Form n)
    (H : ∀ x, value p x = ∑ i, min (l i x) (r i x)) (a : Fin k) :
    ∃ (g : Form n) (ij : ι × ι) (w : ℝ), 0 ≤ w ∧
      ∀ y, min (l a y) (r a y) = g y + w * hinge p ij y := by
  let f := l a - r a
  have fe : ∀ y, f y = l a y - r a y := fun _ => rfl
  by_cases hf : ∀ v, f.linear v = 0
  · obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨r a + AffineMap.const ℝ _ (min (f 0) 0), (i,i), 0, le_rfl, fun y => ?_⟩
    have e := base f y
    rw [hf, zero_add, fe] at e
    rw [zero_mul, add_zero]
    change _ = r a y + min (f 0) 0
    grind
  push Not at hf
  obtain ⟨u,hu⟩ := hf
  let v := (f.linear u)⁻¹ • u
  have hv : f.linear v = 1 := by simp [v,hu]
  obtain ⟨x,hx,hgen⟩ := generic p f ((-f 0) • v + 0) (by rw [shift,hv]; ring)
  obtain ⟨t, ⟨h₁,h₂⟩,ht⟩ := (((near p x v).and (near p x (-v))).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)).exists
  obtain ⟨i,hi⟩ := pick p (t • v + x)
  obtain ⟨j,hj⟩ := pick p (t • -v + x)
  have ei : value p x = p i x := by
    obtain ⟨b,hb⟩ := pick p x
    exact (vle p x i).antisymm (le_of_not_gt fun e =>
      (h₁ b i (hb ▸ e)).not_ge (hi ▸ vle p _ b))
  have ej : value p x = p j x := by
    obtain ⟨b,hb⟩ := pick p x
    exact (vle p x j).antisymm (le_of_not_gt fun e =>
      (h₂ b j (hb ▸ e)).not_ge (hj ▸ vle p _ b))
  have hs := strict l r a x v (sub_eq_zero.mp ((fe x).symm.trans hx)) hv t ht
  rw [← H, ← H, ← H, hi, hj, shift, shift, map_neg] at hs
  let d := (p j).linear v - (p i).linear v
  have hd : 0 < d := by
    apply pos_of_mul_pos_right _ ht.le
    dsimp [d]
    linarith
  refine ⟨r a, (j,i), d⁻¹, by positivity, fun y => ?_⟩
  have e := hgen i j (ei.symm.trans ej) ((-f y) • v + y) (by rw [shift,hv]; ring)
  rw [shift,shift] at e
  have ed : p j y - p i y = d * f y := by dsimp [d]; linarith
  change _ = _ + d⁻¹ * min (p j y - p i y) 0
  rw [ed, ← mul_zero d, ← mul_min_of_nonneg _ _ hd.le, inv_mul_cancel_left₀ hd.ne', fe]
  grind

lemma factor {α : Type} [Fintype α] (l r : α → Form n) (f : Point n → ℝ)
    (h : ∀ x, f x = ∑ i, min (l i x) (r i x)) : BinomialFactorable f := by
  let e := (Fintype.equivFin α).symm
  exact ⟨_, l ∘ e, r ∘ e, fun x => (h x).trans (e.sum_comp (fun i => min (l i x) (r i x))).symm⟩

lemma coords (g : Form n) (x : Point n) :
    g x = g 0 + ∑ i, g.linear (Pi.single i 1) * x i := by
  have e : ∑ i, x i • (Pi.single i 1 : Point n) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [base, add_comm]
  congr 1
  conv => lhs; arg 2; rw [← e]
  simp [map_sum, mul_comm]

lemma forward (p : ι → Form n) (h : BinomialFactorable (value p)) :
    ∃ (b : ℝ) (u : Fin n → ℝ) (w : ι × ι → ℝ), (∀ h, 0 ≤ w h) ∧
      ∀ x, value p x = b + (∑ i, u i * x i) + ∑ h, w h * hinge p h x := by
  classical
  obtain ⟨k,l,r,H⟩ := h
  choose g ij w hw he using represent p l r H
  let G := ∑ a, g a
  refine ⟨G 0, fun i => G.linear (Pi.single i 1),
    fun h => ∑ a, if ij a = h then w a else 0,
    fun h => sum_nonneg fun a _ => by split <;> simp [hw], fun x => ?_⟩
  rw [H, ← coords]
  simp_rw [he, sum_add_distrib, sum_mul]
  rw [show G x = ∑ a, g a x from evsum _ _ _, sum_comm (s := (univ : Finset (ι × ι)))]
  simp [ite_mul]

lemma backward (p : ι → Form n) (b : ℝ) (u : Fin n → ℝ) (w : ι × ι → ℝ)
    (hw : ∀ h, 0 ≤ w h)
    (H : ∀ x, value p x = b + (∑ i, u i * x i) + ∑ h, w h * hinge p h x) :
    BinomialFactorable (value p) := by
  let g : Form n := AffineMap.const ℝ _ b + ∑ i, u i • AffineMap.proj i
  let l : ι × ι → Form n := fun h => w h • (p h.1 - p h.2)
  apply factor (Option.elim · g l) (Option.elim · g (fun _ => 0))
  intro x
  rw [H, Fintype.sum_option]
  have eg : g x = b + ∑ i, u i * x i := by
    change b + (∑ i, u i • (AffineMap.proj i : Form n)) x = _
    rw [evsum]
    rfl
  change _ = min (g x) (g x) + ∑ h, min (l h x) 0
  rw [min_self, eg]
  congr 1
  refine sum_congr rfl fun h _ => ?_
  rw [hinge, mul_min_of_nonneg _ _ (hw h), mul_zero]
  rfl

lemma sample (p : ι → Form n) :
    ∃ s : Finset (Point n), Submodule.span ℝ (features p '' (↑s : Set (Point n))) =
          Submodule.span ℝ (Set.range (features p)) := by
  classical
  obtain ⟨t,ht,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range (features p))
    (R := ℝ)).mp (isNoetherian_def.mp inferInstance _)
  let pickX := fun a : ↥t => (ht a.property).choose
  refine ⟨univ.image pickX, ?_⟩
  have eq : features p '' (↑(univ.image pickX) : Set (Point n)) = ↑t := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact ((ht a.property).choose_spec.symm ▸ a.property : features p (pickX a) ∈ t)
    · intro hy
      exact ⟨_, mem_image_of_mem pickX (mem_univ (⟨y,hy⟩ : ↥t)), (ht hy).choose_spec⟩
  rw [eq]
  exact he.symm

lemma extend (p : ι → Form n) (s : Finset (Point n))
    (hs : Submodule.span ℝ (features p '' (↑s : Set (Point n))) =
          Submodule.span ℝ (Set.range (features p)))
    (b : ℝ) (u : Fin n → ℝ) (w : ι × ι → ℝ)
    (H : ∀ x ∈ s, value p x = b + (∑ i, u i * x i) + ∑ h, w h * hinge p h x)
    (x : Point n) : value p x = b + (∑ i, u i * x i) + ∑ h, w h * hinge p h x := by
  let P := fun y : Features n ι => y (.inr none) = b * y (.inl none) +
    (∑ i, u i * y (.inl (some i))) + ∑ h, w h * y (.inr (some h))
  suffices P (features p x) by simpa [P,features] using this
  have hx : features p x ∈ Submodule.span ℝ (features p '' (↑s : Set (Point n))) :=
    hs.symm ▸ Submodule.subset_span (Set.mem_range_self x)
  generalize features p x = y at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z,hz,rfl⟩ := hy
    simpa [P,features] using H z hz
  | zero => simp [P]
  | add y z _ _ hy hz =>
    simp only [P, Pi.add_apply, mul_add, sum_add_distrib] at *
    linarith
  | smul a y _ hy =>
    simp only [P, Pi.smul_apply, smul_eq_mul] at *
    rw [hy, mul_add, mul_add, mul_left_comm a b, mul_sum, mul_sum]
    simp only [mul_left_comm a]

def A : Fin 6 → Fin 3 → ℕ :=
  ![![5,3,1], ![5,1,3], ![3,5,1], ![1,5,3], ![3,1,5], ![1,3,5]]
def B : Fin 6 → Fin 3 → ℕ :=
  ![![6,2,1], ![6,1,2], ![2,6,1], ![1,6,2], ![2,1,6], ![1,2,6]]
def P (i : Fin 6) := monomial (A i) 0
def Q (i : Fin 6) := monomial (B i) 0

lemma vec (a b c : ℕ) : ![a,b,c] 2 = c := rfl
lemma vecr (a b c : ℝ) : ![a,b,c] 2 = c := rfl

lemma monoEval (a : Fin 3 → ℕ) (x : Point 3) :
    monomial a 0 x = a 0 * x 0 + a 1 * x 1 + a 2 * x 2 := by
  change (0 : ℝ) + (∑ i, (a i : ℝ) • (AffineMap.proj i : Form 3)) x = _
  rw [zero_add, evsum, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  rw [← add_assoc]
  rfl

lemma distinct (p : Fin 6 → Form 3) (hz : ∀ i, p i 0 = 0)
    (hi : Function.Injective fun i => p i ![1,10,100]) :
    Function.Injective fun i => (p i).linear := by
  intro i j h
  apply hi
  dsimp at h ⊢
  rw [base, base (p j), hz, hz, h]

lemma same (i : Fin 6) (x : Point 3) :
    (∀ j, P i x ≤ P j x) ↔ (∀ j, Q i x ≤ Q j x) := by
  fin_cases i <;> norm_num [Fin.forall_fin_succ, P,Q,A,B,monoEval, vec,vecr] <;> grind

lemma bends : Bend P = Bend Q := by
  have hp := distinct P (by intro i; simp [P,monoEval])
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [P,A,monoEval, vec,vecr])
  have hq := distinct Q (by intro i; simp [Q,monoEval])
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [Q,B,monoEval, vec,vecr])
  ext x
  change (∃ i j, (P i).linear ≠ (P j).linear ∧ P i x = P j x ∧ ∀ k, P i x ≤ P k x) ↔
    (∃ i j, (Q i).linear ≠ (Q j).linear ∧ Q i x = Q j x ∧ ∀ k, Q i x ≤ Q k x)
  constructor
  · rintro ⟨i,j,h,e,m⟩
    have a := (same i x).mp m
    have b := (same j x).mp (by rwa [← e])
    exact ⟨i,j,fun eq => h (congrArg (fun i => (P i).linear) (hq eq)), (a j).antisymm (b i),a⟩
  · rintro ⟨i,j,h,e,m⟩
    have a := (same i x).mpr m
    have b := (same j x).mpr (by rwa [← e])
    exact ⟨i,j,fun eq => h (congrArg (fun i => (Q i).linear) (hp eq)), (a j).antisymm (b i),a⟩

lemma good : BinomialFactorable (value P) := by
  let f : Fin 3 → Form 3 := fun i => (2 : ℝ) • AffineMap.proj i
  let g := monomial (n := 3) ![1,1,1] 0
  refine ⟨4, ![g,f 0,f 0,f 1], ![g,f 1,f 2,f 2], fun x => ?_⟩
  obtain ⟨i,hi⟩ := pick P x
  have hm : ∀ j, P i x ≤ P j x := fun j => hi ▸ vle P x j
  rw [hi]
  simp [Fin.sum_univ_succ]
  change P i x = g x + (min (2 * x 0) (2 * x 1) + (min (2 * x 0) (2 * x 2) +
    min (2 * x 1) (2 * x 2)))
  fin_cases i <;> norm_num [Fin.forall_fin_succ, P,A,monoEval,vec,vecr,g] at hm ⊢ <;> grind

lemma oddOne (l r : Form n) :
    ∃ L : Point n →ₗ[ℝ] ℝ, ∀ v, ∀ᶠ t : ℝ in 𝓝 0,
      min (l (t • v)) (r (t • v)) - min (l (t • -v)) (r (t • -v)) = t * L v := by
  let p : Bool → Form n := fun b => if b then l else r
  have aux (v : Point n) : ∀ᶠ t : ℝ in 𝓝 0,
      (l 0 < r 0 → l (t • v) < r (t • v)) ∧ (r 0 < l 0 → r (t • v) < l (t • v)) := by
    filter_upwards [near p 0 v] with t ht
    simpa [p] using And.intro (ht true false) (ht false true)
  rcases lt_trichotomy (l 0) (r 0) with h|h|h
  · refine ⟨l.linear + l.linear, fun v => ?_⟩
    filter_upwards [aux v, aux (-v)] with t a b
    rw [min_eq_left (a.1 h).le, min_eq_left (b.1 h).le, base, base l (t • -v)]
    simp [map_smul]; ring
  · refine ⟨l.linear + r.linear, fun v => Eventually.of_forall fun t => ?_⟩
    rw [base l (t • v), base r (t • v), base l (t • -v), base r (t • -v)]
    simp only [map_smul,smul_eq_mul,map_neg,LinearMap.add_apply,h,mul_add,mul_neg]
    grind
  · refine ⟨r.linear + r.linear, fun v => ?_⟩
    filter_upwards [aux v, aux (-v)] with t a b
    rw [min_eq_right (a.2 h).le, min_eq_right (b.2 h).le, base, base r (t • -v)]
    simp [map_smul]; ring

lemma oddSum (f : Point n → ℝ) (hf : BinomialFactorable f) (v w : Point n) :
    ∀ᶠ t : ℝ in 𝓝 0, f (t • v) - f (t • -v) + (f (t • w) - f (t • -w)) =
      f (t • (v+w)) - f (t • -(v+w)) := by
  obtain ⟨k,l,r,H⟩ := hf
  choose L h using fun i => oddOne (l i) (r i)
  filter_upwards [eventually_all.mpr (fun i => h i v), eventually_all.mpr (fun i => h i w),
    eventually_all.mpr (fun i => h i (v+w))] with t a b c
  simp only [H, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [a i,b i,c i,map_add,mul_add]

lemma evalQ (x : Point 3) (a : ℝ) (ha : ∃ i, Q i x = a)
    (hb : ∀ j, a ≤ Q j x) : value Q x = a := by
  obtain ⟨i,ha⟩ := ha
  obtain ⟨j,hj⟩ := pick Q x
  exact ((vle Q x i).trans_eq ha).antisymm (hj.symm ▸ hb j)

lemma bad : ¬ BinomialFactorable (value Q) := by
  intro hf
  let v : Point 3 := ![1,0,0]
  let w : Point 3 := ![0,1,0]
  obtain ⟨t,h,ht⟩ := ((oddSum _ hf v w).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)).exists
  have a : value Q (t • v) = t := by
    apply evalQ <;> norm_num [Fin.exists_fin_succ,Fin.forall_fin_succ,Q,B,monoEval,v,vec,vecr]
    grind
  have b : value Q (t • -v) = -6*t := by
    apply evalQ <;> norm_num [Fin.exists_fin_succ,Fin.forall_fin_succ,Q,B,monoEval,v,vec,vecr]
    grind
  have c : value Q (t • w) = t := by
    apply evalQ <;> norm_num [Fin.exists_fin_succ,Fin.forall_fin_succ,Q,B,monoEval,w,vec,vecr]
    grind
  have d : value Q (t • -w) = -6*t := by
    apply evalQ <;> norm_num [Fin.exists_fin_succ,Fin.forall_fin_succ,Q,B,monoEval,w,vec,vecr]
    grind
  have e : value Q (t • (v+w)) = 3*t := by
    apply evalQ <;> norm_num [Fin.exists_fin_succ,Fin.forall_fin_succ,Q,B,monoEval,v,w,vec,vecr] <;> grind
  have g : value Q (t • -(v+w)) = -8*t := by
    apply evalQ <;> norm_num [Fin.exists_fin_succ,Fin.forall_fin_succ,Q,B,monoEval,v,w,vec,vecr] <;> grind
  linarith

end Aux290597
open Aux290597

theorem OMA.solution : type_of% @OMA.S_mo_290597.main := by
  constructor
  · intro n ι _ _ a c _
    let p := fun i => monomial (a i) (c i)
    obtain ⟨s,hs⟩ := sample p
    refine ⟨s,hs,?_,?_⟩
    · intro h
      obtain ⟨b,u,w,hw,H⟩ := forward p h
      exact ⟨b,u,w,hw,fun x _ => H x⟩
    · rintro ⟨b,u,w,hw,H⟩
      exact backward p b u w hw (extend p s hs b u w H)
  · refine ⟨9,5,5,A,B,fun _ => 0,fun _ => 0,?_,?_,?_,?_,bends,good,bad⟩
    all_goals decide
