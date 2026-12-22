import OMAStatements.S_mo_268144
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

open OMA.S_mo_268144 Filter Topology

namespace OMA.Corners

variable {m k n l p r : ℕ}

private def Form (D : Prop) (k d : ℕ) (u : Fin m → ℝ) (g : (Fin m → ℝ) → ℝ) : Prop :=
  ∃ V, IsOpen V ∧ u ∈ V ∧
    ((∀ x ∈ V ∩ cornerModel m k, g x = 0) ∨
     ∃ (a : Fin m → ℕ) (F : (Fin m → ℝ) → ℝ),
       (D → (∑ i ∈ bdyIndices m k, a i) ≤ d) ∧ ContDiffOn ℝ (⊤ : ℕ∞) F V ∧
       (∀ x ∈ V, 0 < F x) ∧
       (∀ x ∈ V ∩ cornerModel m k, g x = F x * ∏ i ∈ bdyIndices m k, x i ^ a i))

private def Regular (D : Prop) (m k n l : ℕ) (f : (Fin m → ℝ) → Fin n → ℝ) :=
  IsWeaklySmooth m k n l f ∧ ∀ u ∈ cornerModel m k, ∀ j : Fin n, j.val < l →
    Form D k 1 u (fun x => f x j)

private lemma joyce (f : (Fin m → ℝ) → Fin n → ℝ) :
    IsJoyceSmooth m k n l f ↔ Regular False m k n l f := by
  simp [IsJoyceSmooth, Regular, Form]

private lemma strong (f : (Fin m → ℝ) → Fin n → ℝ) :
    IsStronglySmooth m k n l f ↔ Regular True m k n l f := by
  simp [IsStronglySmooth, Regular, Form]

variable {D : Prop} {d e : ℕ} {u : Fin m → ℝ} {g h : (Fin m → ℝ) → ℝ}

private lemma unitForm {V : Set (Fin m → ℝ)} (o : IsOpen V) (v : u ∈ V)
    (s : ContDiffOn ℝ (⊤ : ℕ∞) g V) (pos : ∀ x ∈ V, 0 < g x) :
    Form D k d u g :=
  ⟨V, o, v, Or.inr ⟨fun _ => 0, g, by simp, s, pos, by simp⟩⟩

private lemma mulForm (hg : Form D k d u g) (hh : Form D k e u h) :
    Form D k (d + e) u (fun x => g x * h x) := by
  obtain ⟨V, o, v, A⟩ := hg
  obtain ⟨W, q, w, B⟩ := hh
  refine ⟨V ∩ W, o.inter q, ⟨v, w⟩, ?_⟩
  rcases A with z | ⟨a, F, da, s, pos, fac⟩
  · exact Or.inl fun x hx => by simp only [z x ⟨hx.1.1, hx.2⟩, zero_mul]
  rcases B with z | ⟨b, G, db, t, pos', fac'⟩
  · exact Or.inl fun x hx => by simp only [z x ⟨hx.1.2, hx.2⟩, mul_zero]
  refine Or.inr ⟨fun i => a i + b i, fun x => F x * G x, ?_,
    (s.mono Set.inter_subset_left).mul (t.mono Set.inter_subset_right),
    fun x hx => mul_pos (pos x hx.1) (pos' x hx.2), ?_⟩
  · rw [Finset.sum_add_distrib]
    exact fun hd => Nat.add_le_add (da hd) (db hd)
  · intro x hx
    simp only [fac x ⟨hx.1.1, hx.2⟩, fac' x ⟨hx.1.2, hx.2⟩]
    simp only [pow_add, Finset.prod_mul_distrib]
    ring

private lemma powForm (hg : Form D k 1 u g) (b : ℕ) :
    Form D k b u (fun x => g x ^ b) := by
  induction b with
  | zero =>
    simp only [pow_zero]
    exact unitForm isOpen_univ (Set.mem_univ _) contDiffOn_const (fun _ _ => one_pos)
  | succ b ih =>
    simp only [pow_succ]
    exact mulForm ih hg

private lemma prodForm (S : Finset (Fin n)) (b : Fin n → ℕ) (f : (Fin m → ℝ) → Fin n → ℝ)
    (hf : ∀ j ∈ S, Form D k 1 u (fun x => f x j)) :
    Form D k (∑ j ∈ S, b j) u (fun x => ∏ j ∈ S, f x j ^ b j) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact unitForm isOpen_univ (Set.mem_univ _) contDiffOn_const (fun _ _ => one_pos)
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj, Finset.prod_insert hj]
    exact mulForm (powForm (hf j (Finset.mem_insert_self _ _)) _)
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma weakComp (m k n l p r : ℕ)
    (f : (Fin m → ℝ) → Fin n → ℝ) (G : (Fin n → ℝ) → Fin p → ℝ)
    (hf : IsWeaklySmooth m k n l f) (hg : IsWeaklySmooth n l p r G) :
    IsWeaklySmooth m k p r (G ∘ f) := by
  obtain ⟨a, U, o, sub, s⟩ := hf
  obtain ⟨b, W, q, inc, t⟩ := hg
  exact ⟨b.comp a, U ∩ f ⁻¹' W, s.continuousOn.isOpen_inter_preimage o q,
    fun _ hx => ⟨sub hx, inc (a hx)⟩,
    t.comp (s.mono Set.inter_subset_left) (fun _ hx => hx.2)⟩

private lemma regComp {f : (Fin m → ℝ) → Fin n → ℝ} {G : (Fin n → ℝ) → Fin p → ℝ}
    (hf : Regular D m k n l f) (hg : Regular D n l p r G) :
    Regular D m k p r (G ∘ f) := by
  refine ⟨weakComp _ _ _ _ _ _ _ _ hf.1 hg.1, ?_⟩
  intro x hx j hj
  obtain ⟨a, U, o, sub, s⟩ := hf.1
  obtain ⟨W, q, w, H⟩ := hg.2 (f x) (a hx) j hj
  let V := U ∩ f ⁻¹' W
  have ov : IsOpen V := s.continuousOn.isOpen_inter_preimage o q
  have xv : x ∈ V := ⟨sub hx, w⟩
  rcases H with z | ⟨b, F, db, t, pos, fac⟩
  · exact ⟨V, ov, xv, Or.inl fun y hy => z (f y) ⟨hy.1.2, a hy.2⟩⟩
  have hF : Form D k 0 x (F ∘ f) :=
    unitForm ov xv (t.comp (s.mono Set.inter_subset_left) (fun _ hy => hy.2))
      (fun y hy => pos (f y) hy.2)
  obtain ⟨T, ot, xt, A⟩ := mulForm hF (prodForm (bdyIndices n l) b f
    (fun i hi => hf.2 x hx i (Finset.mem_filter.mp hi).2))
  refine ⟨V ∩ T, ov.inter ot, ⟨xv, xt⟩, ?_⟩
  rcases A with z | ⟨c, P, dc, sp, pp, eq⟩
  · left
    intro y hy
    exact (fac (f y) ⟨hy.1.1.2, a hy.2⟩).trans (z y ⟨hy.1.2, hy.2⟩)
  · refine Or.inr ⟨c, P, fun hd => (dc hd).trans (by simpa using db hd),
      sp.mono Set.inter_subset_right, fun y hy => pp y hy.2, fun y hy => ?_⟩
    exact (fac (f y) ⟨hy.1.1.2, a hy.2⟩).trans (eq y ⟨hy.1.2, hy.2⟩)

private lemma coord (i : Fin m) (hi : i.val < k) :
    Form True k 1 u (fun x => x i) := by
  have hi' : i ∈ bdyIndices m k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, Or.inr
    ⟨fun r => if r = i then 1 else 0, fun _ => 1, by simp [hi'],
      contDiffOn_const, fun _ _ => one_pos, by simp [hi']⟩⟩

private lemma identity (m k : ℕ) : IsStronglySmooth m k m k id :=
  (strong _).mpr ⟨⟨fun _ h => h, Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_id⟩,
    fun _ _ i hi => coord i hi⟩

private lemma inclusion (m k : ℕ) : IsStronglySmooth m k (m+1) (k+1) (bdyIncl m) := by
  apply (strong _).mpr
  refine ⟨⟨?_, Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_pi.mpr ?_⟩, ?_⟩
  · intro x hx j
    cases j using Fin.cases with
    | zero => simp [bdyIncl]
    | succ i =>
      intro hi
      simpa [bdyIncl] using hx i (Nat.succ_lt_succ_iff.mp hi)
  · intro j
    cases j using Fin.cases with
    | zero => simp only [bdyIncl, Fin.cons_zero]; exact contDiffOn_const
    | succ i => simp only [bdyIncl, Fin.cons_succ]; exact contDiffOn_apply ℝ ℝ i _
  · intro x hx j
    cases j using Fin.cases with
    | zero =>
      intro _
      exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, Or.inl (by simp [bdyIncl])⟩
    | succ i =>
      intro hi
      simp only [bdyIncl, Fin.cons_succ]
      exact coord i (Nat.succ_lt_succ_iff.mp hi)

private lemma inside : cornerInterior m k ⊆ cornerModel m k :=
  fun _ hx i hi => (hx i hi).le

private lemma preserves (m k n l : ℕ) (f : (Fin m → ℝ) → Fin n → ℝ)
    (hf : IsInteriorJoyceSmooth m k n l f) :
    Set.MapsTo f (cornerInterior m k) (cornerInterior n l) := by
  intro x hx j hj
  obtain ⟨V, _, v, a, F, _, pos, fac⟩ := hf.2 x (inside hx) j hj
  rw [fac x ⟨v, inside hx⟩]
  exact mul_pos (pos x v) (Finset.prod_pos fun i hi => pow_pos (hx i (Finset.mem_filter.mp hi).2) _)

private lemma sqWeak (k : ℕ) : IsWeaklySmooth 1 k 1 1 sqMap :=
  ⟨fun x _ _ _ => sq_nonneg (x 0), Set.univ, isOpen_univ, Set.subset_univ _,
    contDiffOn_pi.mpr fun _ => (contDiffOn_apply ℝ ℝ (0 : Fin 1) Set.univ).pow 2⟩

private lemma oneBdy : bdyIndices 1 1 = {0} := by decide

private lemma sqInterior : IsInteriorJoyceSmooth 1 1 1 1 sqMap :=
  ⟨sqWeak 1, fun _ _ _ _ => ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ => 2,
    fun _ => 1, contDiffOn_const, fun _ _ => one_pos, by simp [oneBdy, sqMap]⟩⟩

private lemma nearZero {V : Set (Fin m → ℝ)} (o : IsOpen V) (v : 0 ∈ V)
    (y : Fin m → ℝ) : ∃ t : ℝ, 0 < t ∧ t • y ∈ V := by
  have h : Tendsto (fun t : ℝ => t • y) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t • y) := continuous_id.smul continuous_const
    simpa using hc.continuousWithinAt
      (x := (0 : ℝ)) (s := Set.Ioi 0) |>.tendsto
  exact (eventually_mem_nhdsWithin.and (h.eventually (o.mem_nhds v))).exists

private lemma sqNotZero {V : Set (Fin 1 → ℝ)} (o : IsOpen V) (v : 0 ∈ V)
    (z : ∀ x ∈ V ∩ cornerModel 1 k, sqMap x 0 = 0) : False := by
  obtain ⟨t, ht, h⟩ := nearZero o v 1
  have e := z _ ⟨h, fun i _ => by simp [ht.le]⟩
  simp [sqMap, ht.ne'] at e

private lemma sqNotJoyce : ¬ IsJoyceSmooth 1 0 1 1 sqMap := by
  intro h
  have hz : (0 : Fin 1 → ℝ) ∈ cornerModel 1 0 := fun _ _ => le_rfl
  obtain ⟨V, o, v, z | ⟨a, F, _, pos, fac⟩⟩ := h.2 0 hz 0 (by decide)
  · exact sqNotZero o v z
  · have e := fac 0 ⟨v, hz⟩
    simp [sqMap, bdyIndices] at e
    exact (pos 0 v).ne e

private lemma sqNotStrong : ¬ IsStronglySmooth 1 1 1 1 sqMap := by
  intro h
  have hz : (0 : Fin 1 → ℝ) ∈ cornerModel 1 1 := fun _ _ => le_rfl
  obtain ⟨V, o, v, z | ⟨a, F, da, s, pos, fac⟩⟩ := h.2 0 hz 0 (by decide)
  · exact sqNotZero o v z
  simp only [oneBdy, Finset.sum_singleton, Finset.prod_singleton] at da fac
  have hp := pos 0 v
  have ha : a 0 = 1 := by
    by_contra hn
    have e := fac 0 ⟨v, hz⟩
    simp [sqMap, show a 0 = 0 by omega] at e
    exact hp.ne e
  have hc := s.continuousOn.continuousAt (o.mem_nhds v)
  have he : ∀ᶠ x in 𝓝 (0 : Fin 1 → ℝ), x 0 < F x :=
    (continuous_apply (0 : Fin 1)).continuousAt.eventually_lt hc hp
  obtain ⟨W, sub, ow, w⟩ := mem_nhds_iff.mp (inter_mem (o.mem_nhds v) he)
  obtain ⟨t, ht, hW⟩ := nearZero ow w 1
  have hsub := sub hW
  have e := fac _ ⟨hsub.1, fun i _ => by simp [ht.le]⟩
  have lt : (t • (1 : Fin 1 → ℝ)) 0 < F (t • 1) := hsub.2
  simp [sqMap, ha] at e lt
  nlinarith

private lemma addWeak : IsWeaklySmooth 2 2 1 1 addMap :=
  ⟨fun _ hx _ _ => add_nonneg (hx 0 (by decide)) (hx 1 (by decide)),
    Set.univ, isOpen_univ, Set.subset_univ _, contDiffOn_pi.mpr fun _ =>
    (contDiffOn_apply ℝ ℝ (0 : Fin 2) Set.univ).add (contDiffOn_apply ℝ ℝ (1 : Fin 2) _)⟩

private lemma addZero (x : Fin 2 → ℝ) (hx : x ∈ cornerModel 2 2) :
    addMap x 0 = 0 ↔ x = 0 := by
  constructor
  · intro h
    change x 0 + x 1 = 0 at h
    have h0 := hx 0 (by decide)
    have h1 := hx 1 (by decide)
    funext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    simp [addMap]

private lemma addNotJoyce : ¬ IsJoyceSmooth 2 2 1 1 addMap := by
  intro h
  have hz : (0 : Fin 2 → ℝ) ∈ cornerModel 2 2 := fun _ _ => le_rfl
  obtain ⟨V, o, v, H⟩ := h.2 0 hz 0 (by decide)
  have axis (i : Fin 2) : ∃ x ∈ V ∩ cornerModel 2 2, x i = 0 ∧ addMap x 0 ≠ 0 := by
    obtain ⟨t, ht, hv⟩ := nearZero o v (fun j => if j = i then 0 else 1)
    refine ⟨_, ⟨hv, fun j _ => by simp; split <;> simp [ht.le]⟩, by simp, ?_⟩
    fin_cases i <;> simp [addMap, ht.ne']
  rcases H with z | ⟨a, F, _, pos, fac⟩
  · obtain ⟨x, hx, _, hn⟩ := axis 0
    exact hn (z x hx)
  have ha (i : Fin 2) : a i = 0 := by
    by_contra hn
    obtain ⟨x, hx, hxi, hne⟩ := axis i
    apply hne
    rw [fac x hx, Finset.prod_eq_zero (show i ∈ bdyIndices 2 2 from
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩) (by rw [hxi, zero_pow hn]), mul_zero]
  have e := fac 0 ⟨v, hz⟩
  simp [addMap, ha] at e
  exact (pos 0 v).ne e

private lemma shiftDeriv (b : ℝ) : HasDerivAt (fun t : ℝ => b + t) 1 0 :=
  HasDerivAt.const_add b (hasDerivAt_id 0)

private lemma lineDeriv {V : Set (Fin m → ℝ)} (o : IsOpen V)
    (s : ContDiffOn ℝ (⊤ : ℕ∞) g V) (x : Fin m → ℝ) (v : x ∈ V) (i : Fin m) :
    HasDerivAt (fun t : ℝ => g (x + t • Pi.single i 1))
      (fderiv ℝ g x (Pi.single i 1)) 0 := by
  have hd := (s.differentiableOn (by simp)).differentiableAt (o.mem_nhds v)
  have ht : HasDerivAt (fun t : ℝ => x + t • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
    simpa using HasDerivAt.const_add x ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ)))
  exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)

private lemma openInside (m k : ℕ) : IsOpen (cornerInterior m k) := by
  have h : cornerInterior m k = ⋂ i ∈ bdyIndices m k, {x : Fin m → ℝ | 0 < x i} := by
    ext x
    simp [cornerInterior, bdyIndices]
  rw [h]
  exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (continuous_apply i)

private lemma monoDeriv (x : Fin m → ℝ) (a : Fin m → ℕ) (i : Fin m)
    (hi : i ∈ bdyIndices m k) :
    ∃ c : ℝ, HasDerivAt (fun t : ℝ =>
      ∏ r ∈ bdyIndices m k, (x + t • Pi.single i (1 : ℝ) : Fin m → ℝ) r ^ a r) c 0 ∧
      x i * c = a i * ∏ r ∈ bdyIndices m k, x r ^ a r := by
  let Q := ∏ r ∈ (bdyIndices m k).erase i, x r ^ a r
  refine ⟨(a i : ℝ) * x i ^ (a i - 1) * Q, ?_, ?_⟩
  · have eq : (fun t : ℝ => ∏ r ∈ bdyIndices m k,
        (x + t • Pi.single i (1 : ℝ) : Fin m → ℝ) r ^ a r) =
        fun t : ℝ => (x i + t) ^ a i * Q := by
      funext t
      rw [← Finset.mul_prod_erase _ _ hi]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hr)]
    rw [eq]
    simpa using ((shiftDeriv (x i)).pow (a i)).mul_const Q
  · rw [← Finset.mul_prod_erase _ _ hi]
    change x i * (_ * Q) = _ * (x i ^ a i * Q)
    cases a i with
    | zero => simp
    | succ d => simp only [Nat.succ_sub_one, pow_succ]; ring

private lemma extension (m k n l : ℕ) (f : (Fin m → ℝ) → Fin n → ℝ)
    (hf : IsInteriorJoyceSmooth m k n l f)
    (u : Fin m → ℝ) (hu : u ∈ cornerModel m k) (j : Fin n) (hj : j.val < l) :
    ∃ (V : Set (Fin m → ℝ)) (a : Fin m → ℕ), IsOpen V ∧ u ∈ V ∧
      ∀ i ∈ bdyIndices m k,
        ∃ φ : (Fin m → ℝ) → ℝ, ContinuousOn φ V ∧
          (u i = 0 → φ u = (a i : ℝ)) ∧
          ∀ x ∈ V ∩ cornerInterior m k,
            x i * partialDeriv i (fun y => f y j) x / f x j = φ x := by
  obtain ⟨V, o, v, a, F, s, pos, fac⟩ := hf.2 u hu j hj
  refine ⟨V, a, o, v, fun i hi => ?_⟩
  let L := fun x => fderiv ℝ F x (Pi.single i 1)
  refine ⟨fun x => x i * L x / F x + (a i : ℝ), ?_, fun h => by simp [h], ?_⟩
  · have hc : ContinuousOn L V :=
      (s.continuousOn_fderiv_of_isOpen o (by simp)).clm_apply continuousOn_const
    exact (((continuous_apply i).continuousOn.mul hc).div s.continuousOn
      fun x hx => (pos x hx).ne').add continuousOn_const
  intro x hx
  let P := fun y : Fin m → ℝ => ∏ r ∈ bdyIndices m k, y r ^ a r
  let γ := fun t : ℝ => x + t • Pi.single i (1 : ℝ)
  have hγ : γ 0 = x := by simp [γ]
  have hc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have eq : (fun t => f (γ t) j) =ᶠ[𝓝 0] (fun t => F (γ t) * P (γ t)) := by
    have H := (o.inter (openInside m k)).mem_nhds (show γ 0 ∈ _ by rwa [hγ])
    filter_upwards [hc.continuousAt.preimage_mem_nhds H] with t ht
    exact fac (γ t) ⟨ht.1, inside ht.2⟩
  obtain ⟨c, dc, ce⟩ := monoDeriv x a i hi
  have df : HasDerivAt (fun t => F (γ t)) (L x) 0 := lineDeriv o s x hx.1 i
  have dp : HasDerivAt (fun t => P (γ t)) c 0 := dc
  have de : partialDeriv i (fun y => f y j) x = L x * P x + F x * c := by
    change deriv (fun t => f (γ t) j) 0 = _
    simpa only [hγ] using ((df.mul dp).congr_of_eventuallyEq eq).deriv
  have fe : f x j = F x * P x := fac x ⟨hx.1, inside hx.2⟩
  have pn : P x ≠ 0 := (Finset.prod_pos fun r hr =>
    pow_pos (hx.2 r (Finset.mem_filter.mp hr).2) (a r)).ne'
  have fn := (pos x hx.1).ne'
  change x i * c = (a i : ℝ) * P x at ce
  rw [de, fe, mul_add, mul_left_comm (x i) (F x), ce]
  field_simp

private lemma unbounded (M : ℝ) : ∃ x : Fin 1 → ℝ, x 0 ≠ 0 ∧ |x 0| < 1 ∧
    M < partialDeriv 0 (fun y => sqMap y 0) x / sqMap x 0 := by
  let d := |M| + 2
  have hd : 1 < d := by unfold d; linarith [abs_nonneg M]
  have dp : 0 < d := by linarith
  let t := 1 / d
  have ht : 0 < t := one_div_pos.mpr dp
  let x : Fin 1 → ℝ := fun _ => t
  refine ⟨x, ht.ne', ?_, ?_⟩
  · change |t| < 1
    rw [abs_of_pos ht]
    exact (div_lt_one dp).mpr hd
  have h : partialDeriv 0 (fun y => sqMap y 0) x = 2 * t := by
    have H : HasDerivAt (fun s : ℝ => (t + s) ^ 2) (2 * t) 0 := by
      simpa [Pi.pow_def] using (shiftDeriv t).pow 2
    simpa [partialDeriv, sqMap, x] using H.deriv
  rw [h]
  change M < 2 * t / t ^ 2
  have val : 2 * t / t ^ 2 = 2 * d := by unfold t; field_simp
  rw [val]
  unfold d
  linarith [le_abs_self M, abs_nonneg M]

private lemma noLimit : ¬ ∃ φ : (Fin 2 → ℝ) → ℝ, ContinuousAt φ 0 ∧
    ∀ x ∈ cornerInterior 2 2,
      x 0 * partialDeriv 0 (fun y => addMap y 0) x / addMap x 0 = φ x := by
  rintro ⟨φ, hc, eq⟩
  have der (x : Fin 2 → ℝ) : partialDeriv 0 (fun y => addMap y 0) x = 1 := by
    simp [partialDeriv, addMap]
  have ray (y : Fin 2 → ℝ) (hy : ∀ i, 0 < y i) : φ 0 = y 0 / (y 0 + y 1) := by
    have ct : Continuous (fun t : ℝ => t • y) := continuous_id.smul continuous_const
    have lim : Tendsto (fun t : ℝ => t • y) (𝓝[>] 0) (𝓝 0) := by
      simpa using ct.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0) |>.tendsto
    have he : (φ ∘ fun t : ℝ => t • y) =ᶠ[𝓝[>] 0] fun _ => y 0 / (y 0 + y 1) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      have h := eq (t • y) fun i _ => mul_pos ht (hy i)
      rw [der] at h
      simp only [Function.comp_apply, ← h, addMap, Pi.smul_apply, smul_eq_mul, mul_one]
      rw [← mul_add, mul_div_mul_left _ _ ht.ne']
    exact tendsto_nhds_unique ((hc.tendsto.comp lim).congr' he) tendsto_const_nhds
  have a := ray 1 (fun _ => one_pos)
  have b := ray ![1, 2] (by intro i; fin_cases i <;> norm_num)
  norm_num at a b
  linarith

end OMA.Corners

open OMA.Corners

theorem OMA.solution : type_of% @OMA.S_mo_268144.main := by
  refine ⟨?_, fun _ _ _ _ _ hf => hf.1, ⟨sqWeak 0, sqNotJoyce⟩,
    ⟨addWeak, addNotJoyce⟩, ⟨sqInterior, sqNotStrong⟩, identity,
    weakComp, ?_, ?_, ?_, inclusion, preserves, ?_, addZero, extension, unbounded, noLimit⟩
  · intro m k n l f hf
    refine ⟨hf.1, fun u hu j hj => ?_⟩
    obtain ⟨V, o, v, z | ⟨a, F, _, s, pos, fac⟩⟩ := hf.2 u hu j hj
    · exact ⟨V, o, v, Or.inl z⟩
    · exact ⟨V, o, v, Or.inr ⟨a, F, s, pos, fac⟩⟩
  · intro m k n l p r f g hf hg
    exact (joyce _).mpr (regComp ((joyce _).mp hf) ((joyce _).mp hg))
  · intro m k n l p r f g hf hg
    exact (strong _).mpr (regComp ((strong _).mp hf) ((strong _).mp hg))
  · intro m k
    exact ⟨⟨fun _ _ j => Fin.elim0 j, Set.univ, isOpen_univ, Set.subset_univ _,
      contDiffOn_const⟩, fun _ _ j => Fin.elim0 j⟩
  · intro h
    have hz : (0 : Fin 1 → ℝ) ∈ cornerInterior 1 0 := by simp [cornerInterior]
    have bad := h hz 0 (by decide)
    simp [sqMap] at bad
