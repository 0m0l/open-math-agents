import OMAReductions.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2_H2_R1

open SimpleGraph Set
open OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles
open scoped unitInterval
namespace OMA.ChordPages
noncomputable section

/-!
Track the change of a logarithm of the displacement from a test point.
On a pair of disjoint arcs the displacement has a logarithm on the
whole parameter square. Comparing its four corners gives reciprocity.
-/

open Complex (exp)

private theorem liftLog (f : C(I, ℂ)) (h : ∀ t, f t ≠ 0) :
    ∃ g : C(I, ℂ), ∀ t, exp (g t) = f t := by
  let F : C(I, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨f t, h t⟩, by fun_prop⟩
  have e : F 0 = (⟨exp (Complex.log (f 0)), Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) :=
    Subtype.ext (Complex.exp_log (h 0)).symm
  refine ⟨Complex.isCoveringMap_exp.liftPath F _ e, fun t => ?_⟩
  exact congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftPath_lifts F _ e) t)

private theorem squareLog (f : C(I × I, ℂ)) (h : ∀ t, f t ≠ 0) :
    ∃ g : C(I × I, ℂ), ∀ t, exp (g t) = f t := by
  let F : C(I × I, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨f t, h t⟩, by fun_prop⟩
  obtain ⟨l, hl⟩ := liftLog ⟨fun t => f (0,t), by fun_prop⟩ (fun t => h (0,t))
  have e : ∀ t, F (0,t) = (⟨exp (l t), Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) :=
    fun t => Subtype.ext (hl t).symm
  refine ⟨Complex.isCoveringMap_exp.liftHomotopy F l e, fun t => ?_⟩
  exact congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts F l e) t)

open Classical in
private def changeLog (p : C(I, ℂ)) (x : ℂ) : ℂ :=
  if h : ∃ l : C(I, ℂ), ∀ t, exp (l t) = p t - x then h.choose 1 - h.choose 0 else 0

private theorem change_eq (p : C(I, ℂ)) (x : ℂ) (g : C(I, ℂ))
    (hg : ∀ t, exp (g t) = p t - x) : changeLog p x = g 1 - g 0 := by
  have h : ∃ l : C(I, ℂ), ∀ t, exp (l t) = p t - x := ⟨g,hg⟩
  rw [changeLog, dif_pos h]
  have eq := Complex.isCoveringMap_exp.eq_of_comp_eq
    (g₁ := fun t => h.choose t - h.choose 0) (g₂ := fun t => g t - g 0)
    (by fun_prop) (by fun_prop) (by
      funext t
      apply Subtype.ext
      change exp (_ - _) = exp (_ - _)
      rw [Complex.exp_sub, Complex.exp_sub, h.choose_spec, h.choose_spec, hg, hg])
    0 (by simp)
  exact congrFun eq 1

private theorem arc_recip (p q : C(I, ℂ)) (h : ∀ s t, p s ≠ q t) :
    changeLog q (p 0) - changeLog q (p 1) =
      changeLog p (q 0) - changeLog p (q 1) := by
  obtain ⟨g,hg⟩ := squareLog ⟨fun t => q t.2 - p t.1, by fun_prop⟩
    (fun t => sub_ne_zero.mpr (h t.1 t.2).symm)
  have hq (s : I) : changeLog q (p s) = g (s,1) - g (s,0) :=
    change_eq q (p s) ⟨fun t => g (s,t), by fun_prop⟩ (fun t => hg (s,t))
  have hp (t : I) : changeLog p (q t) = g (1,t) - g (0,t) := by
    rw [change_eq p (q t) ⟨fun s => g (s,t) + Real.pi * Complex.I, by fun_prop⟩ (by
      intro s
      change exp (g (s,t) + _) = _
      rw [Complex.exp_add, hg, Complex.exp_pi_mul_I]
      change (q t - p s) * (-1) = _
      ring)]
    simp
  rw [hq, hq, hp, hp]
  ring

private inductive Chain : ℂ → ℂ → Set ℂ → (ℂ → ℂ) → Prop
  | point {a S} : a ∈ S → Chain a a S 0
  | arc {a b S} (p : C(I, ℂ)) : p 0 = a → p 1 = b → (∀ t, p t ∈ S) →
      Chain a b S (changeLog p)
  | append {a b c S u v} : Chain a b S u → Chain b c S v → Chain a c S (u + v)

variable {a b c d : ℂ} {S T : Set ℂ} {u v : ℂ → ℂ}

private theorem Chain.ends (p : Chain a b S u) : a ∈ S ∧ b ∈ S := by
  induction p with
  | point h => exact ⟨h,h⟩
  | arc p h k m => exact ⟨h ▸ m 0, k ▸ m 1⟩
  | append _ _ h k => exact ⟨h.1,k.2⟩

private theorem Chain.mono (p : Chain a b S u) (h : S ⊆ T) : Chain a b T u := by
  induction p with
  | point m => exact .point (h m)
  | arc p e f m => exact .arc p e f (fun t => h (m t))
  | append _ _ i j => exact .append (i h) (j h)

private theorem Chain.ex (p : Chain a b S u) {x : ℂ} (h : x ∉ S) :
    exp (u x) = (b-x)/(a-x) := by
  induction p with
  | @point a S m =>
    simp [div_self (sub_ne_zero.mpr (show a ≠ x from fun e => h (e ▸ m)))]
  | arc p e f m =>
    obtain ⟨g,hg⟩ := liftLog ⟨fun t => p t - x, by fun_prop⟩
      (fun t => sub_ne_zero.mpr (fun eq => h (eq ▸ m t)))
    change ∀ t, exp (g t) = p t - x at hg
    rw [change_eq p x g hg, Complex.exp_sub, hg, hg, e, f]
  | @append a b c S u v p q i j =>
    have hb : b - x ≠ 0 := sub_ne_zero.mpr (fun e => h (e ▸ p.ends.2))
    rw [Pi.add_apply, Complex.exp_add, i h, j h]
    field_simp

private theorem Chain.recip (p : Chain a b S u) (q : Chain c d T v)
    (h : Disjoint S T) : v a - v b = u c - u d := by
  induction p with
  | point => simp
  | append _ _ i j =>
    simp only [Pi.add_apply]
    linear_combination i h + j h
  | arc p e f m =>
    subst_vars
    induction q with
    | point => simp
    | append _ _ i j =>
      simp only [Pi.add_apply]
      linear_combination i h + j h
    | arc q e f k =>
      subst_vars
      exact arc_recip p q (fun s t eq => Set.disjoint_left.mp h (m s) (eq.symm ▸ k t))

private theorem Chain.join (p : Chain a b S u) (q : Chain b c T v) :
    Chain a c (S ∪ T) (u + v) :=
  (p.mono subset_union_left).append (q.mono subset_union_right)

open Classical in
private def page (w : ℂ → ℂ) (x : ℂ) : Bool := decide (exp (w x / 2) = 1)

/-- In cyclic order a,b,c,d, let x lie on the chord ac and y on bd.
The four half-chords and the three pairs of opposite edges of the
subdivided complete graph give seven reciprocity identities. -/
private theorem crossing {x y : ℂ} {P Q R L U V M N : Set ℂ}
    {p q r l m n w : ℂ → ℂ}
    (hp : Chain a b P p) (hq : Chain b c Q q)
    (hr : Chain c d R r) (hl : Chain d a L l)
    (hu : Chain a x U u) (hv : Chain x c V v)
    (hm : Chain b y M m) (hn : Chain y d N n)
    (hw : w = p + q + r + l)
    (hpr : Disjoint P R) (hql : Disjoint Q L)
    (hU : Disjoint U (Q ∪ R)) (hV : Disjoint V (L ∪ P))
    (hM : Disjoint M (R ∪ L)) (hN : Disjoint N (P ∪ Q))
    (hch : Disjoint (U ∪ V) (M ∪ N))
    (hx : x ∉ P ∪ Q ∪ R ∪ L) : page w x ≠ page w y := by
  subst w
  have h1 := hu.recip (hq.join hr) hU
  have h2 := hv.recip (hl.join hp) hV
  have h3 := hm.recip (hr.join hl) hM
  have h4 := hn.recip (hp.join hq) hN
  have h5 := (hu.join hv).recip (hm.join hn) hch
  have h6 := hp.recip hr hpr
  have h7 := hq.recip hl hql
  let W := p + q + r + l
  have key : W x / 2 + W y / 2 = r b + p c + l c + q d := by
    simp only [W, Pi.add_apply] at *
    linear_combination (-h1 + h2 - h3 + h4 + h5 + h6 + h7) / 2
  have hbc : b ≠ c := fun e => Set.disjoint_left.mp hpr hp.ends.2 (e.symm ▸ hr.ends.1)
  have hac : a ≠ c := fun e => Set.disjoint_left.mp hpr hp.ends.1 (e.symm ▸ hr.ends.1)
  have hdc : d ≠ c := fun e => Set.disjoint_left.mp hql hq.ends.2 (e ▸ hl.ends.1)
  have hbd : b ≠ d := fun e => Set.disjoint_left.mp hpr hp.ends.2 (e.symm ▸ hr.ends.2)
  have product : exp (W x / 2) * exp (W y / 2) = -1 := by
    rw [← Complex.exp_add, key, Complex.exp_add, Complex.exp_add, Complex.exp_add,
      hr.ex (Set.disjoint_left.mp hpr hp.ends.2), hp.ex (Set.disjoint_left.mp hpr.symm hr.ends.1),
      hl.ex (Set.disjoint_left.mp hql hq.ends.2), hq.ex (Set.disjoint_left.mp hql.symm hl.ends.1)]
    have H₁ := sub_ne_zero.mpr hbc.symm
    have H₂ := sub_ne_zero.mpr hac
    have H₃ := sub_ne_zero.mpr hdc
    have H₄ := sub_ne_zero.mpr hbd
    field_simp
    ring
  have sq : exp (W x / 2) ^ 2 = 1 := by
    rw [sq, ← Complex.exp_add, show W x / 2 + W x / 2 = W x by ring,
      (((hp.join hq).join hr).join hl).ex hx]
    exact div_self (sub_ne_zero.mpr (fun e => hx (e ▸
      (((hp.join hq).join hr).join hl).ends.1)))
  change page W x ≠ page W y
  unfold page
  simp only [ne_eq, decide_eq_decide]
  have diff : (1 : ℂ) ≠ -1 := by norm_num
  intro he
  rcases sq_eq_one_iff.mp sq with h | h
  · rw [h, he.mp h, one_mul] at product
    exact diff product
  · have hy : exp (W y / 2) = 1 := by
      rw [h, neg_one_mul, neg_inj] at product
      exact product
    exact diff ((he.mpr hy).symm.trans h)

/-! Label a drawn vertex by itself and an interior edge point by
both ends of its edge. These labels control all disjointness tests. -/

variable {n : ℕ}

private structure Stroke (z : Fin n → ℂ) (mark : ℂ → Set (Fin n))
    (i j : Fin n) where
  path : C(I, ℂ)
  start : path 0 = z i
  stop : path 1 = z j
  inside : ∀ t : I, (t : ℝ) ∈ Ioo 0 1 → mark (path t) = {i,j}

private theorem drawing (G : SimpleGraph (Fin n)) (f : Fin n → Fin n)
    (hf : Function.Injective f) (h : IsPlanar G) :
    ∃ (z : Fin n → ℂ) (mark : ℂ → Set (Fin n)), (∀ i, mark (z i) = {i}) ∧
      ∀ i j, G.Adj (f i) (f j) → Nonempty (Stroke z mark i j) := by
  obtain ⟨pos, arc, hinj, _, he, hav, haa⟩ := h
  let toC := Complex.equivRealProdCLM.symm
  let mark := fun x : ℂ => {i : Fin n | x = toC (pos (f i)) ∨
    ∃ (e : G.edgeSet) (t : I), (t : ℝ) ∈ Ioo 0 1 ∧ x = toC (arc e t) ∧
      (pos (f i) = arc e 0 ∨ pos (f i) = arc e 1)}
  have inj := hinj.comp hf
  refine ⟨fun i => toC (pos (f i)), mark, ?_, ?_⟩
  · intro i
    ext j
    constructor
    · rintro (hij | ⟨e,t,ht,eq,_⟩)
      · exact (inj (toC.injective hij)).symm
      · exact (hav e t ht (f i) (toC.injective eq.symm)).elim
    · rintro (rfl : j = i)
      exact Or.inl rfl
  · intro i j hij
    let e : G.edgeSet := ⟨s(f i, f j), hij⟩
    have ends : s(pos (f i), pos (f j)) = s(arc e 0, arc e 1) := he e
    have inc (k : Fin n) : (pos (f k) = arc e 0 ∨ pos (f k) = arc e 1) ↔
        k ∈ ({i,j} : Set (Fin n)) := by
      have hi (a b : Fin n) : pos (f a) = pos (f b) ↔ a = b := inj.eq_iff
      rcases Sym2.eq_iff.mp ends with ⟨e₀,e₁⟩ | ⟨e₁,e₀⟩
      · simp only [← e₀, ← e₁, hi, mem_insert_iff, mem_singleton_iff]
      · simp only [← e₀, ← e₁, hi, mem_insert_iff, mem_singleton_iff, or_comm]
    have interior (t : I) (ht : (t : ℝ) ∈ Ioo 0 1) :
        mark (toC (arc e t)) = {i,j} := by
      ext k
      constructor
      · rintro (eq | ⟨e',s,hs,eq,hk⟩)
        · exact (hav e t ht (f k) (toC.injective eq)).elim
        · have ee : e = e' := by
            by_contra ne
            exact haa e e' ne t s ht hs (toC.injective eq)
          subst e'
          exact (inc k).mp hk
      · exact fun hk => Or.inr ⟨e,t,ht,rfl,(inc k).mpr hk⟩
    rcases Sym2.eq_iff.mp ends with ⟨e₀,e₁⟩ | ⟨e₁,e₀⟩
    · exact ⟨⟨⟨fun t => toC (arc e t), by fun_prop⟩,
        congrArg toC e₀.symm, congrArg toC e₁.symm, interior⟩⟩
    · refine ⟨⟨⟨fun t => toC (arc e (σ t)), by fun_prop⟩, ?_, ?_, ?_⟩⟩
      · simpa only [ContinuousMap.coe_mk, unitInterval.symm_zero] using congrArg toC e₁.symm
      · simpa only [ContinuousMap.coe_mk, unitInterval.symm_one] using congrArg toC e₀.symm
      · intro t ht
        apply interior
        rw [unitInterval.coe_symm_eq]
        exact ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩

variable {z : Fin n → ℂ} {mark : ℂ → Set (Fin n)} {i j : Fin n}

private def zone (mark : ℂ → Set (Fin n)) (F : Set (Fin n)) : Set ℂ :=
  {x | (mark x).Nonempty ∧ mark x ⊆ F}

private def wing (mark : ℂ → Set (Fin n)) (i j : Fin n) : Set ℂ :=
  {x | i ∈ mark x ∧ mark x ⊆ {i,j}}

private theorem zone_sep {A B : Set (Fin n)} (h : Disjoint A B) :
    Disjoint (zone mark A) (zone mark B) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨k,hk⟩ := hx.1
  exact Set.disjoint_left.mp h (hx.2 hk) (hy.2 hk)

private theorem wing_sep {A : Set (Fin n)} (h : i ∉ A) :
    Disjoint (wing mark i j) (zone mark A) :=
  Set.disjoint_left.mpr fun _ hx hy => h (hy.2 hx.1)

private theorem Stroke.full (e : Stroke z mark i j) (hz : ∀ k, mark (z k) = {k})
    {A : Set (Fin n)} (hi : i ∈ A) (hj : j ∈ A) :
    Chain (z i) (z j) (zone mark A) (changeLog e.path) := by
  refine .arc e.path e.start e.stop ?_
  intro t
  change (mark _).Nonempty ∧ mark _ ⊆ A
  by_cases h : t = 0
  · subst t
    rw [e.start, hz]
    exact ⟨singleton_nonempty _, singleton_subset_iff.mpr hi⟩
  by_cases k : t = 1
  · subst t
    rw [e.stop, hz]
    exact ⟨singleton_nonempty _, singleton_subset_iff.mpr hj⟩
  rw [e.inside t ⟨unitInterval.pos_iff_ne_zero.mpr h, unitInterval.lt_one_iff_ne_one.mpr k⟩]
  exact ⟨⟨i, by simp⟩, Set.insert_subset hi (singleton_subset_iff.mpr hj)⟩

private def mid : I := ⟨1/2, by constructor <;> norm_num⟩

private theorem Stroke.halves (e : Stroke z mark i j) (hz : ∀ k, mark (z k) = {k}) :
    ∃ u v, Chain (z i) (e.path mid) (wing mark i j) u ∧
      Chain (e.path mid) (z j) (wing mark j i) v := by
  let f : I → I := fun t => ⟨t.val/2, by
    have := t.property.1
    have := t.property.2
    constructor <;> linarith⟩
  let g : I → I := fun t => ⟨(t.val+1)/2, by
    have := t.property.1
    have := t.property.2
    constructor <;> linarith⟩
  have f₀ : f 0 = 0 := Subtype.ext (by norm_num [f])
  have f₁ : f 1 = mid := rfl
  have g₀ : g 0 = mid := Subtype.ext (by norm_num [g, mid])
  have g₁ : g 1 = 1 := Subtype.ext (by norm_num [g])
  let p : C(I, ℂ) := ⟨fun t => e.path (f t), by unfold f; fun_prop⟩
  let q : C(I, ℂ) := ⟨fun t => e.path (g t), by unfold g; fun_prop⟩
  refine ⟨_, _, .arc p ((congrArg e.path f₀).trans e.start) (congrArg e.path f₁) ?_,
    .arc q (congrArg e.path g₀) ((congrArg e.path g₁).trans e.stop) ?_⟩
  · intro t
    change i ∈ mark (e.path (f t)) ∧ mark (e.path (f t)) ⊆ {i,j}
    by_cases h : t = 0
    · rw [h, f₀, e.start, hz]
      simp
    have h₀ : 0 < (t : ℝ) := unitInterval.pos_iff_ne_zero.mpr h
    have h₁ := t.property.2
    rw [e.inside _ (show (t : ℝ)/2 ∈ Ioo (0:ℝ) 1 by constructor <;> linarith)]
    simp
  · intro t
    change j ∈ mark (e.path (g t)) ∧ mark (e.path (g t)) ⊆ {j,i}
    by_cases h : t = 1
    · rw [h, g₁, e.stop, hz]
      simp
    have h₁ : (t : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.mpr h
    have h₀ := t.property.1
    rw [e.inside _ (show ((t : ℝ)+1)/2 ∈ Ioo (0:ℝ) 1 by constructor <;> linarith)]
    rw [Set.pair_comm i j]
    simp

private theorem boundary (hn : 3 ≤ n) (hz : ∀ k, mark (z k) = {k})
    (edges : ∀ i j, (cycleGraph n).Adj i j → Nonempty (Stroke z mark i j)) :
    ∃ W : ℕ → ℂ → ℂ,
      (∀ i j : Fin n, i ≤ j →
        Chain (z i) (z j) (zone mark (Icc i j)) (W j.val - W i.val)) ∧
      (∀ i j : Fin n, Chain (z i) (z j) (zone mark (Ici i ∪ Iic j))
        ((W n - W i.val) + (W j.val - W 0))) := by
  let _ : NeZero n := ⟨by omega⟩
  let b : ℕ → Fin n := fun k => Fin.ofNat n k
  have adj (k : ℕ) : (cycleGraph n).Adj (b k) (b (k+1)) := by
    apply cycleGraph_adj'.mpr
    right
    have h : b (k+1) = b k + 1 := by
      change Fin.ofNat n (k+1) = Fin.ofNat n k + 1
      rw [Fin.ofNat_add, show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt (show 1 < n by omega)]
    rw [h, add_sub_cancel_left]
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  let e := fun k => Classical.choice (edges _ _ (adj k))
  let W := fun k : ℕ => ∑ t ∈ Finset.range k, changeLog (e t).path
  have seg (a c : ℕ) (h : a ≤ c) (A : Set (Fin n))
      (ha : ∀ k, a ≤ k → k ≤ c → b k ∈ A) :
      Chain (z (b a)) (z (b c)) (zone mark A) (W c - W a) := by
    induction c, h using Nat.le_induction with
    | base =>
      rw [sub_self]
      apply Chain.point
      unfold zone
      simp only [mem_ofPred_eq, hz]
      exact ⟨singleton_nonempty _, singleton_subset_iff.mpr (ha a le_rfl le_rfl)⟩
    | succ c h ih =>
      have step := (e c).full hz (ha c h (by omega)) (ha (c+1) (by omega) le_rfl)
      have eq : W (c+1) - W a = W c - W a + changeLog (e c).path := by
        unfold W
        rw [Finset.sum_range_succ]
        abel
      rw [eq]
      exact (ih (fun k hk hkc => ha k hk (by omega))).append step
  have bv (i : Fin n) : b i.val = i := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  refine ⟨W, ?_, ?_⟩
  · intro i j hij
    have p := seg i.val j.val hij (Icc i j) (by
      intro k hk hkj
      have hv : (b k).val = k := Nat.mod_eq_of_lt (show k < n by omega)
      exact ⟨show i.val ≤ (b k).val by omega, show (b k).val ≤ j.val by omega⟩)
    rwa [bv, bv] at p
  · intro i j
    have bn : b n = b 0 := by ext; simp only [b, Fin.val_ofNat, Nat.mod_self, Nat.zero_mod]
    have p := seg i.val n i.isLt.le (Ici i ∪ Iic j) (by
      intro k hk hkn
      by_cases he : k = n
      · rw [he, bn]
        exact Or.inr (show (b 0).val ≤ j.val by simp only [b, Fin.val_ofNat, Nat.zero_mod, Nat.zero_le])
      have hv : (b k).val = k := Nat.mod_eq_of_lt (show k < n by omega)
      exact Or.inl (show i.val ≤ (b k).val by omega))
    have q := seg 0 j.val (Nat.zero_le _) (Ici i ∪ Iic j) (by
      intro k _ hkj
      have hv : (b k).val = k := Nat.mod_eq_of_lt (show k < n by omega)
      exact Or.inr (show (b k).val ≤ j.val by omega))
    rw [bv, bn] at p
    rw [bv] at q
    exact p.append q

/-- The telescoping boundary sum is independent of the two selected
chords. Label each chord using the midpoint taken from its lower end. -/
private theorem assign (hn : 3 ≤ n) (p : Fin n → Fin n) (hp : Function.Involutive p)
    (hz : ∀ k, mark (z k) = {k})
    (edges : ∀ i j, (cycleGraph n).Adj i j ∨ p i = j → Nonempty (Stroke z mark i j)) :
    ∃ col : Fin n → Bool, (∀ i, col (p i) = col i) ∧
      ∀ i j, i < j → j < p i → p i < p j → col i ≠ col j := by
  obtain ⟨W, seg, wrap⟩ := boundary hn hz (fun i j h => edges i j (.inl h))
  let chord := fun i => Classical.choice (edges i (p i) (.inr rfl))
  let color := fun i => page (W n - W 0) ((chord i).path mid)
  refine ⟨fun i => color (min i (p i)), fun i => ?_, ?_⟩
  · dsimp only
    rw [hp, min_comm]
  intro i j h₁ h₂ h₃
  dsimp only
  rw [min_eq_left (h₁.trans h₂).le, min_eq_left (h₂.trans h₃).le]
  obtain ⟨u,v,hu,hv⟩ := (chord i).halves hz
  obtain ⟨m,r,hm,hr⟩ := (chord j).halves hz
  have hU : Disjoint (wing mark i (p i)) (zone mark (Icc j (p i)) ∪
      zone mark (Icc (p i) (p j))) := by
    rw [Set.disjoint_union_right]
    constructor <;> apply wing_sep <;> simp only [mem_Icc] <;> omega
  have hV : Disjoint (wing mark (p i) i) (zone mark (Ici (p j) ∪ Iic i) ∪
      zone mark (Icc i j)) := by
    rw [Set.disjoint_union_right]
    constructor <;> apply wing_sep <;> simp only [mem_Icc, mem_union, mem_Ici, mem_Iic] <;> omega
  change page (W n - W 0) ((chord i).path mid) ≠ page (W n - W 0) ((chord j).path mid)
  refine crossing (seg i j h₁.le) (seg j (p i) h₂.le) (seg (p i) (p j) h₃.le)
    (wrap (p j) i) hu hv hm hr (by abel) ?_ ?_ hU hV ?_ ?_ ?_ ?_
  · apply zone_sep
    simp only [Set.disjoint_left, mem_Icc]
    intro k
    omega
  · apply zone_sep
    simp only [Set.disjoint_left, mem_Icc, mem_union, mem_Ici, mem_Iic]
    intro k
    omega
  · rw [Set.disjoint_union_right]
    constructor <;> apply wing_sep <;> simp only [mem_Icc, mem_union, mem_Ici, mem_Iic] <;> omega
  · rw [Set.disjoint_union_right]
    constructor <;> apply wing_sep <;> simp only [mem_Icc] <;> omega
  · apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      have h := hy.2 hx.1 <;> simp only [mem_insert_iff, mem_singleton_iff] at h <;> omega
  · rintro (((h | h) | h) | h)
    · exact Set.disjoint_left.mp hV hv.ends.1 (.inr h)
    · exact Set.disjoint_left.mp hU hu.ends.2 (.inl h)
    · exact Set.disjoint_left.mp hU hu.ends.2 (.inr h)
    · exact Set.disjoint_left.mp hV hv.ends.1 (.inl h)

end
end OMA.ChordPages

open OMA.ChordPages in
theorem OMA.solution : OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2_H2_R1.H1 := by
  intro n G p hp hne hn _ ⟨f⟩ hG
  obtain ⟨z, mark, hz, edges⟩ := drawing G f f.injective hG
  obtain ⟨col, hcol, hcross⟩ := assign hn p hp hz (fun i j h =>
    edges i j (f.map_rel_iff.mpr h))
  refine ⟨col, hcol, ?_⟩
  intro i j h
  rcases h with ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact hcross i j a b c
  · exact (hcross j i a b c).symm

