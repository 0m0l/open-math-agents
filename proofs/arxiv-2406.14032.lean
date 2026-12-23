import OMAStatements.S_arxiv_2406_14032
import Mathlib

open Set

namespace OMA.P_arxiv_2406_14032

open OMA.S_arxiv_2406_14032

/-- The algebraic matroid of `ℂ` over `ℚ`: its closure of `s` is the set of complex numbers
algebraic over `ℚ(s)`. -/
noncomputable abbrev Mt : Matroid ℂ := AlgebraicIndependent.matroid ℚ ℂ

/-- The base `-1` exponential `x ↦ (-1)^x = exp (i π x)`. -/
noncomputable def ex (z : ℂ) : ℂ := Complex.exp (Real.pi * Complex.I * z)

lemma mem_cl {s : Set ℂ} {z : ℂ} : z ∈ Mt.closure s ↔ IsAlgebraic (Algebra.adjoin ℚ s) z := by
  rw [AlgebraicIndependent.matroid_closure_eq]
  rfl

lemma subset_cl (s : Set ℂ) : s ⊆ Mt.closure s := Mt.subset_closure s (by simp)

lemma cl_of_alg {s t : Set ℂ} (ht : t ⊆ Mt.closure s) {z : ℂ}
    (hz : IsAlgebraic (Algebra.adjoin ℚ t) z) : z ∈ Mt.closure s :=
  Mt.closure_subset_closure_of_subset_closure ht (mem_cl.2 hz)

lemma cl_of_mem_adjoin {s t : Set ℂ} (ht : t ⊆ Mt.closure s) {z : ℂ}
    (hz : z ∈ Algebra.adjoin ℚ t) : z ∈ Mt.closure s :=
  cl_of_alg ht (isAlgebraic_algebraMap (⟨z, hz⟩ : Algebra.adjoin ℚ t))

lemma pair_sub {s : Set ℂ} {x y : ℂ} (hx : x ∈ Mt.closure s) (hy : y ∈ Mt.closure s) :
    ({x, y} : Set ℂ) ⊆ Mt.closure s := by
  intro w hw
  rcases hw with rfl | rfl
  · exact hx
  · exact hy

/-- The closure of `s` in the algebraic matroid, as a subfield of `ℂ`. -/
noncomputable def clF (s : Set ℂ) : Subfield ℂ where
  carrier := Mt.closure s
  mul_mem' {x y} hx hy := cl_of_mem_adjoin (pair_sub hx hy)
    (mul_mem (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp)))
  one_mem' := cl_of_mem_adjoin (t := ∅) (empty_subset _) (one_mem _)
  add_mem' {x y} hx hy := cl_of_mem_adjoin (pair_sub hx hy)
    (add_mem (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp)))
  zero_mem' := cl_of_mem_adjoin (t := ∅) (empty_subset _) (zero_mem _)
  neg_mem' {x} hx := cl_of_mem_adjoin (t := {x}) (singleton_subset_iff.2 hx)
    (neg_mem (Algebra.subset_adjoin (by simp)))
  inv_mem' x hx := cl_of_alg (t := {x}) (singleton_subset_iff.2 hx)
    (IsAlgebraic.inv (isAlgebraic_algebraMap
      (⟨x, Algebra.subset_adjoin (by simp)⟩ : Algebra.adjoin ℚ ({x} : Set ℂ))))

lemma mem_clF {s : Set ℂ} {z : ℂ} : z ∈ clF s ↔ z ∈ Mt.closure s := Iff.rfl

lemma cl_pow_root {s : Set ℂ} {x : ℂ} {d : ℕ} (hd : 0 < d) (h : x ^ d ∈ Mt.closure s) :
    x ∈ Mt.closure s :=
  mem_cl.2 ((mem_cl.1 h).of_pow hd)

lemma cl_root {s : Set ℂ} (p : Polynomial ℂ) (hp : p ≠ 0) (hc : ∀ n, p.coeff n ∈ Mt.closure s)
    (z : ℂ) (hz : p.IsRoot z) : z ∈ Mt.closure s := by
  have hlift : p ∈ Polynomial.lifts (algebraMap (Algebra.adjoin ℚ (range p.coeff)) ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨p.coeff n, Algebra.subset_adjoin ⟨n, rfl⟩⟩, rfl⟩
  obtain ⟨q, hq⟩ := hlift
  refine cl_of_alg (t := range p.coeff) (by rintro _ ⟨n, rfl⟩; exact hc n) ⟨q, ?_, ?_⟩
  · rintro rfl
    exact hp (by simp [← hq])
  · have hq' : q.map (algebraMap (Algebra.adjoin ℚ (range p.coeff)) ℂ) = p := hq
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq']
    exact hz

/-! ## Ladders -/

/-- The numbers adjoined along a list: every rung `a` together with `(-1)^a`. -/
noncomputable def S : List ℂ → Set ℂ
  | [] => ∅
  | a :: as => insert a (insert (ex a) (S as))

/-- A ladder (Lin's graded sequence): each new rung `a`, or its exponential `(-1)^a`, is already
algebraic over what was adjoined before. The head of the list is the last rung. -/
def IsLadder : List ℂ → Prop
  | [] => True
  | a :: as => IsLadder as ∧ (a ∈ Mt.closure (S as) ∨ ex a ∈ Mt.closure (S as))

lemma S_cons (a : ℂ) (as : List ℂ) : S (a :: as) = insert a (insert (ex a) (S as)) := rfl

lemma mem_S_of_mem {as : List ℂ} {b : ℂ} (hb : b ∈ as) : b ∈ S as ∧ ex b ∈ S as := by
  induction as with
  | nil => simp at hb
  | cons a as ih =>
    rw [S_cons]
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨mem_insert _ _, mem_insert_of_mem _ (mem_insert _ _)⟩
    · obtain ⟨h1, h2⟩ := ih hb
      exact ⟨mem_insert_of_mem _ (mem_insert_of_mem _ h1),
        mem_insert_of_mem _ (mem_insert_of_mem _ h2)⟩

lemma S_append_left (bs as : List ℂ) : S as ⊆ S (bs ++ as) := by
  induction bs with
  | nil => exact Subset.rfl
  | cons b bs ih =>
    rw [List.cons_append, S_cons]
    exact ih.trans ((subset_insert _ _).trans (subset_insert _ _))

lemma S_append_right (bs as : List ℂ) : S bs ⊆ S (bs ++ as) := by
  induction bs with
  | nil => exact empty_subset _
  | cons b bs ih =>
    rw [List.cons_append, S_cons, S_cons]
    exact insert_subset_insert (insert_subset_insert ih)

lemma isLadder_append {as : List ℂ} (has : IsLadder as) :
    ∀ bs : List ℂ, IsLadder bs → IsLadder (bs ++ as)
  | [], _ => has
  | b :: bs, ⟨hbs, hb⟩ => by
    refine ⟨isLadder_append has bs hbs, ?_⟩
    have hsub : Mt.closure (S bs) ⊆ Mt.closure (S (bs ++ as)) :=
      Mt.closure_subset_closure (S_append_right bs as)
    rcases hb with hb | hb
    · exact Or.inl (hsub hb)
    · exact Or.inr (hsub hb)

/-- A ladder of length `m` generates a field of transcendence degree at most `m`. -/
lemma eRk_S_le : ∀ as : List ℂ, IsLadder as → Mt.eRk (S as) ≤ (as.length : ℕ∞)
  | [], _ => by simp [S]
  | a :: as, ⟨has, ha⟩ => by
    have ih := eRk_S_le as has
    have key : ∀ u v : ℂ, u ∈ Mt.closure (S as) →
        Mt.eRk (insert u (insert v (S as))) ≤ ((a :: as).length : ℕ∞) := by
      intro u v hu
      have h1 : insert u (insert v (S as)) ⊆ Mt.closure (insert v (S as)) := by
        refine insert_subset ?_ (subset_cl _)
        exact Mt.closure_subset_closure (subset_insert _ _) hu
      calc Mt.eRk (insert u (insert v (S as)))
          ≤ Mt.eRk (Mt.closure (insert v (S as))) := Mt.eRk_mono h1
        _ = Mt.eRk (insert v (S as)) := Mt.eRk_closure_eq _
        _ ≤ Mt.eRk (S as) + 1 := Mt.eRk_insert_le_add_one _ _
        _ ≤ (as.length : ℕ∞) + 1 := by gcongr
        _ = ((a :: as).length : ℕ∞) := by simp
    rw [S_cons]
    rcases ha with ha | ha
    · exact key a (ex a) ha
    · rw [insert_comm]
      exact key (ex a) a ha

/-! ## Reduction to linearly independent ladders -/

lemma ex_add (a b : ℂ) : ex (a + b) = ex a * ex b := by
  unfold ex
  rw [mul_add, Complex.exp_add]

lemma ex_one : ex 1 = -1 := by
  unfold ex
  rw [mul_one]
  exact Complex.exp_pi_mul_I

lemma ex_qsmul (q : ℚ) (a : ℂ) : ex (q • a) ^ q.den = ex a ^ q.num := by
  unfold ex
  rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul]
  congr 1
  rw [Rat.smul_def]
  have h : ((q.den : ℚ) : ℂ) * (q : ℂ) = ((q.num : ℚ) : ℂ) := by
    rw [← Rat.cast_mul, mul_comm, Rat.mul_den_eq_num]
  push_cast at h
  linear_combination (Real.pi * Complex.I * a) * h

/-- The `ℚ`-span of `1` and the rungs stays inside the generated field, together with its
exponentials. -/
noncomputable def W (bs : List ℂ) : Submodule ℚ ℂ where
  carrier := {a | a ∈ Mt.closure (S bs) ∧ ex a ∈ Mt.closure (S bs)}
  add_mem' {a b} ha hb := by
    refine ⟨(clF (S bs)).add_mem ha.1 hb.1, ?_⟩
    rw [ex_add]
    exact (clF (S bs)).mul_mem ha.2 hb.2
  zero_mem' := by
    refine ⟨(clF (S bs)).zero_mem, ?_⟩
    have : ex 0 = 1 := by simp [ex]
    rw [this]
    exact (clF (S bs)).one_mem
  smul_mem' q a ha := by
    refine ⟨?_, ?_⟩
    · change q • a ∈ clF (S bs)
      rw [Rat.smul_def]
      exact (clF (S bs)).mul_mem (SubfieldClass.ratCast_mem _ q) ha.1
    · refine cl_pow_root q.den_pos ?_
      rw [ex_qsmul]
      have h := ha.2
      change ex a ∈ clF (S bs) at h
      exact zpow_mem h _

lemma span_le_W (bs : List ℂ) :
    Submodule.span ℚ (insert (1 : ℂ) {x | x ∈ bs}) ≤ W bs := by
  rw [Submodule.span_le]
  intro x hx
  rcases hx with rfl | hx
  · refine ⟨(clF (S bs)).one_mem, ?_⟩
    rw [ex_one]
    exact (clF (S bs)).neg_mem (clF (S bs)).one_mem
  · obtain ⟨h1, h2⟩ := mem_S_of_mem hx
    exact ⟨subset_cl _ h1, subset_cl _ h2⟩

lemma reduce : ∀ as : List ℂ, IsLadder as → ∃ bs : List ℂ, IsLadder bs ∧ bs.Nodup ∧
    (1 : ℂ) ∉ bs ∧ LinearIndepOn ℚ id (insert (1 : ℂ) {x | x ∈ bs}) ∧
    Mt.closure (S as) ⊆ Mt.closure (S bs)
  | [], _ => ⟨[], trivial, List.nodup_nil, by simp,
      by simpa using LinearIndepOn.singleton (R := ℚ) (v := id) (i := (1 : ℂ)) one_ne_zero,
      Subset.rfl⟩
  | a :: as, ⟨has, ha⟩ => by
    obtain ⟨bs, hbl, hnd, h1, hli, hsub⟩ := reduce as has
    have hSas : S as ⊆ Mt.closure (S bs) := (subset_cl _).trans hsub
    by_cases hspan : a ∈ Submodule.span ℚ (insert (1 : ℂ) {x | x ∈ bs})
    · obtain ⟨hA, hE⟩ := span_le_W bs hspan
      refine ⟨bs, hbl, hnd, h1, hli, ?_⟩
      refine Mt.closure_subset_closure_of_subset_closure ?_
      rw [S_cons]
      exact insert_subset hA (insert_subset hE hSas)
    · have hsub' : Mt.closure (S bs) ⊆ Mt.closure (S (a :: bs)) :=
        Mt.closure_subset_closure (by rw [S_cons]; exact (subset_insert _ _).trans (subset_insert _ _))
      have ha_mem : a ∉ bs := fun h => hspan (Submodule.subset_span (Or.inr h))
      have ha1 : a ≠ 1 := fun h => hspan (Submodule.subset_span (Or.inl h))
      refine ⟨a :: bs, ⟨hbl, ?_⟩, List.nodup_cons.2 ⟨ha_mem, hnd⟩, ?_, ?_, ?_⟩
      · rcases ha with ha | ha
        · exact Or.inl (hsub ha)
        · exact Or.inr (hsub ha)
      · intro h
        rcases List.mem_cons.1 h with h | h
        · exact ha1 h.symm
        · exact h1 h
      · have : insert (1 : ℂ) {x | x ∈ a :: bs} = insert a (insert (1 : ℂ) {x | x ∈ bs}) := by
          ext x
          simp only [mem_insert_iff, mem_setOf_eq, List.mem_cons]
          tauto
        rw [this]
        exact hli.id_insert hspan
      · refine Mt.closure_subset_closure_of_subset_closure ?_
        rw [S_cons]
        refine insert_subset (subset_cl _ ?_) (insert_subset (subset_cl _ ?_) (hSas.trans hsub'))
        · rw [S_cons]; exact mem_insert _ _
        · rw [S_cons]; exact mem_insert_of_mem _ (mem_insert _ _)

/-! ## Ascent: Schanuel forbids `i π` on a reduced ladder -/

lemma piI_not_mem (hS : SchanuelConjecture) (bs : List ℂ) (hbl : IsLadder bs) (hnd : bs.Nodup)
    (h1 : (1 : ℂ) ∉ bs) (hli : LinearIndepOn ℚ id (insert (1 : ℂ) {x | x ∈ bs})) :
    (Real.pi * Complex.I : ℂ) ∉ Mt.closure (S bs) := by
  intro hL
  set L : ℂ := Real.pi * Complex.I with hLdef
  have hL0 : L ≠ 0 := by
    simp [hLdef, Real.pi_ne_zero, Complex.I_ne_zero]
  set T : Finset ℂ := insert 1 bs.toFinset with hT
  have hTset : ((T : Set ℂ)) = insert (1 : ℂ) {x | x ∈ bs} := by
    ext x; simp [hT]
  have hTcard : T.card = bs.length + 1 := by
    rw [hT, Finset.card_insert_of_notMem (by simpa using h1), List.toFinset_card_of_nodup hnd]
  set n := T.card
  let e : T ≃ Fin n := T.equivFin
  let z : Fin n → ℂ := fun i => L * ((e.symm i : T) : ℂ)
  have hz : LinearIndependent ℚ z := by
    have h0 : LinearIndependent ℚ (fun x : (T : Set ℂ) => (x : ℂ)) := by
      have := hli
      rw [← hTset] at this
      exact this
    have h2 : LinearIndependent ℚ (fun i : Fin n => ((e.symm i : T) : ℂ)) :=
      h0.comp (fun i => e.symm i) e.symm.injective
    have hinj : Function.Injective (LinearMap.mulLeft ℚ L) := by
      intro x y hxy
      simpa [hL0] using hxy
    exact h2.map' (LinearMap.mulLeft ℚ L) (LinearMap.ker_eq_bot.2 hinj)
  obtain ⟨s, hs, hind⟩ := hS n z hz
  set f : s → ℂ := fun i => Sum.elim z (fun j => Complex.exp (z j)) (i : Fin n ⊕ Fin n) with hf
  have hfinj : Function.Injective f := hind.injective
  -- all values lie in the closure
  have hval : ∀ t ∈ T, L * t ∈ Mt.closure (S bs) ∧ Complex.exp (L * t) ∈ Mt.closure (S bs) := by
    intro t ht
    have ht' : t = 1 ∨ t ∈ bs := by simpa [hT] using ht
    rcases ht' with rfl | ht'
    · refine ⟨by simpa using hL, ?_⟩
      have : Complex.exp (L * 1) = -1 := by
        rw [mul_one, hLdef]; exact Complex.exp_pi_mul_I
      rw [this]
      exact (clF (S bs)).neg_mem (clF (S bs)).one_mem
    · obtain ⟨hb1, hb2⟩ := mem_S_of_mem ht'
      exact ⟨(clF (S bs)).mul_mem hL (subset_cl _ hb1), subset_cl _ hb2⟩
  have hrange : range f ⊆ Mt.closure (S bs) := by
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    rcases i with j | j
    · exact (hval _ (e.symm j).2).1
    · exact (hval _ (e.symm j).2).2
  have hindep : Mt.Indep (range f) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact (algebraicIndependent_subtype_range hfinj).2 hind
  have hcard : ((n : ℕ) : ℕ∞) ≤ (range f).encard := by
    have := hfinj.encard_range
    simpa [ENat.card_eq_coe_fintype_card, hs] using this
  have hle := hindep.encard_le_eRk_of_subset hrange
  rw [Mt.eRk_closure_eq] at hle
  have hrk := eRk_S_le bs hbl
  have : ((bs.length + 1 : ℕ) : ℕ∞) ≤ (bs.length : ℕ∞) := by
    rw [← hTcard]
    exact hcard.trans (hle.trans hrk)
  norm_cast at this
  omega

/-! ## Descent: every algebraically based number sits on a ladder -/

/-- Numbers reached by some ladder. -/
def G : Set ℂ := {z | ∃ as : List ℂ, IsLadder as ∧ z ∈ Mt.closure (S as)}

lemma G_pair {x y : ℂ} (hx : x ∈ G) (hy : y ∈ G) :
    ∃ as : List ℂ, IsLadder as ∧ x ∈ Mt.closure (S as) ∧ y ∈ Mt.closure (S as) := by
  obtain ⟨as, has, hxa⟩ := hx
  obtain ⟨bs, hbs, hyb⟩ := hy
  exact ⟨bs ++ as, isLadder_append has bs hbs,
    Mt.closure_subset_closure (S_append_left bs as) hxa,
    Mt.closure_subset_closure (S_append_right bs as) hyb⟩

lemma G_finset (c : ℕ → ℂ) (hc : ∀ n, c n ∈ G) :
    ∀ F : Finset ℕ, ∃ as : List ℂ, IsLadder as ∧ ∀ n ∈ F, c n ∈ Mt.closure (S as) := by
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨[], trivial, by simp⟩
  | insert k F _ ih =>
    obtain ⟨as, has, hF⟩ := ih
    obtain ⟨bs, hbs, hk⟩ := hc k
    refine ⟨bs ++ as, isLadder_append has bs hbs, ?_⟩
    intro n hn
    rcases Finset.mem_insert.1 hn with rfl | hn
    · exact Mt.closure_subset_closure (S_append_right bs as) hk
    · exact Mt.closure_subset_closure (S_append_left bs as) (hF n hn)

/-- The ladder numbers form a subfield. -/
noncomputable def GF : Subfield ℂ where
  carrier := G
  mul_mem' {x y} hx hy := by
    obtain ⟨as, has, hx', hy'⟩ := G_pair hx hy
    exact ⟨as, has, (clF (S as)).mul_mem hx' hy'⟩
  one_mem' := ⟨[], trivial, (clF (S [])).one_mem⟩
  add_mem' {x y} hx hy := by
    obtain ⟨as, has, hx', hy'⟩ := G_pair hx hy
    exact ⟨as, has, (clF (S as)).add_mem hx' hy'⟩
  zero_mem' := ⟨[], trivial, (clF (S [])).zero_mem⟩
  neg_mem' {x} hx := by
    obtain ⟨as, has, hx'⟩ := hx
    exact ⟨as, has, (clF (S as)).neg_mem hx'⟩
  inv_mem' x hx := by
    obtain ⟨as, has, hx'⟩ := hx
    exact ⟨as, has, (clF (S as)).inv_mem hx'⟩

lemma GF_closed : IsELClosed GF := by
  refine ⟨?_, ?_⟩
  · intro p hp hc z hz
    obtain ⟨as, has, hF⟩ := G_finset p.coeff hc p.support
    refine ⟨as, has, cl_root p hp ?_ z hz⟩
    intro n
    by_cases hn : n ∈ p.support
    · exact hF n hn
    · rw [Polynomial.notMem_support_iff.1 hn]
      exact (clF (S as)).zero_mem
  · intro x
    constructor
    · rintro ⟨as, has, hx⟩
      refine ⟨x :: as, ⟨has, Or.inl hx⟩, subset_cl _ ?_⟩
      rw [S_cons]
      exact mem_insert_of_mem _ (mem_insert _ _)
    · rintro ⟨as, has, hx⟩
      refine ⟨x :: as, ⟨has, Or.inr hx⟩, subset_cl _ ?_⟩
      rw [S_cons]
      exact mem_insert _ _

lemma not_algebraicallyBased_pi (hS : SchanuelConjecture) : ¬ AlgebraicallyBased (Real.pi : ℂ) := by
  intro h
  have hpi : (Real.pi : ℂ) ∈ GF := h GF GF_closed
  have hI : Complex.I ∈ GF := by
    obtain ⟨as, has, -⟩ := hpi
    refine ⟨as, has, cl_pow_root (d := 2) (by norm_num) ?_⟩
    rw [Complex.I_sq]
    exact (clF (S as)).neg_mem (clF (S as)).one_mem
  have hpiI : (Real.pi * Complex.I : ℂ) ∈ GF := GF.mul_mem hpi hI
  obtain ⟨as, has, hmem⟩ := hpiI
  obtain ⟨bs, hbl, hnd, h1, hli, hsub⟩ := reduce as has
  exact piI_not_mem hS bs hbl hnd h1 hli (hsub hmem)

/-! ## The quadratrix field sits inside every `EL`-closed field -/

lemma sq_root_mem {F : Subfield ℂ} (hF : IsELClosed F) {c z : ℂ} (hc : c ∈ F) (hz : z ^ 2 = c) :
    z ∈ F := by
  refine hF.1 (Polynomial.X ^ 2 - Polynomial.C c) (Polynomial.X_pow_sub_C_ne_zero (by norm_num) c)
    ?_ z ?_
  · intro n
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> first
      | exact F.sub_mem F.one_mem hc | exact F.sub_mem F.one_mem F.zero_mem
      | exact F.sub_mem F.zero_mem hc | exact F.sub_mem F.zero_mem F.zero_mem
  · simp [hz]

lemma qc_mem {F : Subfield ℂ} (hF : IsELClosed F) {x : ℝ} (hx : QuadratrixConstructible x) :
    (x : ℂ) ∈ F := by
  have hI : Complex.I ∈ F := sq_root_mem hF (F.neg_mem F.one_mem) Complex.I_sq
  induction hx with
  | rat q => simpa using SubfieldClass.ratCast_mem F q
  | add _ _ ihx ihy => simpa using F.add_mem ihx ihy
  | neg _ ihx => simpa using F.neg_mem ihx
  | mul _ _ ihx ihy => simpa using F.mul_mem ihx ihy
  | inv _ ihx => simpa using F.inv_mem ihx
  | @sqrt x _ hpos ihx =>
    refine sq_root_mem hF ihx ?_
    rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
  | @sinPi x _ ihx =>
    have h1 : Complex.exp (Real.pi * Complex.I * x) ∈ F := (hF.2 _).1 ihx
    have h2 : Complex.exp (Real.pi * Complex.I * (-(x : ℂ))) ∈ F := (hF.2 _).1 (F.neg_mem ihx)
    have h2' : (2 : ℂ) ∈ F := by simpa using SubfieldClass.ratCast_mem F 2
    have heq : ((Real.sin (Real.pi * x) : ℝ) : ℂ) =
        (Complex.exp (Real.pi * Complex.I * (-(x : ℂ))) - Complex.exp (Real.pi * Complex.I * x))
          * Complex.I / 2 := by
      rw [Complex.ofReal_sin, Complex.sin]
      push_cast
      congr 3 <;> ring_nf
    rw [heq]
    exact F.div_mem (F.mul_mem (F.sub_mem h2 h1) hI) h2'
  | @arcsinDivPi x _ hlo hhi ihx =>
    refine (hF.2 _).2 ?_
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have heq : Complex.exp (Real.pi * Complex.I * ((Real.arcsin x / Real.pi : ℝ) : ℂ)) =
        ((Real.sqrt (1 - x ^ 2) : ℝ) : ℂ) + (x : ℂ) * Complex.I := by
      have : (Real.pi * Complex.I * ((Real.arcsin x / Real.pi : ℝ) : ℂ)) =
          ((Real.arcsin x : ℝ) : ℂ) * Complex.I := by
        push_cast
        field_simp
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_arcsin, Real.sin_arcsin hlo hhi]
    rw [heq]
    refine F.add_mem ?_ (F.mul_mem ihx hI)
    refine sq_root_mem hF (c := 1 - (x : ℂ) ^ 2) (F.sub_mem F.one_mem (F.pow_mem ihx 2)) ?_
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith)]
    push_cast
    ring

end OMA.P_arxiv_2406_14032

open OMA.P_arxiv_2406_14032 OMA.S_arxiv_2406_14032 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_14032.main := by
  intro hS
  have hpi := not_algebraicallyBased_pi hS
  have hQ : ¬ QuadratrixConstructible Real.pi := fun h => hpi (fun F hF => qc_mem hF h)
  refine ⟨fun h => hQ ?_, hQ, hpi⟩
  have := QuadratrixConstructible.mul h h
  rwa [Real.mul_self_sqrt Real.pi_pos.le] at this
