/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @petepp2 (upstream commit d823e3246bb153297822b0e7ca96e572ca86ec84).
Proof from @bufoproover (PR #201393, commit 5506b5607e98fd48f5206d10fb100523f7261e74).
Source: https://github.com/bufoproover/open-math-agents/blob/5506b5607e98fd48f5206d10fb100523f7261e74/proofs/mo-489833.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_489833

open Set Function Filter Topology Cardinal
namespace OMA.Aux489833
open PiNat hiding dist
universe u v
abbrev Bits := ℕ → Bool
abbrev Alphabet := Bool × Bool
abbrev Code := ℕ → Alphabet

def interlace (b c : Bits) (i : ℕ) : Bool := if i % 2 = 0 then b (i/2) else c (i/2)

lemma interlace_even (b c : Bits) (i : ℕ) : interlace b c (2*i) = b i := by
  simp [interlace, Nat.mul_comm 2 i]

lemma interlace_odd (b c : Bits) (i : ℕ) : interlace b c (2*i+1) = c i := by
  have hd : (2*i+1)/2 = i := by omega
  simp [interlace, hd]

lemma interlace_cont {A : Type*} [TopologicalSpace A] {b c : A → Bits}
    (hb : Continuous b) (hc : Continuous c) : Continuous (fun x => interlace (b x) (c x)) := by
  apply continuous_pi
  intro i
  by_cases hi : i % 2 = 0
  · simpa [interlace, hi, Function.comp_def] using (continuous_apply (i/2)).comp hb
  · simpa [interlace, hi, Function.comp_def] using (continuous_apply (i/2)).comp hc

def encode (s : Code) : Bits := interlace (fun i => (s i).1) (fun i => (s i).2)

lemma encode_cont : Continuous encode :=
  interlace_cont (continuous_pi fun i => continuous_fst.comp (continuous_apply i))
    (continuous_pi fun i => continuous_snd.comp (continuous_apply i))

lemma encode_inj : Injective encode := by
  intro s t h
  funext i
  have h₁ := congrFun h (2*i)
  have h₂ := congrFun h (2*i+1)
  simp only [encode, interlace_even] at h₁
  simp only [encode, interlace_odd] at h₂
  exact Prod.ext h₁ h₂

def thin (b : Bits) : Bits := interlace b (fun _ => false)

lemma thin_cont : Continuous thin := interlace_cont continuous_id continuous_const

lemma thin_inj : Injective thin := by
  intro b c h
  funext i
  simpa only [thin, interlace_even] using congrFun h (2*i)

lemma thin_nd : IsNowhereDense (range thin) := by
  have hc := (isCompact_range thin_cont).isClosed
  rw [hc.isNowhereDense_iff]
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hn : range thin ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  obtain ⟨_, ⟨a,n,rfl⟩, hxa, hs⟩ := (isTopologicalBasis_cylinders (fun _ => Bool)).mem_nhds_iff.mp hn
  let y := Function.update x (2*n+1) true
  have hy : y ∈ cylinder a n := by
    intro i hi
    have he : i ≠ 2*n+1 := by omega
    simpa [y, Function.update_of_ne he] using hxa i hi
  obtain ⟨b,hb⟩ := hs hy
  have hh := congrFun hb (2*n+1)
  simp [thin, interlace_odd, y] at hh

lemma local_copy {X : Type*} [MetricSpace X] [CompactSpace X] [PerfectSpace X]
    {U : Set X} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ e : Bits → X, Continuous e ∧ Injective e ∧ IsNowhereDense (range e) ∧ range e ⊆ U := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho x hx
  let V := Metric.ball x (r/2)
  have hV : V.Nonempty := ⟨x,Metric.mem_ball_self (half_pos hr)⟩
  have hcl : closure V ⊆ U := by
    apply Metric.closure_ball_subset_closedBall.trans
    exact (Metric.closedBall_subset_ball (half_lt_self hr)).trans hs
  obtain ⟨e,he,hce,hie⟩ := Metric.isOpen_ball.perfect_closure.exists_nat_bool_injection (hV.mono subset_closure)
  refine ⟨e ∘ thin, hce.comp thin_cont, hie.comp thin_inj, ?_, ?_⟩
  · rw [range_comp]
    exact (hce.isClosedEmbedding hie).isEmbedding.isInducing.isNowhereDense_image thin_nd
  · rw [range_comp]
    exact (image_subset_range _ _).trans (he.trans hcl)

lemma finite_nd {J X : Type*} [Fintype J] [TopologicalSpace X] (t : J → Set X)
    (hc : ∀ j, IsClosed (t j)) (h : ∀ j, IsNowhereDense (t j)) : IsNowhereDense (⋃ j, t j) := by
  classical
  have aux : ∀ s : Finset J, IsClosed (⋃ j ∈ s, t j) ∧ IsNowhereDense (⋃ j ∈ s, t j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      have he : (⋃ j ∈ insert a s, t j) = t a ∪ ⋃ j ∈ s, t j := by ext x; simp
      rw [he]
      have h₁ := isClosed_isNowhereDense_iff_compl.mp ⟨hc a,h a⟩
      have h₂ := isClosed_isNowhereDense_iff_compl.mp ih
      apply isClosed_isNowhereDense_iff_compl.mpr
      rw [compl_union]
      exact ⟨h₁.1.inter h₂.1, h₁.2.inter_of_isOpen_left h₂.2 h₁.1⟩
  simpa using (aux Finset.univ).2

lemma disjoint_copies {I X : Type*} [Countable I] [MetricSpace X] [CompactSpace X]
    [PerfectSpace X] (U : I → Set X) (ho : ∀ i, IsOpen (U i)) (hn : ∀ i, (U i).Nonempty) :
    ∃ e : I → Bits → X, (∀ i, Continuous (e i) ∧ Injective (e i) ∧ range (e i) ⊆ U i) ∧
    Pairwise (fun i j => Disjoint (range (e i)) (range (e j))) := by
  classical
  obtain ⟨a,ha⟩ := (countable_iff_exists_injective I).mp inferInstance
  let B := fun i => {e : Bits → X // Continuous e ∧ Injective e ∧ IsNowhereDense (range e) ∧ range e ⊆ U i}
  let R : I → I → Prop := fun j i => a j < a i
  have hw : WellFounded R := (measure a).wf
  have step (i : I) (prev : ∀ j, R j i → B j) :
      ∃ e : B i, ∀ j (h : R j i), Disjoint (range e.val) (range (prev j h).val) := by
    let J := {j : I // R j i}
    have : Finite J := Finite.of_injective (fun j : J => (⟨a j.val,j.property⟩ : Fin (a i)))
      (fun j k h => Subtype.ext (ha (congrArg Fin.val h)))
    let _ : Fintype J := Fintype.ofFinite J
    let W : Set X := ⋃ j : J, range (prev j j.property).val
    have hCls (j : J) : IsClosed (range (prev j j.property).val) :=
      (isCompact_range (prev j j.property).property.1).isClosed
    have hW : IsClosed W ∧ IsNowhereDense W := ⟨isClosed_iUnion_of_finite hCls,
      finite_nd _ hCls (fun j => (prev j j.property).property.2.2.1)⟩
    have hc := isClosed_isNowhereDense_iff_compl.mp hW
    obtain ⟨e,he,hi,hd,hs⟩ := local_copy ((ho i).inter hc.1)
      ((dense_iff_inter_open.mp hc.2) (U i) (ho i) (hn i))
    refine ⟨⟨e,he,hi,hd,fun _ hx => (hs hx).1⟩, fun j hj => Set.disjoint_left.mpr ?_⟩
    intro x hx hxj
    exact (hs hx).2 (mem_iUnion.mpr ⟨⟨j,hj⟩,hxj⟩)
  let F : ∀ i, (∀ j, R j i → B j) → B i := fun i prev => Classical.choose (step i prev)
  let f := hw.fix F
  have hf : ∀ i, f i = F i (fun j _ => f j) := fun i => WellFounded.fix_eq _ _ _
  refine ⟨fun i => (f i).val, fun i => ⟨(f i).property.1,(f i).property.2.1,(f i).property.2.2.2⟩, ?_⟩
  have aux : ∀ i j, R j i → Disjoint (range (f i).val) (range (f j).val) := by
    intro i j h
    conv_lhs => rw [hf i]
    exact (Classical.choose_spec (step i (fun j _ => f j))) j h
  intro i j h
  rcases lt_or_gt_of_ne (fun hij => h (ha hij)) with hj | hi
  · exact (aux j i hj).symm
  · exact aux i j hi

def extend (l : List Alphabet) : Code := fun i => if h : i < l.length then l[i] else default

noncomputable def key (S : Set Code) (s : Code) : List Alphabet :=
  List.ofFn (fun i : Fin (shortestPrefixDiff s S) => s i)

lemma key_prefix (S : Set Code) (s : Code) : extend (key S s) ∈ cylinder s (shortestPrefixDiff s S) := by
  intro i hi
  have h' : i < (key S s).length := by simpa [key] using hi
  rw [extend, dif_pos h']
  simp [key]

lemma same_cyl {s t : Code} {n m : ℕ} (h : t ∈ cylinder s n) (hm : m ≤ n) :
    cylinder t m = cylinder s m := mem_cylinder_iff_eq.mp (cylinder_anti s hm h)

lemma key_const {S : Set Code} (hc : IsClosed S) {s t : Code} (hs : s ∉ S)
    (ht : t ∈ cylinder s (shortestPrefixDiff s S)) : t ∉ S ∧ key S t = key S s := by
  classical
  have hd : Disjoint S (cylinder s (shortestPrefixDiff s S)) := by
    simp only [shortestPrefixDiff, dif_pos (exists_disjoint_cylinder hc hs)]
    exact Nat.find_spec (exists_disjoint_cylinder hc hs)
  have ht' : t ∉ S := fun h => Set.disjoint_left.mp hd h ht
  have hle : shortestPrefixDiff t S ≤ shortestPrefixDiff s S := by
    rw [shortestPrefixDiff, dif_pos (exists_disjoint_cylinder hc ht')]
    apply Nat.find_min'
    rwa [same_cyl ht le_rfl]
  have hge : shortestPrefixDiff s S ≤ shortestPrefixDiff t S := by
    have eq := same_cyl ht hle
    have hd' : Disjoint S (cylinder t (shortestPrefixDiff t S)) := by
      simp only [shortestPrefixDiff, dif_pos (exists_disjoint_cylinder hc ht')]
      exact Nat.find_spec (exists_disjoint_cylinder hc ht')
    rw [eq] at hd'
    conv_lhs => rw [shortestPrefixDiff, dif_pos (exists_disjoint_cylinder hc hs)]
    exact Nat.find_min' _ hd'
  refine ⟨ht', ?_⟩
  simp only [key, le_antisymm hle hge]
  exact congrArg List.ofFn (funext fun i => ht i i.isLt)

lemma depth_le {S : Set Code} (hc : IsClosed S) {s t : Code} {n : ℕ}
    (hs : s ∈ S) (ht : t ∉ S) (h : t ∈ cylinder s n) : n ≤ shortestPrefixDiff t S := by
  classical
  by_contra! hh
  have hd : Disjoint S (cylinder t (shortestPrefixDiff t S)) := by
    simp only [shortestPrefixDiff, dif_pos (exists_disjoint_cylinder hc ht)]
    exact Nat.find_spec (exists_disjoint_cylinder hc ht)
  exact Set.disjoint_left.mp hd hs (fun i hi => (h i (hi.trans hh)).symm)

lemma cyl_modulus {X : Type*} [MetricSpace X] {g : Code → X} {s : Code} (hg : ContinuousAt g s)
    {ε : ℝ} (hε : 0 < ε) : ∃ n, ∀ t ∈ cylinder s n, dist (g t) (g s) < ε := by
  have hh : g ⁻¹' Metric.ball (g s) ε ∈ 𝓝 s := hg (Metric.ball_mem_nhds _ hε)
  obtain ⟨_, ⟨a,n,rfl⟩, hsa, hsub⟩ := (isTopologicalBasis_cylinders (fun _ => Alphabet)).mem_nhds_iff.mp hh
  rw [← mem_cylinder_iff_eq.mp hsa] at hsub
  exact ⟨n,fun t ht => hsub ht⟩

lemma uniform_cyl {X : Type*} [MetricSpace X] (p : Code → X) (hp : Continuous p)
    {ε : ℝ} (he : 0 < ε) : ∃ n, ∀ s t : Code, t ∈ cylinder s n → dist (p t) (p s) < ε := by
  classical
  have ex (s : Code) : ∃ n, ∀ t ∈ cylinder s n, dist (p t) (p s) < ε/2 :=
    cyl_modulus (s := s) hp.continuousAt (half_pos he)
  choose N hN using ex
  have hcov : (univ : Set Code) ⊆ ⋃ s : Code, cylinder s (N s) :=
    fun s _ => mem_iUnion.mpr ⟨s,self_mem_cylinder _ _⟩
  obtain ⟨K,hK⟩ := isCompact_univ.elim_finite_subcover
    (fun s : Code => cylinder s (N s)) (fun s => isOpen_cylinder _ s _) hcov
  refine ⟨K.sup N,fun s t ht => ?_⟩
  obtain ⟨a,hs⟩ := mem_iUnion.mp (hK (mem_univ s))
  obtain ⟨ha,hs'⟩ := mem_iUnion.mp hs
  have hle : N a ≤ K.sup N := Finset.le_sup ha
  have ht' : t ∈ cylinder a (N a) := fun i hi => (ht i (hi.trans_le hle)).trans (hs' i hi)
  have hd := dist_triangle (p t) (p a) (p s)
  rw [dist_comm (p a) (p s)] at hd
  linarith [hN a t ht', hN a s hs']

lemma continuous_paste {X : Type*} [MetricSpace X] (S : Set Code) (hS : IsClosed S)
    (g : Code → X) (hg : Continuous g) (e : List Alphabet → Code → X) (he : ∀ l, Continuous (e l))
    (hclose : ∀ l t, dist (e l t) (g (extend l)) < ((l.length : ℝ)+1)⁻¹) :
    ∃ p : Code → X, Continuous p ∧ (∀ s ∈ S, p s = g s) ∧
      (∀ s ∉ S, p s = e (key S s) s) := by
  classical
  let p := fun s : Code => if s ∈ S then g s else e (key S s) s
  refine ⟨p, continuous_iff_continuousAt.mpr fun s => ?_, fun s hs => if_pos hs, fun s hs => if_neg hs⟩
  change Tendsto p (𝓝 s) (𝓝 (p s))
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_cases hs : s ∈ S
  · obtain ⟨n,hn⟩ := cyl_modulus (s := s) hg.continuousAt (half_pos hε)
    obtain ⟨m,hm⟩ := exists_nat_gt ((ε/2)⁻¹)
    filter_upwards [(isOpen_cylinder (fun _ => Alphabet) s (max m n)).mem_nhds (self_mem_cylinder _ _)] with t ht
    have ht' := cylinder_anti s (le_max_right m n) ht
    by_cases htS : t ∈ S
    · have := hn t ht'
      simpa [p, hs, htS] using this.trans (half_lt_self hε)
    have hdepth := depth_le hS hs htS ht
    have hlen : m ≤ (key S t).length := by simpa [key] using (le_max_left m n).trans hdepth
    have hrad : ((key S t).length + 1 : ℝ)⁻¹ < ε/2 := by
      have hn' : (m : ℝ) ≤ ((key S t).length : ℝ) := by exact_mod_cast hlen
      have hlt : (ε/2)⁻¹ < ((key S t).length + 1 : ℝ) := by linarith
      simpa only [inv_inv] using (inv_lt_inv₀ (by positivity : 0 < ((key S t).length + 1 : ℝ)) (by positivity : 0 < (ε/2)⁻¹)).2 hlt
    have hc : extend (key S t) ∈ cylinder s n := by
      intro i hi
      exact ((key_prefix S t) i (lt_of_lt_of_le hi ((le_max_right m n).trans hdepth))).trans (ht' i hi)
    simp only [p, if_pos hs, if_neg htS]
    have hh := dist_triangle (e (key S t) t) (g (extend (key S t))) (g s)
    linarith [hclose (key S t) t, hn _ hc]
  · obtain ⟨n,hn⟩ := cyl_modulus (s := s) (he (key S s)).continuousAt hε
    filter_upwards [(isOpen_cylinder (fun _ => Alphabet) s (max n (shortestPrefixDiff s S))).mem_nhds (self_mem_cylinder _ _)] with t ht
    obtain ⟨htS,hkey⟩ := key_const hS hs (cylinder_anti s (le_max_right _ _) ht)
    simpa [p, hs, htS, hkey] using hn t (cylinder_anti s (le_max_left _ _) ht)

def cut (n : ℕ) (s : Code) : Code := fun i => s (i+n)
def Related (s t : Code) : Prop := ∃ m n, cut m s = cut n t

def prepend (b : Alphabet) (s : Code) : Code
  | 0 => b
  | n+1 => s n

lemma rel_refl (s : Code) : Related s s := ⟨0,0,rfl⟩
lemma rel_symm {s t : Code} : Related s t → Related t s := by
  rintro ⟨m,n,h⟩
  exact ⟨n,m,h.symm⟩
lemma rel_trans {s t u : Code} : Related s t → Related t u → Related s u := by
  rintro ⟨m,n,h⟩ ⟨p,q,k⟩
  refine ⟨p+m,n+q,funext fun i => ?_⟩
  have h₁ := congrFun h (i+p)
  have h₂ := congrFun k (i+n)
  simp only [cut, Nat.add_left_comm, Nat.add_comm] at *
  exact h₁.trans h₂

def marker (i : ℕ) : Bool := decide (i.sqrt ^ 2 = i)
def seed (b : Bits) : Code := fun i => (marker i, b (Nat.unpair i).1)

lemma marker_rigid {m n : ℕ} (h : ∀ i, marker (i+m) = marker (i+n)) : m = n := by
  have aux : ∀ a b : ℕ, a < b → (∀ i, marker (i+a) = marker (i+b)) → False := by
    intro a b hab hh
    let j := b + 1
    have hj : a ≤ j^2 := by
      dsimp [j]
      nlinarith
    have e₁ : j^2-a+a = j^2 := by omega
    have e₂ : j^2 < j^2-a+b := by omega
    have e₃ : j^2-a+b < (j+1)^2 := by
      have hl : j^2-a ≤ j^2 := Nat.sub_le ..
      dsimp [j] at *
      nlinarith
    have e₄ : (j^2-a+b).sqrt = j := (Nat.eq_sqrt'.mpr ⟨e₂.le,e₃⟩).symm
    have hh' := hh (j^2-a)
    rw [e₁] at hh'
    simp [marker, e₄, e₂.ne] at hh'
  rcases lt_trichotomy m n with hm | he | hn
  · exact (aux m n hm h).elim
  · exact he
  · exact (aux n m hn fun i => (h i).symm).elim

lemma seed_related {b c : Bits} (h : Related (seed b) (seed c)) : b = c := by
  obtain ⟨m,n,h⟩ := h
  have he : m = n := marker_rigid (fun i => congrArg Prod.fst (congrFun h i))
  subst n
  funext k
  have hm := Nat.right_le_pair k m
  have hc := congrArg Prod.snd (congrFun h (Nat.pair k m - m))
  simpa [cut, seed, Nat.sub_add_cancel hm] using hc

lemma seed_cont : Continuous seed := by
  apply continuous_pi
  intro i
  exact continuous_const.prodMk (continuous_apply _)

def read (s : Code) (i : ℕ) : Bool := (s (Nat.pair (2*i) 0)).2

lemma read_cont : Continuous read :=
  continuous_pi (fun _ => continuous_snd.comp (continuous_apply _))

lemma read_interlace (b c : Bits) : read (seed (interlace b c)) = b := by
  funext i
  simp [read, seed, interlace_even]

lemma orbit_countable (s : Code) : {t | Related s t}.Countable := by
  classical
  let q : ℕ × List Alphabet → Code := fun p i =>
    if h : i < p.2.length then p.2[i] else cut p.1 s (i-p.2.length)
  apply (countable_range q).mono
  intro t ht
  obtain ⟨m,n,hh⟩ := ht
  refine ⟨(m, List.ofFn (fun i : Fin n => t i)), funext fun i => ?_⟩
  by_cases hi : i < n
  · simp [q, hi]
  · have he : i - n + n = i := Nat.sub_add_cancel (by omega)
    simpa [q, hi, cut, he] using congrFun hh (i-n)

lemma unc_bits : Uncountable Bits := by
  refine ⟨fun hc => ?_⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat Bits
  let b : Bits := fun i => !(f i i)
  obtain ⟨n,hn⟩ := hf b
  have he := congrFun hn n
  cases hf' : f n n <;> simp [b,hf'] at he

lemma mul_small {a b c : Cardinal.{u}} (ha : a < c) (hb : b < c) (hc : ℵ₀ < c) : a*b < c := by
  let d := max (max a b) (ℵ₀ : Cardinal.{u})
  have hd : ℵ₀ ≤ d := le_max_right _ _
  have h : a*b ≤ d*d := mul_le_mul' ((le_max_left a b).trans (le_max_left _ _)) ((le_max_right a b).trans (le_max_left _ _))
  rw [Cardinal.mul_eq_self hd] at h
  exact h.trans_lt (max_lt (max_lt ha hb) hc)

lemma orbit_pick {X : Type u} {A : Type v} [Uncountable X] (F : A → Set X)
    (hcount : ∀ a, (F a).Countable) (cand : X → X → A)
    (hmem : ∀ x z, x ∈ F (cand x z))
    (hdis : ∀ x, Pairwise (fun z w => Disjoint (F (cand x z) \ {x}) (F (cand x w) \ {x}))) :
    ∃ a : X → A, (∀ x, x ∈ F (a x)) ∧
      (∀ x y, a x = a y ∨ Disjoint (F (a x)) (F (a y))) := by
  classical
  obtain ⟨r,hr,he⟩ := Cardinal.exists_ord_eq X
  let _ : IsWellOrder X r := hr
  have hw : WellFounded r := IsWellFounded.wf
  have step (x : X) (prev : ∀ y, r y x → A)
      (good : ∀ y h z k, prev y h = prev z k ∨ Disjoint (F (prev y h)) (F (prev z k))) :
      ∃ b : A, x ∈ F b ∧ ∀ y (h : r y x), b = prev y h ∨ Disjoint (F b) (F (prev y h)) := by
    let I := {y : X // r y x}
    let W := ⋃ i : I, F (prev i i.property)
    by_cases hx : x ∈ W
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact ⟨prev i i.property,hi,good i i.property⟩
    have hI : Cardinal.mk I < Cardinal.mk X := by
      rw [← Ordinal.card_typein]
      exact Cardinal.card_typein_lt x he
    have hW : Cardinal.mk W < Cardinal.mk X := by
      have hb := Cardinal.mk_iUnion_le (fun i : I => F (prev i i.property))
      have hc : (⨆ i : I, Cardinal.mk ↥(F (prev i i.property))) ≤ ℵ₀ :=
        ciSup_le' fun i => (hcount _).le_aleph0
      exact hb.trans_lt (mul_small hI (hc.trans_lt Cardinal.aleph0_lt_mk) Cardinal.aleph0_lt_mk)
    have hchoose : ∃ z, Disjoint (F (cand x z)) W := by
      by_contra! hh
      have hbad : ∀ z, ∃ y : W, y.val ∈ F (cand x z) := by
        intro z
        have hz := hh z
        rw [Set.disjoint_left] at hz
        push Not at hz
        obtain ⟨y,hy,hyW⟩ := hz
        exact ⟨⟨y,hyW⟩,hy⟩
      choose j hj using hbad
      have hji : Injective j := by
        intro z w hz
        by_contra hne
        have hnot : (j z).val ∉ ({x} : Set X) := fun he => hx (mem_singleton_iff.mp he ▸ (j z).property)
        exact Set.disjoint_left.mp (hdis x hne) ⟨hj z,hnot⟩ ⟨hz.symm ▸ hj w,hnot⟩
      exact (not_le_of_gt hW) (Cardinal.mk_le_of_injective hji)
    obtain ⟨z,hz⟩ := hchoose
    refine ⟨cand x z,hmem x z,fun y h => Or.inr (hz.mono_right ?_)⟩
    exact subset_iUnion (fun i : I => F (prev i i.property)) ⟨y,h⟩
  let H : A → A → Prop := fun a b => a = b ∨ Disjoint (F a) (F b)
  have hs (a b : A) : H a b → H b a := fun h => h.elim (fun e => Or.inl e.symm) (fun d => Or.inr d.symm)
  let ff : ∀ x, (∀ y, r y x → A) → A := fun x prev =>
    if h : ∀ y h z k, H (prev y h) (prev z k) then Classical.choose (step x prev h) else cand x x
  let a := hw.fix ff
  have ha x : a x = ff x (fun y _ => a y) := WellFounded.fix_eq _ _ _
  have hrec : ∀ x, x ∈ F (a x) ∧ ∀ y, r y x → H (a x) (a y) := by
    intro x
    induction x using hw.induction with
    | h x ih =>
      have hprev : ∀ y : X, r y x → ∀ z : X, r z x → H (a y) (a z) := by
        intro y hy z hz
        rcases @trichotomous X r _ y z with h | h | h
        · exact hs _ _ ((ih z hz).2 y h)
        · exact Or.inl (congrArg a h)
        · exact (ih y hy).2 z h
      have hs' := Classical.choose_spec (step x (fun y _ => a y) hprev)
      rw [ha x]
      simp only [ff, dif_pos hprev]
      exact hs'
  refine ⟨a,fun x => (hrec x).1,fun x y => ?_⟩
  rcases @trichotomous X r _ x y with h | h | h
  · exact hs _ _ ((hrec y).2 x h)
  · exact Or.inl (congrArg a h)
  · exact (hrec x).2 y h

lemma pick_data {X : Type*} [Uncountable X] (q : Bits → X) (hq : Surjective q) (p : Code → X)
    (hp : ∀ b, p (seed b) = q (read (seed b))) (hi : InjOn p (range seed)ᶜ) :
    ∃ D : Set Code, InjOn p D ∧ SurjOn p D univ ∧
      (∀ b, MapsTo (prepend b) D D) ∧ MapsTo (cut 1) D D := by
  classical
  let O (b : Bits) : Set Code := {t | Related (seed b) t}
  let A := {b : Bits // InjOn p (O b)}
  let F (a : A) := p '' O a.val
  have hn (b : Bits) {t : Code} (ht : t ∈ O b) (hs : t ∈ range seed) : t = seed b := by
    obtain ⟨c,rfl⟩ := hs
    rw [seed_related ht]
  have hg (b : Bits) (hb : p (seed b) ∉ p '' (O b \ range seed)) : InjOn p (O b) := by
    intro t ht u hu he
    by_cases hts : t ∈ range seed
    · have ht' := hn b ht hts
      by_cases hus : u ∈ range seed
      · exact ht'.trans (hn b hu hus).symm
      · exact (hb ⟨u,⟨hu,hus⟩,he.symm.trans (congrArg p ht')⟩).elim
    · by_cases hus : u ∈ range seed
      · exact (hb ⟨t,⟨ht,hts⟩,he.trans (congrArg p (hn b hu hus))⟩).elim
      · exact hi hts hus he
  have hno {b c : Bits} (hne : b ≠ c) :
      Disjoint (p '' (O b \ range seed)) (p '' (O c \ range seed)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨t,⟨ht,hts⟩,rfl⟩ ⟨u,⟨hu,hus⟩,he⟩
    have e := hi hts hus he.symm
    subst u
    exact hne (seed_related (rel_trans ht (rel_symm hu)))
  choose g hqg using hq
  have hgi : Injective g := fun _ _ h => (hqg _).symm.trans ((congrArg q h).trans (hqg _))
  let tag (x z : X) (i : Bool) : Bits := interlace (g x) (interlace (g z) (fun _ => i))
  have htag (x z : X) (i : Bool) : p (seed (tag x z i)) = x := by
    rw [hp, read_interlace, hqg]
  have htaginj {x z w : X} {i j : Bool} (h : tag x z i = tag x w j) : z = w ∧ i = j := by
    have hinner : interlace (g z) (fun _ => i) = interlace (g w) (fun _ => j) := by
      funext n
      simpa only [tag, interlace_odd] using congrFun h (2*n+1)
    refine ⟨hgi (funext fun n => ?_), ?_⟩
    · simpa only [interlace_even] using congrFun hinner (2*n)
    · simpa only [interlace_odd] using congrFun hinner (2*0+1)
  have hcand (x z : X) : ∃ i : Bool, x ∉ p '' (O (tag x z i) \ range seed) := by
    by_cases h : x ∈ p '' (O (tag x z false) \ range seed)
    · refine ⟨true,fun k => Set.disjoint_left.mp (hno ?_) h k⟩
      intro ee
      exact Bool.false_ne_true (htaginj ee).2
    · exact ⟨false,h⟩
  choose bit hbit using hcand
  let cand (x z : X) : A := ⟨tag x z (bit x z), hg _ (by simpa only [htag] using hbit x z)⟩
  have hmem (x z : X) : x ∈ F (cand x z) := ⟨seed _,rel_refl _,htag _ _ _⟩
  have hdis (x : X) : Pairwise (fun z w => Disjoint (F (cand x z) \ {x}) (F (cand x w) \ {x})) := by
    intro z w hne
    apply (hno (fun h => hne (htaginj h).1)).mono
    all_goals
      rintro y ⟨⟨t,ht,rfl⟩,hy⟩
      refine ⟨t,⟨ht,?_⟩,rfl⟩
      intro hts
      exact hy (mem_singleton_iff.mpr ((congrArg p (hn _ ht hts)).trans (htag _ _ _)))
  obtain ⟨a,ha,hpair⟩ := orbit_pick F (fun b => (orbit_countable (seed b.val)).image p) cand hmem hdis
  let D := ⋃ x, O (a x).val
  refine ⟨D,?_,?_,?_,?_⟩
  · intro t ht u hu he
    obtain ⟨x,hx⟩ := mem_iUnion.mp ht
    obtain ⟨y,hy⟩ := mem_iUnion.mp hu
    rcases hpair x y with h | h
    · exact (a x).property hx (h.symm ▸ hy) he
    · exact (Set.disjoint_left.mp h ⟨t,hx,rfl⟩ ⟨u,hy,he.symm⟩).elim
  · intro x _
    obtain ⟨t,ht,he⟩ := ha x
    exact ⟨t,mem_iUnion.mpr ⟨x,ht⟩,he⟩
  · intro b t ht
    obtain ⟨x,hx⟩ := mem_iUnion.mp ht
    exact mem_iUnion.mpr ⟨x,rel_trans hx (⟨0,1,rfl⟩ : Related t (prepend b t))⟩
  · intro t ht
    obtain ⟨x,hx⟩ := mem_iUnion.mp ht
    exact mem_iUnion.mpr ⟨x,rel_trans hx (⟨1,0,rfl⟩ : Related t (cut 1 t))⟩

lemma prefix_result {X : Type} [MetricSpace X] (p : Code → X)
    (hc : Continuous p) (D : Set Code) (hi : InjOn p D) (hs : SurjOn p D Set.univ)
    (hcons : ∀ b, MapsTo (prepend b) D D) (hcut : MapsTo (cut 1) D D) :
    ∃ (k : ℕ) (f : Fin k → X → X), OMA.S_mo_489833.Contracting f ∧
      (⋃ i, range (f i)) = Set.univ := by
  classical
  have hsur (x : X) : ∃ s ∈ D, p s = x := hs (mem_univ x)
  choose s hsD hsp using hsur
  let a : Fin 4 ≃ Alphabet := Fintype.equivOfCardEq (by decide)
  let f : Fin 4 → X → X := fun i x => p (prepend (a i) (s x))
  have hinv {t : Code} (ht : t ∈ D) : s (p t) = t := hi (hsD _) ht (hsp _)
  have hf (i : Fin 4) (x : X) : s (f i x) = prepend (a i) (s x) := hinv (hcons _ (hsD x))
  refine ⟨4,f,?_,eq_of_subset_of_subset (subset_univ _) ?_⟩
  · intro ε hε
    obtain ⟨n,hn⟩ := uniform_cyl p hc (half_pos hε)
    have hcy : ∀ (w : List (Fin 4)) (x y : X),
        s (OMA.S_mo_489833.comp f w x) ∈ cylinder (s (OMA.S_mo_489833.comp f w y)) w.length := by
      intro w
      induction w with
      | nil => intro x y j hj; simp at hj
      | cons i w ih =>
        intro x y j hj
        change s (f i (OMA.S_mo_489833.comp f w x)) j = s (f i (OMA.S_mo_489833.comp f w y)) j
        rw [hf, hf]
        cases j with
        | zero => rfl
        | succ j => exact ih x y j (by simpa using hj)
    refine ⟨n,fun w hw => (Metric.diam_le_of_forall_dist_le (half_pos hε).le ?_).trans_lt (half_lt_self hε)⟩
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    have hh := hcy w x y
    rw [hw] at hh
    simpa only [hsp] using (hn _ _ hh).le
  · intro x _
    let t := cut 1 (s x)
    have hE : prepend (s x 0) t = s x := by
      funext j
      cases j <;> rfl
    have ht : s (p t) = t := hinv (hcut (hsD x))
    refine mem_iUnion.mpr ⟨a.symm (s x 0),p t,?_⟩
    simp only [f, ht, a.apply_symm_apply]
    rw [hE, hsp]
end OMA.Aux489833

open OMA.Aux489833

theorem OMA.solution : type_of% @OMA.S_mo_489833.main := by
  intro X _ _ h
  let : PerfectSpace X := perfectSpace_iff_forall_not_isolated.mpr h
  by_cases hx : Nonempty X
  · let : Nonempty X := hx
    have : Uncountable Bits := unc_bits
    have : Uncountable X := by
      have hne : (Set.univ : Set X).Nonempty := ⟨Classical.choice hx,mem_univ _⟩
      obtain ⟨e,_,_,he⟩ := (PerfectSpace.univ_perfect X).exists_nat_bool_injection hne
      exact he.uncountable
    obtain ⟨q,hq,hqs⟩ := exists_nat_bool_continuous_surjective_of_compact X
    let g : Code → X := q ∘ read
    let U (l : List Alphabet) := Metric.ball (g (extend l)) (((l.length : ℝ)+1)⁻¹)
    obtain ⟨e,he,hed⟩ := disjoint_copies U (fun _ => Metric.isOpen_ball)
      (fun _ => ⟨_,Metric.mem_ball_self (by positivity)⟩)
    obtain ⟨p,hp,hseed,hoff⟩ := continuous_paste (range seed) (isCompact_range seed_cont).isClosed
      g (hq.comp read_cont) (fun l => e l ∘ encode) (fun l => (he l).1.comp encode_cont)
      (fun l t => (he l).2.2 (mem_range_self (encode t)))
    have hi : InjOn p (range seed)ᶜ := by
      intro a ha b hb hab
      rw [hoff a ha, hoff b hb] at hab
      by_cases hk : key (range seed) a = key (range seed) b
      · rw [hk] at hab
        exact encode_inj ((he _).2.1 hab)
      · exact (Set.disjoint_left.mp (hed hk) (mem_range_self (encode a))
          ⟨encode b,hab.symm⟩).elim
    obtain ⟨D,hDi,hDs,hcons,hcut⟩ := pick_data q hqs p (fun b => hseed (seed b) (mem_range_self b)) hi
    exact prefix_result p hp D hDi hDs hcons hcut
  · let : IsEmpty X := not_nonempty_iff.mp hx
    refine ⟨1,fun _ => id, ?_,Subsingleton.elim _ _⟩
    intro ε hε
    refine ⟨0,fun w _ => ?_⟩
    have h' : range (OMA.S_mo_489833.comp (fun _ : Fin 1 => @id X) w) = ∅ := Subsingleton.elim _ _
    simpa [h'] using hε
