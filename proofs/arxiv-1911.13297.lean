import OMAStatements.S_arxiv_1911_13297
/- References:
Alex Chandler, Radmila Sazdanović, Salvatore Stella, and Martha Yip, On the Strength of Chromatic Symmetric Homology for graphs, Conjecture 4.7 (2019), https://arxiv.org/abs/1911.13297.
Azzurra Ciliberti and Luca Moci, On chromatic symmetric homology and planarity of graphs (2023), https://doi.org/10.37236/11397.
-/

/- The star with seven leaves is planar. We exhibit an integral two-chain whose
boundary is twice a cycle, and a mod-two linear functional which vanishes on
every boundary but detects the cycle. The affine maps of the seven leaves
compress both the integral certificate and the check of the functional. -/

namespace StarCounterexample

open OMA.S_arxiv_1911_13297
open scoped BigOperators Classical

def star : SimpleGraph (Fin 8) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨by intro u v; exact Or.symm⟩
  loopless := ⟨by intro v; simp⟩

abbrev Leaf := Fin 7
abbrev Perm8 := Equiv.Perm (Fin 8)

def vertex (e : Leaf) : Fin 8 := e.succ

lemma vertex_pos (e : Leaf) : 0 < vertex e := Nat.succ_pos e.val

lemma vertex_ne_zero (e : Leaf) : vertex e ≠ 0 := ne_of_gt (vertex_pos e)

lemma vertex_injective : Function.Injective vertex := Fin.succ_injective _

def starEdge (e : Leaf) : Edge star :=
  ⟨(0, vertex e), vertex_pos e, Or.inl ⟨rfl, vertex_ne_zero e⟩⟩

lemma star_edge_first (e : Edge star) : first e = 0 := by
  obtain ⟨⟨u,v⟩, huv, h | h⟩ := e
  · exact h.1
  · exact ((show ¬ u < 0 by simp) (h.1 ▸ huv)).elim

lemma star_edge_second (e : Edge star) : second e ≠ 0 := by
  have h : first e < second e := e.property.1
  rw [star_edge_first] at h
  exact ne_of_gt h

lemma starEdge_injective : Function.Injective starEdge := by
  intro a b hab
  exact vertex_injective (congrArg second hab)

lemma starEdge_surjective : Function.Surjective starEdge := by
  intro e
  obtain ⟨v, hv⟩ := Fin.exists_succ_eq.mpr (star_edge_second e)
  exact ⟨v, Subtype.ext (Prod.ext (star_edge_first e).symm hv)⟩

noncomputable def leafEdgeEquiv : Leaf ≃ Edge star :=
  Equiv.ofBijective starEdge ⟨starEdge_injective, starEdge_surjective⟩

lemma vertex_cast_injective : Function.Injective (fun e : Leaf => ((vertex e).val : ℝ)) := by
  intro a b h
  exact vertex_injective (Fin.ext (Nat.cast_inj.mp h))

noncomputable def pos (v : Fin 8) : ℝ × ℝ :=
  if v = 0 then (0,0) else (1,v.val)

lemma star_planar : IsPlanar star := by
  refine ⟨pos, ?_, ?_, ?_⟩
  · intro u v huv
    by_cases hu : u = 0 <;> by_cases hv : v = 0
    · exact hu.trans hv.symm
    · have h := congrArg Prod.fst huv
      simp [pos, hu, hv] at h
    · have h := congrArg Prod.fst huv
      simp [pos, hu, hv] at h
    · have h := congrArg Prod.snd huv
      simp only [pos, if_neg hu, if_neg hv] at h
      exact Fin.ext (Nat.cast_inj.mp h)
  · intro e v hv
    obtain ⟨a,b,ha,hb,hab,hp⟩ := hv
    have h := congrArg Prod.fst hp
    rw [star_edge_first] at h
    by_cases hv : v = 0
    · simp [pos, star_edge_second, hv] at h
      linarith
    · simp [pos, star_edge_second, hv] at h
      linarith
  · intro e f hef
    refine Set.disjoint_left.mpr ?_
    intro x he hf
    obtain ⟨a,b,ha,hb,hab,hp⟩ := he
    obtain ⟨c,d,hc,hd,hcd,hq⟩ := hf
    rw [star_edge_first e] at hp
    rw [star_edge_first f] at hq
    have h₁ := congrArg Prod.fst (hp.trans hq.symm)
    have h₂ := congrArg Prod.snd (hp.trans hq.symm)
    simp [pos, star_edge_second] at h₁ h₂
    have h₃ := mul_left_cancel₀ hb.ne' (h₁.symm ▸ h₂)
    apply hef
    exact Subtype.ext (Prod.ext ((star_edge_first e).trans (star_edge_first f).symm)
      (Fin.ext (Nat.cast_inj.mp h₃)))

abbrev AffParam := Fin 3 × Leaf

def mulFactor (a : Fin 3) : ℕ := 2 ^ a.val

def affLeaf (q : AffParam) (i : Leaf) : Leaf :=
  ⟨(mulFactor q.1 * i.val + q.2.val) % 7, Nat.mod_lt _ (by decide)⟩

def andThenParam (q r : AffParam) : AffParam :=
  (r.1 + q.1, affLeaf r q.2)

def invParam (q : AffParam) : AffParam :=
  (-q.1, - affLeaf (-q.1, 0) q.2)

def oneParam : AffParam := (0,0)

lemma affLeaf_one (i : Leaf) : affLeaf oneParam i = i := by
  apply Fin.ext
  simp [affLeaf, mulFactor, oneParam, Nat.mod_eq_of_lt i.isLt]

lemma affLeaf_mul (q r : AffParam) (i : Leaf) :
    affLeaf (andThenParam q r) i = affLeaf r (affLeaf q i) := by
  rcases q with ⟨a,b⟩
  rcases r with ⟨c,d⟩
  have h : ∀ (a c : Fin 3) (b d i : Fin 7),
      affLeaf (andThenParam (a,b) (c,d)) i = affLeaf (c,d) (affLeaf (a,b) i) := by
    intro a c
    fin_cases a <;> fin_cases c <;> decide
  exact h a c b d i

lemma affLeaf_inv (q : AffParam) (i : Leaf) :
    affLeaf (invParam q) (affLeaf q i) = i ∧ affLeaf q (affLeaf (invParam q) i) = i := by
  have h : ∀ (a : Fin 3) (b i : Fin 7),
      affLeaf (invParam (a,b)) (affLeaf (a,b) i) = i ∧
      affLeaf (a,b) (affLeaf (invParam (a,b)) i) = i := by
    intro a
    fin_cases a <;> decide
  exact h q.1 q.2 i

def affVal (q : AffParam) : Fin 8 → Fin 8 :=
  Fin.cases 0 (fun i => vertex (affLeaf q i))

@[simp] lemma affVal_zero (q : AffParam) : affVal q 0 = 0 := rfl

@[simp] lemma affVal_vertex (q : AffParam) (i : Leaf) :
    affVal q (vertex i) = vertex (affLeaf q i) := rfl

def affPerm (q : AffParam) : Perm8 where
  toFun := affVal q
  invFun := affVal (invParam q)
  left_inv i := Fin.cases rfl (fun j => congrArg vertex (affLeaf_inv q j).1) i
  right_inv i := Fin.cases rfl (fun j => congrArg vertex (affLeaf_inv q j).2) i

@[simp] lemma affPerm_apply (q : AffParam) (i : Fin 8) : affPerm q i = affVal q i := rfl

lemma affPerm_one : affPerm oneParam = 1 := by
  apply Equiv.ext
  intro i
  refine Fin.cases rfl (fun j => ?_) i
  exact congrArg vertex (affLeaf_one j)

lemma affPerm_mul (q r : AffParam) :
    affPerm (andThenParam q r) = affPerm r * affPerm q := by
  apply Equiv.ext
  intro i
  refine Fin.cases rfl (fun j => ?_) i
  exact congrArg vertex (affLeaf_mul q r j)

lemma affPerm_inv (q : AffParam) : (affPerm q)⁻¹ = affPerm (invParam q) := by
  ext i
  rfl

lemma affPerm_inj : Function.Injective affPerm := by
  rintro ⟨q₁,q₂⟩ ⟨r₁,r₂⟩ h
  have hv (i : Leaf) : affLeaf (q₁,q₂) i = affLeaf (r₁,r₂) i :=
    vertex_injective (congrArg (fun p : Perm8 => p (vertex i)) h)
  have hv₀ : q₂ = r₂ := by
    simpa [affLeaf, Nat.mod_eq_of_lt q₂.isLt, Nat.mod_eq_of_lt r₂.isLt] using hv 0
  subst r₂
  have hh : ∀ (a c : Fin 3) (b : Fin 7),
      affLeaf (a,b) 1 = affLeaf (c,b) 1 → a = c := by decide
  exact Prod.ext (hh _ _ _ (hv 1)) rfl

def affGroup : Subgroup Perm8 where
  carrier := Set.range affPerm
  one_mem' := ⟨oneParam, affPerm_one⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨andThenParam b a, affPerm_mul b a⟩
  inv_mem' := by
    rintro _ ⟨a,rfl⟩
    exact ⟨invParam a, (affPerm_inv a).symm⟩

def affElement (a : AffParam) : affGroup := ⟨affPerm a, ⟨a,rfl⟩⟩

noncomputable def affEquiv : AffParam ≃ affGroup :=
  Equiv.ofBijective affElement ⟨fun _ _ h => affPerm_inj (congrArg Subtype.val h), by
    rintro ⟨_, a, rfl⟩
    exact ⟨a,rfl⟩⟩

noncomputable instance : Fintype affGroup := Fintype.ofEquiv AffParam affEquiv

@[simp] lemma affGroup_card : Fintype.card affGroup = 21 := by
  rw [← Fintype.card_congr affEquiv]
  decide

lemma affVal_zero_iff (q : AffParam) (i : Fin 8) : affVal q i = 0 ↔ i = 0 := by
  exact (affPerm q).injective.eq_iff' (affVal_zero q)

lemma affVal_nonzero_iff (q : AffParam) (i : Fin 8) : affVal q i ≠ 0 ↔ i ≠ 0 :=
  not_congr (affVal_zero_iff q i)

lemma aff_pair_transitive (e f : Leaf) (h : e ≠ f) :
    ∃ a : AffParam, (affLeaf a 0 = e ∧ affLeaf a 1 = f) ∨
        (affLeaf a 0 = f ∧ affLeaf a 1 = e) := by
  have hh : ∀ e f : Leaf, e ≠ f →
    ∃ a : AffParam, (affLeaf a 0 = e ∧ affLeaf a 1 = f) ∨
        (affLeaf a 0 = f ∧ affLeaf a 1 = e) := by decide
  exact hh e f h

variable {n : ℕ} {G : SimpleGraph (Fin n)}
lemma edgeIndex_injective : Function.Injective (edgeIndex (G := G)) := by
  intro e f h
  have hmod (a b : Fin n) : (a.val * n + b.val) % n = b.val := by
    rw [Nat.mul_comm a.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  have hs : (second e).val = (second f).val := by
    exact (hmod _ _).symm.trans ((congrArg (· % n) h).trans (hmod _ _))
  have hn : 0 < n := Nat.zero_lt_of_lt (second e).isLt
  have hf : (first e).val = (first f).val := by
    unfold edgeIndex at h
    rw [hs] at h
    exact Nat.eq_of_mul_eq_mul_right hn (Nat.add_right_cancel h)
  exact Subtype.ext (Prod.ext (Fin.ext hf) (Fin.ext hs))

noncomputable def singletonState (e : Edge G) : State G 1 := ⟨{e}, by simp⟩

noncomputable def pairState (e f : Edge G) (h : e ≠ f) : State G 2 :=
  ⟨{e, f}, by classical simp [h]⟩

lemma pairState_comm (e f : Edge G) (h : e ≠ f) :
    pairState e f h = pairState f e h.symm := by
  classical
  apply Subtype.ext
  ext g
  simp [pairState, or_comm]

noncomputable def signedPair (c : Coefficients G 2) (σ : Equiv.Perm (Fin n))
    (e f : Edge G) : ℤ := by
  classical
  exact if h : e = f then 0 else
    if edgeIndex e < edgeIndex f then -c (pairState e f h) σ else c (pairState e f h) σ

lemma signedPair_flip (c : Coefficients G 2) (σ : Equiv.Perm (Fin n))
    (e f : Edge G) : signedPair c σ e f = -signedPair c σ f e := by
  classical
  by_cases h : e = f
  · simp [signedPair, h]
  · have hIndices : edgeIndex e ≠ edgeIndex f := fun he => h (edgeIndex_injective he)
    rcases lt_or_gt_of_ne hIndices with hlt | hgt
    · simp [signedPair, h, Ne.symm h, hlt, not_lt_of_gt hlt, pairState_comm e f h]
    · simp [signedPair, h, Ne.symm h, hgt, not_lt_of_gt hgt, pairState_comm e f h]

lemma boundary_one (c : Coefficients G 2) (e : Edge G) (σ : Equiv.Perm (Fin n)) :
    boundary c (singletonState e) σ = ∑ f : Edge G, signedPair c σ e f := by
  classical
  unfold boundary
  apply Finset.sum_congr rfl
  intro f _
  by_cases he : e = f
  · subst f
    simp [singletonState, signedPair]
  · have hf : f ≠ e := Ne.symm he
    by_cases h : edgeIndex e < edgeIndex f
    · simp [singletonState, signedPair, he, hf, h, Finset.filter_singleton]
      congr 2
      exact congrArg Subtype.val (pairState_comm f e hf)
    · simp [singletonState, signedPair, he, hf, h, Finset.filter_singleton]
      congr 1
      exact pairState_comm f e hf

lemma boundary_zero (c : Coefficients G 1) (F : State G 0) (σ : Equiv.Perm (Fin n)) :
    boundary c F σ = ∑ e : Edge G, c (singletonState e) σ := by
  classical
  have h : F = ⟨∅, rfl⟩ := Subtype.ext (Finset.card_eq_zero.mp F.property)
  subst F
  simp [boundary, singletonState]

lemma boundary_boundary_two (c : Coefficients G 2) : boundary (boundary c) = 0 := by
  classical
  funext F σ
  rw [boundary_zero]
  simp only [boundary_one, Pi.zero_apply]
  have h : (∑ e : Edge G, ∑ f : Edge G, signedPair c σ e f) =
      - (∑ e : Edge G, ∑ f : Edge G, signedPair c σ e f) := by
    conv_lhs =>
      rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun e _ => signedPair_flip c σ e f))
  omega

lemma component_mono {F H : Finset (Edge G)} (h : F ⊆ H) {v w : Fin n}
    (hw : SameComponent F v w) : SameComponent H v w := by
  induction hw with
  | rel a b hab =>
      obtain ⟨e, he, hfirst, hsecond⟩ := hab
      exact Relation.EqvGen.rel _ _ ⟨e, h he, hfirst, hsecond⟩
  | refl a => exact Relation.EqvGen.refl a
  | symm a b _ ih => exact Relation.EqvGen.symm a b ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans a b c ih₁ ih₂

lemma boundary_isChain {i : ℕ} {c : Coefficients G (i + 1)} (hc : IsChain c) :
    IsChain (boundary c) := by
  classical
  intro F σ τ hτ
  unfold boundary
  apply Finset.sum_congr rfl
  intro e _
  split
  · rfl
  · rename_i he
    let H : State G (i + 1) :=
      ⟨insert e F.val, by rw [Finset.card_insert_of_notMem he, F.property]⟩
    exact congrArg (fun k : ℤ =>
      (-1 : ℤ) ^ (F.val.filter (fun f => edgeIndex f < edgeIndex e)).card * k)
      (hc H σ τ (fun v => component_mono (Finset.subset_insert e F.val) (hτ v)))


noncomputable def active (F : Finset (Edge star)) : Finset (Fin 8) :=
  F.biUnion (fun e => {first e, second e})

lemma active_single (i : Leaf) :
    active (singletonState (starEdge i)).val = {0, vertex i} := by
  simp [active, singletonState, starEdge, first, second]

lemma active_pair (i j : Leaf) (h : i ≠ j) :
    active (pairState (starEdge i) (starEdge j) (fun he => h (starEdge_injective he))).val =
        {0, vertex i, vertex j} := by
  ext v
  simp [active, pairState, starEdge, first, second]

lemma component_iff_active {F : Finset (Edge star)} {u v : Fin 8} :
    SameComponent F u v ↔ u = v ∨ u ∈ active F ∧ v ∈ active F := by
  constructor
  · intro h
    induction h with
    | rel x y h =>
        obtain ⟨e,he,rfl,rfl⟩ := h
        exact Or.inr ⟨Finset.mem_biUnion.mpr ⟨e,he,by simp⟩,
          Finset.mem_biUnion.mpr ⟨e,he,by simp⟩⟩
    | refl x => exact Or.inl rfl
    | symm x y _ ih => simpa [eq_comm, and_comm] using ih
    | trans x y z _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | h₁
        · exact ih₂
        rcases ih₂ with rfl | h₂
        · exact Or.inr h₁
        exact Or.inr ⟨h₁.1,h₂.2⟩
  · rintro (rfl | ⟨hu,hv⟩)
    · exact Relation.EqvGen.refl _
    have hzero (x : Fin 8) (hx : x ∈ active F) : SameComponent F 0 x := by
      obtain ⟨e,he,hx⟩ := Finset.mem_biUnion.mp hx
      rcases Finset.mem_insert.mp hx with hx | hx
      · exact (hx.trans (star_edge_first e)).symm ▸ Relation.EqvGen.refl 0
      · have heq : x = second e := Finset.mem_singleton.mp hx
        exact Relation.EqvGen.rel _ _ ⟨e,he,star_edge_first e,heq.symm⟩
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hzero u hu)) (hzero v hv)

def AgreeOutside (S : Finset (Fin 8)) (p q : Perm8) : Prop :=
    ∀ x ∉ S, p x = q x

def outsideSetoid (S : Finset (Fin 8)) : Setoid Perm8 where
  r := AgreeOutside S
  iseqv := ⟨fun _ _ _ => rfl, fun h _ hx => (h _ hx).symm,
    fun h₁ h₂ _ hx => (h₁ _ hx).trans (h₂ _ hx)⟩

abbrev Slot (S : Finset (Fin 8)) := Quotient (outsideSetoid S)

noncomputable instance (S : Finset (Fin 8)) : Fintype (Slot S) := Fintype.ofFinite _

def slot (S : Finset (Fin 8)) (p : Perm8) : Slot S := Quotient.mk _ p

noncomputable def slotRep {S : Finset (Fin 8)} (p : Slot S) : Perm8 := p.out

lemma slotRep_slot {S : Finset (Fin 8)} (p : Slot S) : slot S (slotRep p) = p :=
  Quotient.out_eq p

lemma slot_eq_iff (S : Finset (Fin 8)) {p q : Perm8} :
    slot S p = slot S q ↔ AgreeOutside S p q :=
  ⟨fun h => @Quotient.exact _ (outsideSetoid S) p q h,
    fun h => @Quotient.sound _ (outsideSetoid S) p q h⟩

lemma chain_agree {i : ℕ} {w : Coefficients star i} (hw : IsChain w) (F : State star i)
    {p q : Perm8} (h : AgreeOutside (active F.val) p q) : w F p = w F q := by
  let τ := p⁻¹ * q
  have ht (v : Fin 8) (hv : v ∉ active F.val) : τ v = v := by
    apply p.injective
    simpa [τ] using (h v hv).symm
  have hx (v : Fin 8) : SameComponent F.val v (τ v) := by
    rw [component_iff_active]
    by_cases hv : v ∈ active F.val
    · right
      refine ⟨hv, ?_⟩
      by_contra hnv
      have hh := τ.injective (ht (τ v) hnv)
      exact hnv (hh.symm ▸ hv)
    · exact Or.inl (ht v hv).symm
  simpa [τ] using (hw F p τ hx).symm

noncomputable def basis {i : ℕ} (F : State star i) (p : Perm8) : Coefficients star i :=
  fun H q => if H = F ∧ AgreeOutside (active F.val) p q then 1 else 0

lemma basis_chain {i : ℕ} (F : State star i) (p : Perm8) : IsChain (basis F p) := by
  intro H q τ hτ
  unfold basis
  by_cases h : H = F
  · subst H
    have he : AgreeOutside (active F.val) p (q * τ) ↔ AgreeOutside (active F.val) p q := by
      unfold AgreeOutside
      apply forall_congr'
      intro x
      apply imp_congr_right
      intro hx
      rcases component_iff_active.mp (hτ x) with hr | ha
      · simp [← hr]
      · exact (hx ha.1).elim
    simp [he]
  · simp [h]

lemma basis_agree {i : ℕ} (F : State star i) {p q : Perm8}
    (h : AgreeOutside (active F.val) p q) : basis F p = basis F q := by
  funext H t
  unfold basis
  have he : AgreeOutside (active F.val) p t ↔ AgreeOutside (active F.val) q t := by
    unfold AgreeOutside
    exact forall_congr' fun x => imp_congr_right fun hx => by rw [h x hx]
  rw [he]

noncomputable def chainGroup (i : ℕ) : AddSubgroup (Coefficients star i) where
  carrier := {w | IsChain w}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' := by
    intro w z hw hz F p q h
    change w F (p*q) + z F (p*q) = w F p + z F p
    rw [hw F p q h, hz F p q h]
  neg_mem' := by
    intro w hw F p q h
    change -w F (p*q) = -w F p
    rw [hw F p q h]

lemma chain_expansion {i : ℕ} {w : Coefficients star i} (hw : IsChain w) :
    w = ∑ F : State star i, ∑ p : Slot (active F.val),
        (w F (slotRep p)) • basis F (slotRep p) := by
  funext F σ
  simp only [Finset.sum_apply, zsmul_eq_mul]
  rw [Finset.sum_eq_single F]
  · rw [Finset.sum_eq_single (slot (active F.val) σ)]
    · have h := slot_eq_iff _ |>.mp (slotRep_slot (slot (active F.val) σ))
      simp [basis, h, chain_agree hw F h]
    · intro q _ h
      have hne : ¬ AgreeOutside (active F.val) (slotRep q) σ := by
        intro he
        apply h
        exact (slotRep_slot q).symm.trans ((slot_eq_iff _).mpr he)
      simp [basis, hne]
    · simp
  · intro H _ h
    simp [basis, Ne.symm h]
  · simp

noncomputable def boundaryHom {i : ℕ} : Coefficients star (i+1) →+ Coefficients star i where
  toFun := boundary
  map_zero' := by
    funext F p
    unfold boundary
    simp
  map_add' := by
    intro x y
    funext F p
    unfold boundary
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    split <;> simp [mul_add]

noncomputable def edgeBasis (i : Leaf) (p : Perm8) : Coefficients star 1 :=
  basis (singletonState (starEdge i)) p

noncomputable def faceBasis (i j : Leaf) (p : Perm8) : Coefficients star 2 :=
  if h : i ≠ j then
    (if i < j then 1 else -1 : ℤ) •
      basis (pairState (starEdge i) (starEdge j) (fun he => h (starEdge_injective he))) p
  else 0

lemma faceBasis_chain (i j : Leaf) (p : Perm8) :
    faceBasis i j p ∈ chainGroup 2 := by
  unfold faceBasis
  split
  · exact (chainGroup 2).zsmul_mem (basis_chain _ _) _
  · exact (chainGroup 2).zero_mem

lemma every_singleton (F : State star 1) :
    ∃ i : Leaf, F = singletonState (starEdge i) := by
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp F.property
  obtain ⟨i,rfl⟩ := starEdge_surjective e
  exact ⟨i, Subtype.ext he⟩

lemma every_pair (F : State star 2) :
    ∃ (i j : Leaf) (h : i ≠ j),
      F = pairState (starEdge i) (starEdge j) (fun he => h (starEdge_injective he)) := by
  obtain ⟨e,f,hef,hF⟩ := Finset.card_eq_two.mp F.property
  obtain ⟨i,rfl⟩ := starEdge_surjective e
  obtain ⟨j,rfl⟩ := starEdge_surjective f
  exact ⟨i,j,fun he => hef (congrArg starEdge he),Subtype.ext hF⟩

lemma edgeIndex_star (i : Leaf) : edgeIndex (starEdge i) = i.val + 1 := by
  simp [edgeIndex, starEdge, first, second, vertex]

lemma eq_one_of_outside {S : Finset (Fin 8)} {p q : Perm8}
    (h : AgreeOutside S p q) {x : Fin 8} (hx : x ∈ S) :
    p.symm (q x) ∈ S := by
  by_contra he
  have ht := h _ he
  have ht' : p.symm (q x) = x := q.injective (by simpa using ht.symm)
  exact he (ht'.symm ▸ hx)

noncomputable def stripe (i j : Leaf) (p : Perm8) : Coefficients star 1 :=
  edgeBasis i p + edgeBasis i (p * Equiv.swap 0 (vertex j)) +
    edgeBasis i (p * Equiv.swap (vertex i) (vertex j))

lemma singleton_inj {i j : Leaf} :
    singletonState (starEdge i) = singletonState (starEdge j) ↔ i = j := by
  constructor
  · intro h
    apply starEdge_injective
    simpa [singletonState] using congrArg Subtype.val h
  · rintro rfl
    rfl

lemma stripe_other {i j k : Leaf} (h : k ≠ i) (p q : Perm8) :
    stripe i j p (singletonState (starEdge k)) q = 0 := by
  simp [stripe, edgeBasis, basis, singleton_inj, h]

lemma stripe_at {i j : Leaf} (h : i ≠ j) (p q : Perm8) :
    stripe i j p (singletonState (starEdge i)) q =
      if AgreeOutside {0, vertex i, vertex j} p q then 1 else 0 := by
  let S : Finset (Fin 8) := {0, vertex i}
  let T : Finset (Fin 8) := {0, vertex i, vertex j}
  have hji : vertex j ≠ vertex i := fun he => h (vertex_injective he.symm)
  have hj : vertex j ∉ S := by simp [S, vertex_ne_zero, hji]
  have hstep (s : Fin 8) (hs : s ∈ T) :
      AgreeOutside S (p * Equiv.swap s (vertex j)) q ↔
        AgreeOutside T p q ∧ q (vertex j) = p s := by
    constructor
    · intro hp
      refine ⟨fun v hv => ?_, ?_⟩
      · have hvj : v ≠ vertex j := fun he => hv (he ▸ by simp [T])
        have hvs : v ≠ s := fun he => hv (he.symm ▸ hs)
        have hvS : v ∉ S := by
          simpa [S,T,not_or] using (show v ≠ 0 ∧ v ≠ vertex i from
            ⟨fun he => hv (he ▸ by simp [T]), fun he => hv (he ▸ by simp [T])⟩)
        simpa [Equiv.swap_apply_of_ne_of_ne hvs hvj] using hp v hvS
      · simpa using (hp (vertex j) hj).symm
    · rintro ⟨hp, he⟩ v hv
      by_cases hvj : v = vertex j
      · subst v
        simpa using he.symm
      · have hvs : v ≠ s := by
          rintro rfl
          simp [T] at hs
          rcases hs with h | h | h
          · exact hv (by simp [S,h])
          · exact hv (by simp [S,h])
          · exact hvj h
        have hvT : v ∉ T := by
          simp [S,T,not_or] at hv ⊢
          exact ⟨hv.1,hv.2,hvj⟩
        simpa [Equiv.swap_apply_of_ne_of_ne hvs hvj] using hp v hvT
  have h00 := hstep 0 (by simp [T])
  have hii := hstep (vertex i) (by simp [T])
  have hjj : AgreeOutside S p q ↔ AgreeOutside T p q ∧ q (vertex j) = p (vertex j) := by
    simpa only [Equiv.swap_self, show Equiv.refl (Fin 8) = (1 : Perm8) from rfl, mul_one]
      using hstep (vertex j) (by simp [T])
  simp only [stripe, edgeBasis, Pi.add_apply, basis, active_single, true_and]
  change ((_ + _ + _ : ℤ) = if AgreeOutside T p q then 1 else 0)
  rw [hjj, h00, hii]
  by_cases hp : AgreeOutside T p q
  · have hk := eq_one_of_outside hp (x := vertex j) (by simp [T])
    have he : q (vertex j) = p 0 ∨ q (vertex j) = p (vertex i) ∨
        q (vertex j) = p (vertex j) := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with hk | hk | hk
      · exact Or.inl (by simpa using congrArg p hk)
      · exact Or.inr (Or.inl (by simpa using congrArg p hk))
      · exact Or.inr (Or.inr (by simpa using congrArg p hk))
    have ha : p 0 ≠ p (vertex i) := fun he => vertex_ne_zero i (p.injective he).symm
    have hb : p 0 ≠ p (vertex j) := fun he => vertex_ne_zero j (p.injective he).symm
    have hc : p (vertex i) ≠ p (vertex j) := fun he => hji (p.injective he).symm
    rcases he with h0 | hi | hj'
    · simp [hp,h0,ha,hb]
    · simp [hp,hi,Ne.symm ha,hc]
    · simp [hp,hj',Ne.symm hb,Ne.symm hc]
  · simp [hp]

lemma pairState_contains (a b : Edge star) (h : a ≠ b) (e : Edge star) :
    e ∈ (pairState a b h).val ↔ e = a ∨ e = b := by
  simp [pairState]

lemma boundary_basis_at {i j k : Leaf} (h : i ≠ j) (p q : Perm8) :
    boundary (basis (pairState (starEdge i) (starEdge j) (fun he => h (starEdge_injective he))) p)
      (singletonState (starEdge k)) q =
      (if i < j then 1 else -1 : ℤ) *
        (stripe j i p (singletonState (starEdge k)) q - stripe i j p (singletonState (starEdge k)) q) := by
  let e := starEdge i
  let f := starEdge j
  have hef : e ≠ f := fun he => h (starEdge_injective he)
  let F := pairState e f hef
  have help (a b : Edge star) (hab : a ≠ b) (heq : pairState a b hab = F) :
      (a = e ∨ a = f) ∧ (b = e ∨ b = f) := by
    constructor
    · apply (pairState_contains e f hef a).mp
      change _ ∈ F.val
      rw [← heq]
      exact (pairState_contains a b hab a).mpr (Or.inl rfl)
    · apply (pairState_contains e f hef b).mp
      change _ ∈ F.val
      rw [← heq]
      exact (pairState_contains a b hab b).mpr (Or.inr rfl)
  have hI : edgeIndex e < edgeIndex f ↔ i < j := by
    change edgeIndex (starEdge i) < edgeIndex (starEdge j) ↔ _
    rw [edgeIndex_star, edgeIndex_star, Nat.add_lt_add_iff_right]
    rfl
  have hJ : edgeIndex f < edgeIndex e ↔ j < i := by
    change edgeIndex (starEdge j) < edgeIndex (starEdge i) ↔ _
    rw [edgeIndex_star, edgeIndex_star, Nat.add_lt_add_iff_right]
    rfl
  have hActive : active F.val = {0, vertex i, vertex j} := active_pair i j h
  have hActive' : active (pairState e f hef).val = {0, vertex i, vertex j} := hActive
  change boundary (basis F p) (singletonState (starEdge k)) q = _
  rw [boundary_one]
  by_cases hi : k = i
  · subst k
    rw [Finset.sum_eq_single f, stripe_other h, stripe_at h]
    · change signedPair (basis F p) q e f = _
      by_cases hl : i < j <;> by_cases ha : AgreeOutside {0, vertex i, vertex j} p q <;>
        simp [signedPair, hef, F, basis, hActive', hI, hl, ha]
    · intro b _ hb
      by_cases he : e = b
      · simp [signedPair, e, he]
      · have hh : pairState e b he ≠ F := fun heq =>
          (help e b he heq).2.elim (fun he' => he he'.symm) hb
        change signedPair (basis F p) q e b = _
        by_cases hidx : edgeIndex e < edgeIndex b <;> simp [signedPair, he, hidx, basis, hh]
    · simp
  · by_cases hj : k = j
    · subst k
      rw [Finset.sum_eq_single e, stripe_other hi, stripe_at (Ne.symm h)]
      · change signedPair (basis F p) q f e = _
        have hF : pairState f e (Ne.symm hef) = F := pairState_comm _ _ _
        have hSwap : ({0, vertex j, vertex i} : Finset (Fin 8)) = {0, vertex i, vertex j} := by
          ext x
          simp [or_comm]
        rw [hSwap]
        rcases lt_or_gt_of_ne h with hl | hl
        · by_cases ha : AgreeOutside {0, vertex i, vertex j} p q <;>
            simp [signedPair, Ne.symm hef, hJ, hF, basis, hActive, hl, not_lt_of_gt hl, ha]
        · by_cases ha : AgreeOutside {0, vertex i, vertex j} p q <;>
            simp [signedPair, Ne.symm hef, hJ, hF, basis, hActive, hl, not_lt_of_gt hl, ha]
      · intro b _ hb
        by_cases he : f = b
        · simp [signedPair, f, he]
        · have hh : pairState f b he ≠ F := fun heq =>
            (help f b he heq).2.elim hb (fun he' => he he'.symm)
          change signedPair (basis F p) q f b = _
          by_cases hidx : edgeIndex f < edgeIndex b <;> simp [signedPair, he, hidx, basis, hh]
      · simp
    · rw [stripe_other hi, stripe_other hj]
      simp only [sub_self, mul_zero]
      apply Finset.sum_eq_zero
      intro b _
      by_cases he : starEdge k = b
      · simp [signedPair, he]
      · have hh : pairState (starEdge k) b he ≠ F := fun heq =>
          (help _ _ he heq).1.elim (fun he' => hi (starEdge_injective he'))
            (fun he' => hj (starEdge_injective he'))
        by_cases hidx : edgeIndex (starEdge k) < edgeIndex b <;>
          simp [signedPair, he, hidx, basis, hh]

lemma boundary_basis {i j : Leaf} (h : i ≠ j) (p : Perm8) :
    boundary (basis (pairState (starEdge i) (starEdge j) (fun he => h (starEdge_injective he))) p) =
      (if i < j then 1 else -1 : ℤ) • (stripe j i p - stripe i j p) := by
  funext F q
  obtain ⟨k,rfl⟩ := every_singleton F
  exact boundary_basis_at h p q

lemma boundary_faceBasis {i j : Leaf} (h : i ≠ j) (p : Perm8) :
    boundaryHom (faceBasis i j p) = stripe j i p - stripe i j p := by
  unfold faceBasis
  rw [dif_pos h, map_zsmul]
  change _ • boundary _ = _
  rw [boundary_basis h]
  by_cases hl : i < j <;> simp [hl]

lemma aff_zero (r : affGroup) : r.val 0 = 0 := by
  obtain ⟨p,h⟩ := r.property
  rw [← h]
  rfl

lemma aff_ne_zero (r : affGroup) {i : Fin 8} (h : i ≠ 0) : r.val i ≠ 0 := by
  intro hi
  apply h
  exact r.val.injective (hi.trans (aff_zero r).symm)

def moveLeaf (r : affGroup) (i : Leaf) : Leaf :=
  (r.val (vertex i)).pred (aff_ne_zero r (vertex_ne_zero i))

@[simp] lemma vertex_moveLeaf (r : affGroup) (i : Leaf) :
    vertex (moveLeaf r i) = r.val (vertex i) := by
  exact Fin.succ_pred _ _

lemma moveLeaf_mul (r s : affGroup) (i : Leaf) :
    moveLeaf (r*s) i = moveLeaf r (moveLeaf s i) := by
  apply vertex_injective
  simp

@[simp] lemma moveLeaf_aff (r : AffParam) (i : Leaf) :
    moveLeaf (affElement r) i = affLeaf r i := by
  apply vertex_injective
  rw [vertex_moveLeaf]
  rfl

lemma moveLeaf_inj (r : affGroup) : Function.Injective (moveLeaf r) := by
  intro i j h
  apply vertex_injective
  apply r.val.injective
  simpa using congrArg vertex h

def movePerm (l r : affGroup) (p : Perm8) : Perm8 := l.val * p * r.val⁻¹

lemma movePerm_mul (l r l' r' : affGroup) (p : Perm8) :
    movePerm l r (movePerm l' r' p) = movePerm (l*l') (r*r') p := by
  simp [movePerm, mul_assoc]

lemma swap_natural (g : Perm8) (a b : Fin 8) :
    g * Equiv.swap a b = Equiv.swap (g a) (g b) * g := by
  apply Equiv.ext
  intro x
  by_cases h₁ : x = a
  · subst x
    simp
  · by_cases h₂ : x = b
    · subst x
      simp
    · have ha : g x ≠ g a := fun h => h₁ (g.injective h)
      have hb : g x ≠ g b := fun h => h₂ (g.injective h)
      simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂, Equiv.swap_apply_of_ne_of_ne ha hb]

lemma movePerm_swap (l r : affGroup) (p : Perm8) (a b : Fin 8) :
    movePerm l r (p * Equiv.swap a b) =
      movePerm l r p * Equiv.swap (r.val a) (r.val b) := by
  unfold movePerm
  have hs := congrArg (fun q : Perm8 => r.val⁻¹ * q * r.val⁻¹) (swap_natural r.val a b)
  simp [mul_assoc] at hs
  simp [mul_assoc, hs]

lemma agreeMove (i : Leaf) {p q : Perm8} (h : AgreeOutside {0, vertex i} p q)
    (l r : affGroup) :
    AgreeOutside {0, vertex (moveLeaf r i)} (movePerm l r p) (movePerm l r q) := by
  intro x hx
  change l.val (p (r.val⁻¹ x)) = l.val (q (r.val⁻¹ x))
  apply congrArg l.val
  apply h
  intro hIn
  rcases Finset.mem_insert.mp hIn with he | he
  · apply hx
    have hx' := congrArg r.val he
    simp [aff_zero] at hx'
    simp [hx']
  · apply hx
    have hx' := congrArg r.val (Finset.mem_singleton.mp he)
    simp at hx'
    simp [hx']

noncomputable def orbitEdge (i : Leaf) (p : Perm8) : Coefficients star 1 :=
  ∑ l : affGroup, ∑ r : affGroup, edgeBasis (moveLeaf r i) (movePerm l r p)

noncomputable def orbitFace (i j : Leaf) (p : Perm8) : Coefficients star 2 :=
  ∑ l : affGroup, ∑ r : affGroup, faceBasis (moveLeaf r i) (moveLeaf r j) (movePerm l r p)

noncomputable def orbitStripe (i j : Leaf) (p : Perm8) : Coefficients star 1 :=
  orbitEdge i p + orbitEdge i (p * Equiv.swap 0 (vertex j)) +
    orbitEdge i (p * Equiv.swap (vertex i) (vertex j))

lemma orbitFace_chain (i j : Leaf) (p : Perm8) : orbitFace i j p ∈ chainGroup 2 := by
  classical
  exact (chainGroup 2).sum_mem (fun l _ =>
    (chainGroup 2).sum_mem (fun r _ => faceBasis_chain _ _ _))

lemma orbitStripe_sum (i j : Leaf) (p : Perm8) :
    orbitStripe i j p =
      ∑ l : affGroup, ∑ r : affGroup, stripe (moveLeaf r i) (moveLeaf r j) (movePerm l r p) := by
  simp only [orbitStripe, stripe, orbitEdge, Finset.sum_add_distrib, movePerm_swap,
    aff_zero, vertex_moveLeaf]

lemma orbitFace_boundary {i j : Leaf} (h : i ≠ j) (p : Perm8) :
    boundaryHom (orbitFace i j p) = orbitStripe j i p - orbitStripe i j p := by
  simp only [orbitFace, map_sum, boundary_faceBasis (fun he => h (moveLeaf_inj _ he)),
    Finset.sum_sub_distrib, orbitStripe_sum]

lemma orbitEdge_move (l r : affGroup) (i : Leaf) (p : Perm8) :
    orbitEdge (moveLeaf r i) (movePerm l r p) = orbitEdge i p := by
  simp only [orbitEdge, movePerm_mul, ← moveLeaf_mul]
  calc
    _ = ∑ a : affGroup, ∑ b : affGroup, edgeBasis (moveLeaf b i) (movePerm (a*l) b p) := by
      apply Finset.sum_congr rfl
      intro a _
      exact Equiv.sum_comp (Equiv.mulRight r)
        (fun b : affGroup => edgeBasis (moveLeaf b i) (movePerm (a*l) b p))
    _ = _ := Equiv.sum_comp (Equiv.mulRight l)
        (fun a : affGroup => ∑ b : affGroup, edgeBasis (moveLeaf b i) (movePerm a b p))

lemma orbitEdge_agree (i : Leaf) {p q : Perm8}
    (h : AgreeOutside {0, vertex i} p q) : orbitEdge i p = orbitEdge i q := by
  unfold orbitEdge
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro r _
  apply basis_agree
  rw [active_single]
  exact agreeMove i h l r

def residue (i : Fin 8) : Leaf := ⟨(i.val - 1) % 7, Nat.mod_lt _ (by decide)⟩

def normShift (x : Fin 8) (a : Fin 3) : Leaf := -affLeaf (a,0) (residue x)

def normParam (x y : Fin 8) : AffParam :=
  let a : Fin 3 :=
    if affVal (0,normShift x 0) y ∈ ({2,4} : Finset (Fin 8)) then 0
    else if affVal (1,normShift x 1) y ∈ ({2,4} : Finset (Fin 8)) then 1
    else 2
  (a,normShift x a)

lemma normParam_first_second (x y : Fin 8) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    affVal (normParam x y) x = 1 ∧ affVal (normParam x y) y ∈ ({2,4} : Finset (Fin 8)) := by
  have h : ∀ x y : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
      affVal (normParam x y) x = 1 ∧ affVal (normParam x y) y ∈ ({2,4} : Finset (Fin 8)) := by
    decide
  exact h x y hx hy hxy

def normDigit (x y z : Fin 8) : Fin 8 := affVal (normParam x y) z

def nonzeroDigits (t : List (Fin 8)) : List (Fin 8) := t.filter (· != 0)

def normTail (t : List (Fin 8)) : List (Fin 8) :=
  match nonzeroDigits t with
  | x :: y :: _ => t.map (normDigit x y)
  | _ => t

def digitsCode (t : List (Fin 8)) : ℕ := t.foldl (fun k x => k * 8 + x.val) 0

lemma nonzeroDigits_map (q : AffParam) (t : List (Fin 8)) :
    nonzeroDigits (t.map (affVal q)) = (nonzeroDigits t).map (affVal q) := by
  induction t with
  | nil => rfl
  | cons x t ih =>
      by_cases hx : x = 0
      · subst x
        simpa [nonzeroDigits] using ih
      · have hq := (affVal_nonzero_iff q x).2 hx
        simpa [nonzeroDigits, hx, hq] using congrArg (List.cons (affVal q x)) ih

lemma nonzeroDigits_head {t : List (Fin 8)} {x y : Fin 8} {r : List (Fin 8)}
    (h : nonzeroDigits t = x :: y :: r) :
    x ≠ 0 ∧ y ≠ 0 := by
  have hx : x ∈ nonzeroDigits t := by simp [h]
  have hy : y ∈ nonzeroDigits t := by simp [h]
  exact ⟨by simpa [nonzeroDigits] using (List.mem_filter.mp hx).2,
    by simpa [nonzeroDigits] using (List.mem_filter.mp hy).2⟩

lemma normDigit_0_0 : ∀ x y z : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
    normDigit (affVal (0,0) x) (affVal (0,0) y) (affVal (0,0) z) = normDigit x y z := by decide

lemma normDigit_0_1 : ∀ x y z : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
    normDigit (affVal (0,1) x) (affVal (0,1) y) (affVal (0,1) z) = normDigit x y z := by decide

lemma normDigit_0_2 : ∀ x y z : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
    normDigit (affVal (0,2) x) (affVal (0,2) y) (affVal (0,2) z) = normDigit x y z := by decide

lemma normDigit_0_3 : ∀ x y z : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
    normDigit (affVal (0,3) x) (affVal (0,3) y) (affVal (0,3) z) = normDigit x y z := by decide

lemma normDigit_0_4 : ∀ x y z : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
    normDigit (affVal (0,4) x) (affVal (0,4) y) (affVal (0,4) z) = normDigit x y z := by decide

lemma normDigit_0_5 : ∀ x y z : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
    normDigit (affVal (0,5) x) (affVal (0,5) y) (affVal (0,5) z) = normDigit x y z := by decide

lemma normDigit_0_6 : ∀ x y z : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
    normDigit (affVal (0,6) x) (affVal (0,6) y) (affVal (0,6) z) = normDigit x y z := by decide

lemma normDigit_1_0 : ∀ x y z : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
    normDigit (affVal (1,0) x) (affVal (1,0) y) (affVal (1,0) z) = normDigit x y z := by decide

lemma normDigit_1_1 : ∀ x y z : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
    normDigit (affVal (1,1) x) (affVal (1,1) y) (affVal (1,1) z) = normDigit x y z := by decide

lemma normDigit_1_2 : ∀ x y z : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
    normDigit (affVal (1,2) x) (affVal (1,2) y) (affVal (1,2) z) = normDigit x y z := by decide

lemma normDigit_1_3 : ∀ x y z : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
    normDigit (affVal (1,3) x) (affVal (1,3) y) (affVal (1,3) z) = normDigit x y z := by decide

lemma normDigit_1_4 : ∀ x y z : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
    normDigit (affVal (1,4) x) (affVal (1,4) y) (affVal (1,4) z) = normDigit x y z := by decide

lemma normDigit_1_5 : ∀ x y z : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
    normDigit (affVal (1,5) x) (affVal (1,5) y) (affVal (1,5) z) = normDigit x y z := by decide

lemma normDigit_1_6 : ∀ x y z : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
    normDigit (affVal (1,6) x) (affVal (1,6) y) (affVal (1,6) z) = normDigit x y z := by decide

lemma normDigit_2_0 : ∀ x y z : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
    normDigit (affVal (2,0) x) (affVal (2,0) y) (affVal (2,0) z) = normDigit x y z := by decide

lemma normDigit_2_1 : ∀ x y z : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
    normDigit (affVal (2,1) x) (affVal (2,1) y) (affVal (2,1) z) = normDigit x y z := by decide

lemma normDigit_2_2 : ∀ x y z : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
    normDigit (affVal (2,2) x) (affVal (2,2) y) (affVal (2,2) z) = normDigit x y z := by decide

lemma normDigit_2_3 : ∀ x y z : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
    normDigit (affVal (2,3) x) (affVal (2,3) y) (affVal (2,3) z) = normDigit x y z := by decide

lemma normDigit_2_4 : ∀ x y z : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
    normDigit (affVal (2,4) x) (affVal (2,4) y) (affVal (2,4) z) = normDigit x y z := by decide

lemma normDigit_2_5 : ∀ x y z : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
    normDigit (affVal (2,5) x) (affVal (2,5) y) (affVal (2,5) z) = normDigit x y z := by decide

lemma normDigit_2_6 : ∀ x y z : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
    normDigit (affVal (2,6) x) (affVal (2,6) y) (affVal (2,6) z) = normDigit x y z := by decide

lemma normDigit_aff (q : AffParam) (x y z : Fin 8) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ≠ y) :
    normDigit (affVal q x) (affVal q y) (affVal q z) = normDigit x y z := by
  rcases q with ⟨a,b⟩
  fin_cases a <;> fin_cases b
  · exact normDigit_0_0 x y z hx hy hxy
  · exact normDigit_0_1 x y z hx hy hxy
  · exact normDigit_0_2 x y z hx hy hxy
  · exact normDigit_0_3 x y z hx hy hxy
  · exact normDigit_0_4 x y z hx hy hxy
  · exact normDigit_0_5 x y z hx hy hxy
  · exact normDigit_0_6 x y z hx hy hxy
  · exact normDigit_1_0 x y z hx hy hxy
  · exact normDigit_1_1 x y z hx hy hxy
  · exact normDigit_1_2 x y z hx hy hxy
  · exact normDigit_1_3 x y z hx hy hxy
  · exact normDigit_1_4 x y z hx hy hxy
  · exact normDigit_1_5 x y z hx hy hxy
  · exact normDigit_1_6 x y z hx hy hxy
  · exact normDigit_2_0 x y z hx hy hxy
  · exact normDigit_2_1 x y z hx hy hxy
  · exact normDigit_2_2 x y z hx hy hxy
  · exact normDigit_2_3 x y z hx hy hxy
  · exact normDigit_2_4 x y z hx hy hxy
  · exact normDigit_2_5 x y z hx hy hxy
  · exact normDigit_2_6 x y z hx hy hxy

lemma normTail_aff (q : AffParam) (t : List (Fin 8)) (ht : t.Nodup)
    (hlen : 2 ≤ (nonzeroDigits t).length) :
    normTail (t.map (affVal q)) = normTail t := by
  cases h : nonzeroDigits t with
  | nil => simp [h] at hlen
  | cons x r =>
      cases r with
      | nil => simp [h] at hlen
      | cons y r =>
          obtain ⟨hx,hy⟩ := nonzeroDigits_head h
          have hnd : (x :: y :: r).Nodup := h ▸ (ht.filter _)
          have hxy : x ≠ y := fun hxy => (List.nodup_cons.mp hnd).1 (by simp [hxy])
          unfold normTail
          rw [nonzeroDigits_map, h]
          simp only [List.map_cons, List.map_map]
          apply List.map_congr_left
          intro z _
          exact normDigit_aff q x y z hx hy hxy

lemma nonzeroDigits_length (t : List (Fin 8)) (h : t.Nodup) :
    t.length ≤ (nonzeroDigits t).length + 1 := by
  induction t with
  | nil => simp
  | cons x t ih =>
      obtain ⟨hxt,hnd⟩ := List.nodup_cons.mp h
      by_cases hx : x = 0
      · subst x
        have he : nonzeroDigits t = t := List.filter_eq_self.mpr fun x hx =>
          bne_iff_ne.mpr (fun hh => hxt (hh ▸ hx))
        simp [nonzeroDigits, show List.filter (· != (0 : Fin 8)) t = t from he]
      · simpa [nonzeroDigits, hx] using Nat.succ_le_succ (ih hnd)

lemma normTail_head (t : List (Fin 8)) (ht : t.Nodup) (hlen : 2 ≤ (nonzeroDigits t).length) :
    ∃ y r, y ∈ ({2,4} : Finset (Fin 8)) ∧
      nonzeroDigits (normTail t) = 1 :: y :: r ∧
      (normTail t).Nodup ∧ (normTail t).length = t.length := by
  cases h : nonzeroDigits t with
  | nil => simp [h] at hlen
  | cons x r =>
    cases r with
    | nil => simp [h] at hlen
    | cons y r =>
      obtain ⟨hx,hy⟩ := nonzeroDigits_head h
      have hnd : (x :: y :: r).Nodup := h ▸ (ht.filter _)
      have hxy : x ≠ y := fun hxy => (List.nodup_cons.mp hnd).1 (by simp [hxy])
      obtain ⟨h₁,h₂⟩ := normParam_first_second x y hx hy hxy
      refine ⟨normDigit x y y,r.map (normDigit x y),h₂, ?_, ?_, ?_⟩
      · simp only [normTail,h]
        change nonzeroDigits (List.map (affVal (normParam x y)) t) =
          1 :: affVal (normParam x y) y :: List.map (affVal (normParam x y)) r
        rw [nonzeroDigits_map,h]
        simp only [List.map_cons,h₁]
      · simp only [normTail,h]
        exact ht.map (affPerm (normParam x y)).injective
      · simp [normTail,h]

def weightCode (code : ℕ) : Bool :=
  let bucket := code / 64
  let flags : ℕ := if bucket < 646 then
      if bucket < 99 then
        if bucket < 86 then
          if bucket < 84 then
            if bucket = 83 then 4616190167810572288 else 0
          else
            if bucket < 85 then
              if bucket = 84 then 2341942177124319232 else 0
            else
              if bucket = 85 then 5805140744314290176 else 0
        else
          if bucket < 87 then
            if bucket = 86 then 1729523718100615168 else 0
          else
            if bucket < 98 then
              if bucket = 87 then 11338438783533056 else 0
            else
              if bucket = 98 then 38280600053874688 else 0
      else
        if bucket < 103 then
          if bucket < 101 then
            if bucket = 99 then 2631298451039584256 else 0
          else
            if bucket < 102 then
              if bucket = 101 then 288230378299195392 else 0
            else
              if bucket = 102 then 576469548472467456 else 0
        else
          if bucket < 644 then
            if bucket < 643 then
              if bucket = 103 then 10207866489667584 else 0
            else
              if bucket = 643 then 5809644343941660672 else 0
          else
            if bucket < 645 then
              if bucket = 644 then 614882090382524416 else 0
            else
              if bucket = 645 then 576461063688552448 else 0
    else
      if bucket < 679 then
        if bucket < 671 then
          if bucket < 647 then
            if bucket = 646 then 3458782690659008512 else 0
          else
            if bucket < 669 then
              if bucket = 647 then 70369817919488 else 0
            else
              if bucket = 669 then 80 else 0
        else
          if bucket < 675 then
            if bucket = 671 then 281474976710656 else 0
          else
            if bucket < 677 then
              if bucket = 675 then 128 else 0
            else
              if bucket = 677 then 281474976710784 else 0
      else
        if bucket < 693 then
          if bucket < 683 then
            if bucket = 679 then 1099511627776 else 0
          else
            if bucket < 687 then
              if bucket = 683 then 192 else 0
            else
              if bucket = 687 then 281474976710656 else 0
        else
          if bucket < 770 then
            if bucket < 701 then
              if bucket = 693 then 72057594037927952 else 0
            else
              if bucket = 701 then 281474993487872 else 0
          else
            if bucket < 771 then
              if bucket = 770 then 4620904323914661888 else 0
            else
              if bucket = 771 then 4908993962586406912 else 0
  flags.testBit (code % 64)

def afterTwo (x : Fin 6) : Fin 8 := ⟨x.val+2, by omega⟩

def standardEdgeTail (p : Fin 8 → Fin 8) : List (Fin 8) :=
  (List.finRange 6).map (fun x => p (afterTwo x))

def keyAt (a : Fin 3) (i : Leaf) (p : Fin 8 → Fin 8) : ℕ :=
  digitsCode (normTail (standardEdgeTail (p ∘ affVal (a,i))))

def weightKey (i : Leaf) (p : Fin 8 → Fin 8) : ℕ :=
  min (keyAt 0 i p) (min (keyAt 1 i p) (keyAt 2 i p))

def rawWeight (i : Leaf) (p : Fin 8 → Fin 8) : Bool := weightCode (weightKey i p)

def weight (i : Leaf) (p : Perm8) : ZMod 2 := if rawWeight i p then 1 else 0

lemma keyAt_congr (a : Fin 3) {i : Leaf} {p q : Fin 8 → Fin 8}
    (h : ∀ x ∉ ({0,vertex i} : Finset (Fin 8)), p x = q x) :
    keyAt a i p = keyAt a i q := by
  unfold keyAt standardEdgeTail
  congr 2
  apply List.map_congr_left
  intro x _
  apply h
  have h₀ : afterTwo x ≠ (0 : Fin 8) := by intro he; have := congrArg Fin.val he; simp [afterTwo] at this
  have h₁ : afterTwo x ≠ vertex 0 := by intro he; have := congrArg Fin.val he; simp [afterTwo,vertex] at this
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨(affVal_nonzero_iff (a,i) _).2 h₀, fun he => h₁ ((affPerm (a,i)).injective ?_)⟩
  have hh : affLeaf (a,i) 0 = i := by simp [affLeaf,Nat.mod_eq_of_lt i.isLt]
  simpa only [affPerm_apply,affVal_vertex,hh] using he

lemma rawWeight_congr {i : Leaf} {p q : Fin 8 → Fin 8}
    (h : ∀ x ∉ ({0,vertex i} : Finset (Fin 8)), p x = q x) :
    rawWeight i p = rawWeight i q := by
  simp [rawWeight,weightKey,keyAt_congr _ h]

lemma weight_agree {i : Leaf} {p q : Perm8} (h : AgreeOutside {0,vertex i} p q) :
    weight i p = weight i q := by simp [weight,rawWeight_congr h]

lemma keyAt_aff_left (l : AffParam) (a : Fin 3) (i : Leaf) (p : Perm8) :
    keyAt a i (affPerm l * p : Perm8) = keyAt a i p := by
  let t := standardEdgeTail (p ∘ affVal (a,i))
  have hl : t.length = 6 := by simp [t,standardEdgeTail]
  have ht : t.Nodup := by
    apply List.Nodup.map
    · intro x y h
      change p ((affPerm (a,i)) (afterTwo x)) = p ((affPerm (a,i)) (afterTwo y)) at h
      have h := (affPerm (a,i)).injective (p.injective h)
      apply Fin.ext
      have := congrArg Fin.val h
      simp [afterTwo] at this
      exact this
    · exact List.nodup_finRange _
  unfold keyAt
  have hmap : standardEdgeTail ((⇑(affPerm l * p : Perm8)) ∘ affVal (a,i)) = t.map (affVal l) := by
    simp only [standardEdgeTail,t,List.map_map]
    rfl
  rw [hmap]
  change digitsCode (normTail (t.map (affVal l))) = digitsCode (normTail t)
  rw [normTail_aff l t ht]
  have hlen := nonzeroDigits_length t ht
  omega

lemma weight_aff_left (l : AffParam) (i : Leaf) (p : Perm8) :
    weight i (affPerm l * p) = weight i p := by
  simp only [weight,rawWeight,weightKey,keyAt_aff_left]
  rfl

lemma keyAt_aff_right (r : AffParam) (a : Fin 3) (i : Leaf) (p : Perm8) :
    keyAt (r.1+a) (affLeaf r i) (p * (affPerm r)⁻¹ : Perm8) = keyAt a i p := by
  have h : affPerm (r.1+a,affLeaf r i) = affPerm r * affPerm (a,i) := by
    simpa only [andThenParam, show (affLeaf r (a,i).2) = affLeaf r i from rfl] using
      affPerm_mul (a,i) r
  unfold keyAt
  congr 1
  congr 1
  apply congrArg standardEdgeTail
  exact congrArg (fun z : Perm8 => fun x => z x) (by rw [h]; group :
    (p * (affPerm r)⁻¹) * affPerm (r.1+a,affLeaf r i) = p * affPerm (a,i))

lemma weightKey_le (a : Fin 3) (i : Leaf) (p : Fin 8 → Fin 8) :
    weightKey i p ≤ keyAt a i p := by
  fin_cases a
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

lemma le_weightKey (n : ℕ) (i : Leaf) (p : Fin 8 → Fin 8)
    (h : ∀ a : Fin 3, n ≤ keyAt a i p) : n ≤ weightKey i p := by
  exact le_min (h 0) (le_min (h 1) (h 2))

lemma weight_aff_right (r : AffParam) (i : Leaf) (p : Perm8) :
    weight (affLeaf r i) (p * (affPerm r)⁻¹) = weight i p := by
  have hkey : weightKey (affLeaf r i) (p * (affPerm r)⁻¹ : Perm8) = weightKey i p := by
    apply le_antisymm
    · apply le_weightKey
      intro a
      rw [← keyAt_aff_right r a i p]
      exact weightKey_le _ _ _
    · apply le_weightKey
      intro a
      rw [show a = r.1 + (a-r.1) by abel, keyAt_aff_right]
      exact weightKey_le _ _ _
  simp only [weight,rawWeight,hkey]
  rfl

lemma weight_move (l r : affGroup) (i : Leaf) (p : Perm8) :
    weight (moveLeaf r i) (movePerm l r p) = weight i p := by
  have hl : ∃ a : AffParam, l = affElement a := by
    obtain ⟨a,ha⟩ := l.property
    exact ⟨a,Subtype.ext ha.symm⟩
  have hr : ∃ a : AffParam, r = affElement a := by
    obtain ⟨a,ha⟩ := r.property
    exact ⟨a,Subtype.ext ha.symm⟩
  obtain ⟨a,rfl⟩ := hl
  obtain ⟨b,rfl⟩ := hr
  rw [moveLeaf_aff]
  change weight (affLeaf b i) (affPerm a * p * (affPerm b)⁻¹) = _
  rw [mul_assoc,weight_aff_left,weight_aff_right]

noncomputable def pairing : Coefficients star 1 →+ ZMod 2 where
  toFun c := ∑ i : Leaf, ∑ p : Slot ({0,vertex i} : Finset (Fin 8)),
    weight i (slotRep p) * (c (singletonState (starEdge i)) (slotRep p) : ZMod 2)
  map_zero' := by simp
  map_add' := by intros; simp [Int.cast_add,mul_add,Finset.sum_add_distrib]

lemma pairing_edgeBasis (i : Leaf) (q : Perm8) : pairing (edgeBasis i q) = weight i q := by
  change (∑ k : Leaf, ∑ p : Slot ({0,vertex k} : Finset (Fin 8)),
    weight k (slotRep p) * (edgeBasis i q (singletonState (starEdge k)) (slotRep p) : ZMod 2)) = _
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single (slot {0,vertex i} q)]
    · have h := (slot_eq_iff _).mp (slotRep_slot (slot {0, vertex i} q))
      have h' : AgreeOutside {0, vertex i} q (slotRep (slot {0, vertex i} q)) :=
        fun j hj => (h j hj).symm
      simp [edgeBasis,basis,active_single,h',weight_agree h]
    · intro p _ hp
      have hn : ¬ AgreeOutside {0,vertex i} q (slotRep p) := by
        intro hh
        exact hp ((slotRep_slot p).symm.trans ((slot_eq_iff _).mpr (fun x hx => (hh x hx).symm)))
      simp [edgeBasis,basis,active_single,hn]
    · simp
  · intro k _ hk
    simp [edgeBasis,basis,singleton_inj,hk]
  · simp

lemma pairing_orbitEdge (i : Leaf) (p : Perm8) : pairing (orbitEdge i p) = weight i p := by
  simp only [orbitEdge, map_sum, pairing_edgeBasis, weight_move, Finset.sum_const,
    Finset.card_univ, affGroup_card]
  unfold weight
  split <;> decide

def stripeWeight (i j : Leaf) (p : Perm8) : ZMod 2 :=
  weight i p + weight i (p * Equiv.swap 0 (vertex j)) +
    weight i (p * Equiv.swap (vertex i) (vertex j))

lemma pairing_stripe (i j : Leaf) (p : Perm8) : pairing (stripe i j p) = stripeWeight i j p := by
  simp [stripe,stripeWeight,pairing_edgeBasis]

lemma stripeWeight_move (l r : affGroup) (i j : Leaf) (p : Perm8) :
    stripeWeight (moveLeaf r i) (moveLeaf r j) (movePerm l r p) = stripeWeight i j p := by
  simp only [stripeWeight, weight_move]
  rw [vertex_moveLeaf, vertex_moveLeaf, ← aff_zero r,
    ← movePerm_swap, ← movePerm_swap, weight_move, weight_move, aff_zero]

def afterThree (x : Fin 5) : Fin 8 := ⟨x.val+3, by omega⟩

def standardFaceTail (p : Fin 8 → Fin 8) : List (Fin 8) :=
  (List.finRange 5).map (fun x => p (afterThree x))

lemma standardFaceTail_nodup (p : Perm8) : (standardFaceTail p).Nodup := by
  apply List.Nodup.map
  · intro x y h
    have h := congrArg Fin.val (p.injective h)
    exact Fin.ext (by simpa [afterThree] using h)
  · exact List.nodup_finRange _

lemma standardFaceTail_length (p : Fin 8 → Fin 8) : (standardFaceTail p).length = 5 := by
  simp [standardFaceTail]

def fillTail (j : Leaf) (x : Fin 8) (t : List (Fin 8)) (k : Fin 8) : Fin 8 :=
  if k = vertex j then x else if 3 ≤ k.val then t[k.val-3]?.getD 0 else 0

def tailValue (i j : Leaf) (t : List (Fin 8)) (x : Fin 8) : ZMod 2 :=
  if rawWeight i (fillTail j x t) then 1 else 0

def tailSum (i j : Leaf) (t : List (Fin 8)) : ZMod 2 :=
  (((List.finRange 8).filter (fun x => !(t.contains x))).map (tailValue i j t)).sum

def tailCheck (t : List (Fin 8)) : Prop := tailSum 0 1 t = tailSum 1 0 t

instance (t : List (Fin 8)) : Decidable (tailCheck t) :=
  inferInstanceAs (Decidable (tailSum 0 1 t = tailSum 1 0 t))

lemma tailSum_finite (i j : Leaf) (t : List (Fin 8)) :
    tailSum i j t = ∑ x ∈ Finset.univ.filter (fun x => x ∉ t), tailValue i j t x := by
  let l := (List.finRange 8).filter (fun x => !(t.contains x))
  have hn : l.Nodup := (List.nodup_finRange 8).filter _
  have hl : l.toFinset = Finset.univ.filter (fun x => x ∉ t) := by
    ext x
    simp [l]
  unfold tailSum
  change (l.map _).sum = _
  rw [← hl]
  exact (List.sum_toFinset (tailValue i j t) hn).symm

lemma tail_mem (p : Perm8) (x : Fin 8) :
    x ∈ standardFaceTail p ↔ 3 ≤ (p.symm x).val := by
  simp only [standardFaceTail, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a,rfl⟩
    simp [afterThree]
  · intro h
    let a : Fin 5 := ⟨(p.symm x).val - 3, by have := (p.symm x).isLt; omega⟩
    have hEq : afterThree a = p.symm x := Fin.ext (by simp [a,afterThree]; omega)
    exact ⟨a,by simp [hEq]⟩

lemma faceMissing (p : Perm8) :
    Finset.univ.filter (fun x => x ∉ standardFaceTail p) = {p 0,p (vertex 0),p (vertex 1)} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, tail_mem,
    Finset.mem_insert, Finset.mem_singleton, not_le]
  have he (a : Fin 8) : p.symm x = a ↔ x = p a := Equiv.symm_apply_eq p
  rw [← he 0, ← he (vertex 0), ← he (vertex 1)]
  have hh : ∀ a : Fin 8, a.val < 3 ↔ a = 0 ∨ a = vertex 0 ∨ a = vertex 1 := by decide
  exact hh (p.symm x)

lemma fillTail_correct (p : Perm8) {i j : Leaf} (hi : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
    {q : Perm8} (h : AgreeOutside {0,vertex 0,vertex 1} p q) :
    rawWeight i (fillTail j (q (vertex j)) (standardFaceTail p)) = rawWeight i q := by
  apply rawWeight_congr
  intro k hk
  by_cases hkj : k = vertex j
  · subst k
    simp [fillTail]
  · have hki : (k ≠ 0 ∧ k ≠ vertex i) := by simpa using hk
    have hn : 3 ≤ k.val := by
      have hh : k.val < 3 → k = 0 ∨ k = vertex 0 ∨ k = vertex 1 := by
        have hc : ∀ k : Fin 8, k.val < 3 → k = 0 ∨ k = vertex 0 ∨ k = vertex 1 := by decide
        exact hc k
      by_contra hlt
      rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases hh (by omega) with h0 | h0 | h0 <;> tauto
    have hk' : k ∉ ({0,vertex 0,vertex 1} : Finset (Fin 8)) := by
      simp only [Finset.mem_insert,Finset.mem_singleton]
      intro hEq
      rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto
    have ht := h k hk'
    rw [← ht]
    let r : Fin 5 := ⟨k.val-3, by have := k.isLt; omega⟩
    have hr : afterThree r = k := Fin.ext (by simp [afterThree,r]; omega)
    have hidx : k.val-3 < (List.finRange 5).length := by simp; have := r.isLt; exact this
    rw [fillTail, if_neg hkj, if_pos hn]
    simp only [standardFaceTail, List.getElem?_map, List.getElem?_eq_getElem hidx,
      Option.map_some, Option.getD_some, List.getElem_finRange]
    exact congrArg p hr

lemma standard_swap_stays (p : Perm8) {a b : Fin 8}
    (ha : a ∈ ({0,vertex 0,vertex 1} : Finset (Fin 8)))
    (hb : b ∈ ({0,vertex 0,vertex 1} : Finset (Fin 8))) :
    AgreeOutside {0,vertex 0,vertex 1} p (p * Equiv.swap a b) := by
  intro k hk
  have h₁ : k ≠ a := fun he => hk (he ▸ ha)
  have h₂ : k ≠ b := fun he => hk (he ▸ hb)
  simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

lemma tailSum_eq_stripe (p : Perm8) {i j : Leaf}
    (hi : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) :
    tailSum i j (standardFaceTail p) = stripeWeight i j p := by
  rw [tailSum_finite,faceMissing]
  have h0 (k : Leaf) : p 0 ≠ p (vertex k) :=
    fun he => vertex_ne_zero k (p.injective he).symm
  have h01 : p (vertex 0) ≠ p (vertex 1) :=
    fun he => (by decide : (0 : Leaf) ≠ 1) (vertex_injective (p.injective he))
  rw [Finset.sum_insert (by simp [h0]),Finset.sum_insert (by simp [h01]),Finset.sum_singleton]
  have hId : AgreeOutside {0,vertex 0,vertex 1} p p := fun _ _ => rfl
  have hx : vertex j ∈ ({0,vertex 0,vertex 1} : Finset (Fin 8)) := by
    rcases hi with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
  have hy : vertex i ∈ ({0,vertex 0,vertex 1} : Finset (Fin 8)) := by
    rcases hi with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp
  have hD := fillTail_correct p hi hId
  have hE : rawWeight i (fillTail j (p 0) (standardFaceTail p)) =
      rawWeight i (p * Equiv.swap 0 (vertex j) : Perm8) := by
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_right] using
      fillTail_correct p hi (standard_swap_stays p (a := 0) (by simp) hx)
  have hF : rawWeight i (fillTail j (p (vertex i)) (standardFaceTail p)) =
      rawWeight i (p * Equiv.swap (vertex i) (vertex j) : Perm8) := by
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_right] using
      fillTail_correct p hi (standard_swap_stays p hy hx)
  have hRow : tailValue i j (standardFaceTail p) (p (vertex j)) +
      tailValue i j (standardFaceTail p) (p 0) +
      tailValue i j (standardFaceTail p) (p (vertex i)) = stripeWeight i j p := by
    simp only [tailValue,stripeWeight,weight]
    rw [hD,hE,hF]
  rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [← hRow] <;> ac_rfl

lemma tailCheck_2_0 : ∀ b c : Fin 8,
    [1,2,0,b,c].Nodup → tailCheck [1,2,0,b,c] := by decide

lemma tailCheck_2_1 : ∀ b c : Fin 8,
    [1,2,1,b,c].Nodup → tailCheck [1,2,1,b,c] := by decide

lemma tailCheck_2_2 : ∀ b c : Fin 8,
    [1,2,2,b,c].Nodup → tailCheck [1,2,2,b,c] := by decide

lemma tailCheck_2_3 : ∀ b c : Fin 8,
    [1,2,3,b,c].Nodup → tailCheck [1,2,3,b,c] := by decide

lemma tailCheck_2_4 : ∀ b c : Fin 8,
    [1,2,4,b,c].Nodup → tailCheck [1,2,4,b,c] := by decide

lemma tailCheck_2_5 : ∀ b c : Fin 8,
    [1,2,5,b,c].Nodup → tailCheck [1,2,5,b,c] := by decide

lemma tailCheck_2_6 : ∀ b c : Fin 8,
    [1,2,6,b,c].Nodup → tailCheck [1,2,6,b,c] := by decide

lemma tailCheck_2_7 : ∀ b c : Fin 8,
    [1,2,7,b,c].Nodup → tailCheck [1,2,7,b,c] := by decide

lemma tailCheck_4_0 : ∀ b c : Fin 8,
    [1,4,0,b,c].Nodup → tailCheck [1,4,0,b,c] := by decide

lemma tailCheck_4_1 : ∀ b c : Fin 8,
    [1,4,1,b,c].Nodup → tailCheck [1,4,1,b,c] := by decide

lemma tailCheck_4_2 : ∀ b c : Fin 8,
    [1,4,2,b,c].Nodup → tailCheck [1,4,2,b,c] := by decide

lemma tailCheck_4_3 : ∀ b c : Fin 8,
    [1,4,3,b,c].Nodup → tailCheck [1,4,3,b,c] := by decide

lemma tailCheck_4_4 : ∀ b c : Fin 8,
    [1,4,4,b,c].Nodup → tailCheck [1,4,4,b,c] := by decide

lemma tailCheck_4_5 : ∀ b c : Fin 8,
    [1,4,5,b,c].Nodup → tailCheck [1,4,5,b,c] := by decide

lemma tailCheck_4_6 : ∀ b c : Fin 8,
    [1,4,6,b,c].Nodup → tailCheck [1,4,6,b,c] := by decide

lemma tailCheck_4_7 : ∀ b c : Fin 8,
    [1,4,7,b,c].Nodup → tailCheck [1,4,7,b,c] := by decide

lemma tailCheck_2_gap0 : ∀ c d : Fin 8,
    [0,1,2,c,d].Nodup → tailCheck [0,1,2,c,d] := by decide

lemma tailCheck_2_gap1 : ∀ c d : Fin 8,
    [1,0,2,c,d].Nodup → tailCheck [1,0,2,c,d] := by decide

lemma tailCheck_4_gap0 : ∀ c d : Fin 8,
    [0,1,4,c,d].Nodup → tailCheck [0,1,4,c,d] := by decide

lemma tailCheck_4_gap1 : ∀ c d : Fin 8,
    [1,0,4,c,d].Nodup → tailCheck [1,0,4,c,d] := by decide

lemma tailCheck_leading (y a b c : Fin 8) (hy : y ∈ ({2,4} : Finset (Fin 8)))
    (h : [1,y,a,b,c].Nodup) : tailCheck [1,y,a,b,c] := by
  rcases (show y = 2 ∨ y = 4 by simpa using hy) with rfl | rfl <;> fin_cases a

  · exact tailCheck_2_0 b c h

  · exact tailCheck_2_1 b c h

  · exact tailCheck_2_2 b c h

  · exact tailCheck_2_3 b c h

  · exact tailCheck_2_4 b c h

  · exact tailCheck_2_5 b c h

  · exact tailCheck_2_6 b c h

  · exact tailCheck_2_7 b c h

  · exact tailCheck_4_0 b c h

  · exact tailCheck_4_1 b c h

  · exact tailCheck_4_2 b c h

  · exact tailCheck_4_3 b c h

  · exact tailCheck_4_4 b c h

  · exact tailCheck_4_5 b c h

  · exact tailCheck_4_6 b c h

  · exact tailCheck_4_7 b c h

lemma tailShape {t : List (Fin 8)} {y : Fin 8} {r : List (Fin 8)}
    (hlen : t.length = 5) (hnd : t.Nodup)
    (h : nonzeroDigits t = 1 :: y :: r) :
    (∃ a b c, t = [1,y,a,b,c]) ∨ (∃ a b, t = [0,1,y,a,b]) ∨
      (∃ a b, t = [1,0,y,a,b]) := by
  obtain ⟨a,b,c,d,e,rfl⟩ : ∃ a b c d e : Fin 8, t = [a,b,c,d,e] := by
    cases t with
    | nil => simp at hlen
    | cons a t =>
      cases t with
      | nil => simp at hlen
      | cons b t =>
        cases t with
        | nil => simp at hlen
        | cons c t =>
          cases t with
          | nil => simp at hlen
          | cons d t =>
            cases t with
            | nil => simp at hlen
            | cons e t =>
              have ht : t = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
              exact ⟨a,b,c,d,e,by rw [ht]⟩
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := by
      intro he
      subst b
      simp at hnd
    have hc : c ≠ 0 := by
      intro he
      subst c
      simp at hnd
    simp [nonzeroDigits,hb,hc] at h
    exact Or.inr (Or.inl ⟨d,e,by rw [h.1,h.2.1]⟩)
  · by_cases hb : b = 0
    · subst b
      have hc : c ≠ 0 := by
        intro he
        subst c
        simp at hnd
      simp [nonzeroDigits,ha,hc] at h
      exact Or.inr (Or.inr ⟨d,e,by rw [h.1,h.2.1]⟩)
    · simp [nonzeroDigits,ha,hb] at h
      exact Or.inl ⟨c,d,e,by rw [h.1,h.2.1]⟩

lemma checkedShape {t : List (Fin 8)} {y : Fin 8} {r : List (Fin 8)}
    (hy : y ∈ ({2,4} : Finset (Fin 8))) (hlen : t.length = 5) (hnd : t.Nodup)
    (h : nonzeroDigits t = 1 :: y :: r) : tailCheck t := by
  rcases tailShape hlen hnd h with ⟨a,b,c,rfl⟩ | ⟨a,b,rfl⟩ | ⟨a,b,rfl⟩
  · exact tailCheck_leading _ _ _ _ hy hnd
  · rcases (show y = 2 ∨ y = 4 by simpa using hy) with rfl | rfl
    · exact tailCheck_2_gap0 _ _ hnd
    · exact tailCheck_4_gap0 _ _ hnd
  · rcases (show y = 2 ∨ y = 4 by simpa using hy) with rfl | rfl
    · exact tailCheck_2_gap1 _ _ hnd
    · exact tailCheck_4_gap1 _ _ hnd

lemma stripeWeight_aff_left (l : AffParam) (i j : Leaf) (p : Perm8) :
    stripeWeight i j (affPerm l * p) = stripeWeight i j p := by
  unfold stripeWeight
  simp only [mul_assoc,weight_aff_left]

lemma standardStripe_parity (p : Perm8) : stripeWeight 0 1 p = stripeWeight 1 0 p := by
  let t := standardFaceTail p
  have ht : t.Nodup := standardFaceTail_nodup p
  have hl : t.length = 5 := standardFaceTail_length p
  have hn : 2 ≤ (nonzeroDigits t).length := by
    have hle := nonzeroDigits_length t ht
    omega
  have hw : ∃ a : AffParam, standardFaceTail (affPerm a * p : Perm8) = normTail t := by
    cases h : nonzeroDigits t with
    | nil => simp [h] at hn
    | cons x r =>
      cases r with
      | nil => simp [h] at hn
      | cons y r =>
        refine ⟨normParam x y, ?_⟩
        rw [show normTail t = t.map (normDigit x y) by simp only [normTail,h]]
        simp only [standardFaceTail,t,List.map_map]
        rfl
  obtain ⟨a,ha⟩ := hw
  obtain ⟨y,r,hy,hy',hnd,hlen⟩ := normTail_head t ht hn
  have hc := checkedShape hy (hlen.trans hl) hnd hy'
  change tailSum 0 1 (normTail t) = tailSum 1 0 (normTail t) at hc
  rw [← ha,tailSum_eq_stripe _ (Or.inl ⟨rfl,rfl⟩),tailSum_eq_stripe _ (Or.inr ⟨rfl,rfl⟩)] at hc
  simpa only [stripeWeight_aff_left] using hc

lemma stripe_parity {i j : Leaf} (h : i ≠ j) (p : Perm8) :
    stripeWeight i j p = stripeWeight j i p := by
  obtain ⟨r,hr⟩ := aff_pair_transitive i j h
  let R := affElement r
  let q := movePerm 1 R⁻¹ p
  have h₁ := stripeWeight_move 1 R 0 1 q
  have h₂ := stripeWeight_move 1 R 1 0 q
  have hP : movePerm 1 R q = p := by
    simp [q,movePerm]
  rw [hP, show R = affElement r from rfl, moveLeaf_aff, moveLeaf_aff] at h₁ h₂
  have hStd := standardStripe_parity q
  rcases hr with ⟨h₀,h₁'⟩ | ⟨h₀,h₁'⟩
  · rw [h₀,h₁'] at h₁ h₂
    exact h₁.trans (hStd.trans h₂.symm)
  · rw [h₀,h₁'] at h₁ h₂
    exact h₂.trans (hStd.symm.trans h₁.symm)

lemma pairing_boundary_basis (F : State star 2) (p : Perm8) :
    pairing (boundaryHom (basis F p)) = 0 := by
  obtain ⟨i,j,h,rfl⟩ := every_pair F
  change pairing (boundary (basis _ p)) = 0
  rw [boundary_basis h,map_zsmul,map_sub,pairing_stripe,pairing_stripe,stripe_parity h,sub_self,smul_zero]

lemma pairing_boundary {w : Coefficients star 2} (hw : IsChain w) :
    pairing (boundaryHom w) = 0 := by
  rw [chain_expansion hw]
  simp only [map_sum,map_zsmul,pairing_boundary_basis,smul_zero,Finset.sum_const_zero]

def unpack (code : ℕ) (i : Fin 8) : Fin 8 :=
  ⟨(code / 8^(7-i.val)) % 8, Nat.mod_lt _ (by decide)⟩

noncomputable def unpackPerm (code : ℕ)
    (h : ∀ i j : Fin 8, unpack code i = unpack code j → i = j) : Perm8 :=
  Equiv.ofBijective (unpack code) (Finite.injective_iff_bijective.mp (fun _ _ h' => h _ _ h'))

lemma concrete_orbitEdge_move (l r : AffParam) {i j : Leaf} {p q : Perm8}
    (hi : affLeaf r i = j)
    (he : ∀ x : Fin 8, x ≠ 0 → x ≠ vertex j →
      affVal l (p (affVal (invParam r) x)) = q x) :
    orbitEdge i p = orbitEdge j q := by
  rw [← orbitEdge_move (affElement l) (affElement r) i p, moveLeaf_aff, hi]
  apply orbitEdge_agree
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact he x hx.1 hx.2

noncomputable def certAtom : ℕ → Coefficients star 1
  | 0 => orbitEdge 0 (unpackPerm 342398 (by decide))
  | 1 => orbitEdge 0 (unpackPerm 342447 (by decide))
  | 2 => orbitEdge 0 (unpackPerm 342839 (by decide))
  | 3 => orbitEdge 0 (unpackPerm 343343 (by decide))
  | 4 => orbitEdge 0 (unpackPerm 343980 (by decide))
  | 5 => orbitEdge 0 (unpackPerm 346045 (by decide))
  | 6 => orbitEdge 0 (unpackPerm 347067 (by decide))
  | 7 => orbitEdge 0 (unpackPerm 347613 (by decide))
  | 8 => orbitEdge 0 (unpackPerm 347893 (by decide))
  | 9 => orbitEdge 0 (unpackPerm 348061 (by decide))
  | 10 => orbitEdge 0 (unpackPerm 350182 (by decide))
  | 11 => orbitEdge 0 (unpackPerm 350196 (by decide))
  | 12 => orbitEdge 0 (unpackPerm 350455 (by decide))
  | 13 => orbitEdge 0 (unpackPerm 354277 (by decide))
  | 14 => orbitEdge 0 (unpackPerm 354284 (by decide))
  | 15 => orbitEdge 0 (unpackPerm 355103 (by decide))
  | 16 => orbitEdge 0 (unpackPerm 355131 (by decide))
  | 17 => orbitEdge 0 (unpackPerm 355299 (by decide))
  | 18 => orbitEdge 0 (unpackPerm 358190 (by decide))
  | 19 => orbitEdge 0 (unpackPerm 358309 (by decide))
  | 20 => orbitEdge 0 (unpackPerm 358827 (by decide))
  | 21 => orbitEdge 0 (unpackPerm 359219 (by decide))
  | 22 => orbitEdge 0 (unpackPerm 359331 (by decide))
  | 23 => orbitEdge 0 (unpackPerm 359709 (by decide))
  | 24 => orbitEdge 0 (unpackPerm 2636151 (by decide))
  | 25 => orbitEdge 0 (unpackPerm 2637159 (by decide))
  | 26 => orbitEdge 0 (unpackPerm 2637670 (by decide))
  | 27 => orbitEdge 0 (unpackPerm 2637684 (by decide))
  | 28 => orbitEdge 0 (unpackPerm 2637740 (by decide))
  | 29 => orbitEdge 0 (unpackPerm 2639805 (by decide))
  | 30 => orbitEdge 0 (unpackPerm 2639861 (by decide))
  | 31 => orbitEdge 0 (unpackPerm 2640827 (by decide))
  | 32 => orbitEdge 0 (unpackPerm 2640883 (by decide))
  | 33 => orbitEdge 0 (unpackPerm 2641373 (by decide))
  | 34 => orbitEdge 0 (unpackPerm 2644215 (by decide))
  | 35 => orbitEdge 0 (unpackPerm 2644222 (by decide))
  | 36 => orbitEdge 0 (unpackPerm 2645244 (by decide))
  | 37 => orbitEdge 0 (unpackPerm 2645734 (by decide))
  | 38 => orbitEdge 0 (unpackPerm 2645748 (by decide))
  | 39 => orbitEdge 0 (unpackPerm 2645916 (by decide))
  | 40 => orbitEdge 0 (unpackPerm 2648037 (by decide))
  | 41 => orbitEdge 0 (unpackPerm 2648303 (by decide))
  | 42 => orbitEdge 0 (unpackPerm 2648415 (by decide))
  | 43 => orbitEdge 0 (unpackPerm 2649836 (by decide))
  | 44 => orbitEdge 0 (unpackPerm 2649948 (by decide))
  | 45 => orbitEdge 0 (unpackPerm 2651950 (by decide))
  | 46 => orbitEdge 0 (unpackPerm 2651957 (by decide))
  | 47 => orbitEdge 0 (unpackPerm 2652069 (by decide))
  | 48 => orbitEdge 0 (unpackPerm 2652958 (by decide))
  | 49 => orbitEdge 0 (unpackPerm 2652979 (by decide))
  | 50 => orbitEdge 0 (unpackPerm 2653091 (by decide))
  | 51 => orbitEdge 0 (unpackPerm 2653469 (by decide))
  | 52 => orbitEdge 0 (unpackPerm 2653483 (by decide))
  | 53 => orbitEdge 0 (unpackPerm 2736573 (by decide))
  | 54 => orbitEdge 0 (unpackPerm 2736629 (by decide))
  | 55 => orbitEdge 0 (unpackPerm 2739079 (by decide))
  | 56 => orbitEdge 0 (unpackPerm 2739128 (by decide))
  | 57 => orbitEdge 0 (unpackPerm 2740710 (by decide))
  | 58 => orbitEdge 0 (unpackPerm 2742726 (by decide))
  | 59 => orbitEdge 0 (unpackPerm 2744637 (by decide))
  | 60 => orbitEdge 0 (unpackPerm 2748165 (by decide))
  | 61 => orbitEdge 0 (unpackPerm 2748725 (by decide))
  | 62 => orbitEdge 0 (unpackPerm 2751840 (by decide))
  | 63 => orbitEdge 0 (unpackPerm 2773407 (by decide))
  | 64 => orbitEdge 0 (unpackPerm 2776515 (by decide))
  | 65 => orbitEdge 0 (unpackPerm 2777439 (by decide))
  | 66 => orbitEdge 0 (unpackPerm 2783046 (by decide))
  | 67 => orbitEdge 0 (unpackPerm 2810339 (by decide))
  | 68 => orbitEdge 0 (unpackPerm 2811872 (by decide))
  | 69 => orbitEdge 0 (unpackPerm 2814371 (by decide))
  | _ => 0

noncomputable def certPerm1 : Perm8 := unpackPerm 343980 (by decide)

lemma certEdge1_1 : orbitEdge 1 (certPerm1) = orbitEdge 0 (unpackPerm 355103 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (0,6)
  · decide
  · decide

lemma certEdge1_2 : orbitEdge 1 (certPerm1 * Equiv.swap 0 (vertex 0)) = orbitEdge 0 (unpackPerm 2751840 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,6)
  · decide
  · decide

lemma certEdge1_3 : orbitEdge 1 (certPerm1 * Equiv.swap (vertex 1) (vertex 0)) = orbitEdge 0 (unpackPerm 347893 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (0,6)
  · decide
  · decide

lemma certEdge1_4 : orbitEdge 0 (certPerm1) = orbitEdge 0 (unpackPerm 343980 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,0)
  · decide
  · decide

lemma certEdge1_5 : orbitEdge 0 (certPerm1 * Equiv.swap 0 (vertex 1)) = orbitEdge 0 (unpackPerm 2637740 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,0)
  · decide
  · decide

lemma certEdge1_6 : orbitEdge 0 (certPerm1 * Equiv.swap (vertex 0) (vertex 1)) = orbitEdge 0 (unpackPerm 350196 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (2,0)
  · decide
  · decide

lemma certRow1 : boundaryHom (orbitFace 0 1 certPerm1) =
    (certAtom 15 + certAtom 62 + certAtom 8) - (certAtom 4 + certAtom 28 + certAtom 11) := by
  rw [orbitFace_boundary (by decide : (0 : Leaf) ≠ 1)]
  unfold orbitStripe
  rw [certEdge1_1, certEdge1_2, certEdge1_3, certEdge1_4, certEdge1_5, certEdge1_6]
  rfl

noncomputable def certPerm2 : Perm8 := unpackPerm 346045 (by decide)

lemma certEdge2_1 : orbitEdge 1 (certPerm2) = orbitEdge 0 (unpackPerm 350196 (by decide)) := by
  apply concrete_orbitEdge_move (2,3) (0,6)
  · decide
  · decide

lemma certEdge2_2 : orbitEdge 1 (certPerm2 * Equiv.swap 0 (vertex 0)) = orbitEdge 0 (unpackPerm 2748725 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (2,3)
  · decide
  · decide

lemma certEdge2_3 : orbitEdge 1 (certPerm2 * Equiv.swap (vertex 1) (vertex 0)) = orbitEdge 0 (unpackPerm 347067 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (2,3)
  · decide
  · decide

lemma certEdge2_4 : orbitEdge 0 (certPerm2) = orbitEdge 0 (unpackPerm 346045 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,0)
  · decide
  · decide

lemma certEdge2_5 : orbitEdge 0 (certPerm2 * Equiv.swap 0 (vertex 1)) = orbitEdge 0 (unpackPerm 2639805 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,0)
  · decide
  · decide

lemma certEdge2_6 : orbitEdge 0 (certPerm2 * Equiv.swap (vertex 0) (vertex 1)) = orbitEdge 0 (unpackPerm 343343 (by decide)) := by
  apply concrete_orbitEdge_move (2,3) (2,0)
  · decide
  · decide

lemma certRow2 : boundaryHom (orbitFace 0 1 certPerm2) =
    (certAtom 11 + certAtom 61 + certAtom 6) - (certAtom 5 + certAtom 29 + certAtom 3) := by
  rw [orbitFace_boundary (by decide : (0 : Leaf) ≠ 1)]
  unfold orbitStripe
  rw [certEdge2_1, certEdge2_2, certEdge2_3, certEdge2_4, certEdge2_5, certEdge2_6]
  rfl

noncomputable def certPerm3 : Perm8 := unpackPerm 347613 (by decide)

lemma certEdge3_1 : orbitEdge 1 (certPerm3) = orbitEdge 0 (unpackPerm 342398 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (1,5)
  · decide
  · decide

lemma certEdge3_2 : orbitEdge 1 (certPerm3 * Equiv.swap 0 (vertex 0)) = orbitEdge 0 (unpackPerm 2739079 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (1,5)
  · decide
  · decide

lemma certEdge3_3 : orbitEdge 1 (certPerm3 * Equiv.swap (vertex 1) (vertex 0)) = orbitEdge 0 (unpackPerm 354284 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (1,5)
  · decide
  · decide

lemma certEdge3_4 : orbitEdge 0 (certPerm3) = orbitEdge 0 (unpackPerm 347613 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,0)
  · decide
  · decide

lemma certEdge3_5 : orbitEdge 0 (certPerm3 * Equiv.swap 0 (vertex 1)) = orbitEdge 0 (unpackPerm 2641373 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,0)
  · decide
  · decide

lemma certEdge3_6 : orbitEdge 0 (certPerm3 * Equiv.swap (vertex 0) (vertex 1)) = orbitEdge 0 (unpackPerm 359709 (by decide)) := by
  apply concrete_orbitEdge_move (2,3) (2,0)
  · decide
  · decide

lemma certRow3 : boundaryHom (orbitFace 0 1 certPerm3) =
    (certAtom 0 + certAtom 55 + certAtom 14) - (certAtom 7 + certAtom 33 + certAtom 23) := by
  rw [orbitFace_boundary (by decide : (0 : Leaf) ≠ 1)]
  unfold orbitStripe
  rw [certEdge3_1, certEdge3_2, certEdge3_3, certEdge3_4, certEdge3_5, certEdge3_6]
  rfl

noncomputable def certPerm4 : Perm8 := unpackPerm 350455 (by decide)

lemma certEdge4_1 : orbitEdge 1 (certPerm4) = orbitEdge 0 (unpackPerm 342447 (by decide)) := by
  apply concrete_orbitEdge_move (2,3) (2,3)
  · decide
  · decide

lemma certEdge4_2 : orbitEdge 1 (certPerm4 * Equiv.swap 0 (vertex 0)) = orbitEdge 0 (unpackPerm 2777439 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (2,3)
  · decide
  · decide

lemma certEdge4_3 : orbitEdge 1 (certPerm4 * Equiv.swap (vertex 1) (vertex 0)) = orbitEdge 0 (unpackPerm 359219 (by decide)) := by
  apply concrete_orbitEdge_move (1,0) (0,6)
  · decide
  · decide

lemma certEdge4_4 : orbitEdge 0 (certPerm4) = orbitEdge 0 (unpackPerm 350455 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,0)
  · decide
  · decide

lemma certEdge4_5 : orbitEdge 0 (certPerm4 * Equiv.swap 0 (vertex 1)) = orbitEdge 0 (unpackPerm 2644215 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,0)
  · decide
  · decide

lemma certEdge4_6 : orbitEdge 0 (certPerm4 * Equiv.swap (vertex 0) (vertex 1)) = orbitEdge 0 (unpackPerm 359219 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (1,0)
  · decide
  · decide

lemma certRow4 : boundaryHom (orbitFace 0 1 certPerm4) =
    (certAtom 1 + certAtom 65 + certAtom 21) - (certAtom 12 + certAtom 34 + certAtom 21) := by
  rw [orbitFace_boundary (by decide : (0 : Leaf) ≠ 1)]
  unfold orbitStripe
  rw [certEdge4_1, certEdge4_2, certEdge4_3, certEdge4_4, certEdge4_5, certEdge4_6]
  rfl

noncomputable def certPerm5 : Perm8 := unpackPerm 351484 (by decide)

lemma certEdge5_1 : orbitEdge 1 (certPerm5) = orbitEdge 0 (unpackPerm 347613 (by decide)) := by
  apply concrete_orbitEdge_move (1,5) (2,3)
  · decide
  · decide

lemma certEdge5_2 : orbitEdge 1 (certPerm5 * Equiv.swap 0 (vertex 0)) = orbitEdge 0 (unpackPerm 2811872 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,6)
  · decide
  · decide

lemma certEdge5_3 : orbitEdge 1 (certPerm5 * Equiv.swap (vertex 1) (vertex 0)) = orbitEdge 0 (unpackPerm 347067 (by decide)) := by
  apply concrete_orbitEdge_move (1,0) (0,6)
  · decide
  · decide

lemma certEdge5_4 : orbitEdge 0 (certPerm5) = orbitEdge 0 (unpackPerm 350455 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (1,0)
  · decide
  · decide

lemma certEdge5_5 : orbitEdge 0 (certPerm5 * Equiv.swap 0 (vertex 1)) = orbitEdge 0 (unpackPerm 2645244 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,0)
  · decide
  · decide

lemma certEdge5_6 : orbitEdge 0 (certPerm5 * Equiv.swap (vertex 0) (vertex 1)) = orbitEdge 0 (unpackPerm 359709 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (1,0)
  · decide
  · decide

lemma certRow5 : boundaryHom (orbitFace 0 1 certPerm5) =
    (certAtom 7 + certAtom 68 + certAtom 6) - (certAtom 12 + certAtom 36 + certAtom 23) := by
  rw [orbitFace_boundary (by decide : (0 : Leaf) ≠ 1)]
  unfold orbitStripe
  rw [certEdge5_1, certEdge5_2, certEdge5_3, certEdge5_4, certEdge5_5, certEdge5_6]
  rfl

noncomputable def certPerm6 : Perm8 := unpackPerm 351974 (by decide)

lemma certEdge6_1 : orbitEdge 1 (certPerm6) = orbitEdge 0 (unpackPerm 354277 (by decide)) := by
  apply concrete_orbitEdge_move (2,3) (1,5)
  · decide
  · decide

lemma certEdge6_2 : orbitEdge 1 (certPerm6 * Equiv.swap 0 (vertex 0)) = orbitEdge 0 (unpackPerm 2776515 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (1,5)
  · decide
  · decide

lemma certEdge6_3 : orbitEdge 1 (certPerm6 * Equiv.swap (vertex 1) (vertex 0)) = orbitEdge 0 (unpackPerm 355299 (by decide)) := by
  apply concrete_orbitEdge_move (1,0) (0,6)
  · decide
  · decide

lemma certEdge6_4 : orbitEdge 0 (certPerm6) = orbitEdge 0 (unpackPerm 350455 (by decide)) := by
  apply concrete_orbitEdge_move (1,0) (2,0)
  · decide
  · decide

lemma certEdge6_5 : orbitEdge 0 (certPerm6 * Equiv.swap 0 (vertex 1)) = orbitEdge 0 (unpackPerm 2645734 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,0)
  · decide
  · decide

lemma certEdge6_6 : orbitEdge 0 (certPerm6 * Equiv.swap (vertex 0) (vertex 1)) = orbitEdge 0 (unpackPerm 358190 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (1,0)
  · decide
  · decide

lemma certRow6 : boundaryHom (orbitFace 0 1 certPerm6) =
    (certAtom 13 + certAtom 64 + certAtom 17) - (certAtom 12 + certAtom 37 + certAtom 18) := by
  rw [orbitFace_boundary (by decide : (0 : Leaf) ≠ 1)]
  unfold orbitStripe
  rw [certEdge6_1, certEdge6_2, certEdge6_3, certEdge6_4, certEdge6_5, certEdge6_6]
  rfl

noncomputable def certPerm7 : Perm8 := unpackPerm 352156 (by decide)

lemma certEdge7_1 : orbitEdge 1 (certPerm7) = orbitEdge 0 (unpackPerm 346045 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (1,5)
  · decide
  · decide

lemma certEdge7_2 : orbitEdge 1 (certPerm7 * Equiv.swap 0 (vertex 0)) = orbitEdge 0 (unpackPerm 2742726 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (1,5)
  · decide
  · decide

lemma certEdge7_3 : orbitEdge 1 (certPerm7 * Equiv.swap (vertex 1) (vertex 0)) = orbitEdge 0 (unpackPerm 343343 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (1,5)
  · decide
  · decide

lemma certEdge7_4 : orbitEdge 0 (certPerm7) = orbitEdge 0 (unpackPerm 347893 (by decide)) := by
  apply concrete_orbitEdge_move (1,0) (2,0)
  · decide
  · decide

lemma certEdge7_5 : orbitEdge 0 (certPerm7 * Equiv.swap 0 (vertex 1)) = orbitEdge 0 (unpackPerm 2645916 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,0)
  · decide
  · decide

lemma certEdge7_6 : orbitEdge 0 (certPerm7 * Equiv.swap (vertex 0) (vertex 1)) = orbitEdge 0 (unpackPerm 354284 (by decide)) := by
  apply concrete_orbitEdge_move (1,5) (1,0)
  · decide
  · decide

lemma certRow7 : boundaryHom (orbitFace 0 1 certPerm7) =
    (certAtom 5 + certAtom 58 + certAtom 3) - (certAtom 8 + certAtom 39 + certAtom 14) := by
  rw [orbitFace_boundary (by decide : (0 : Leaf) ≠ 1)]
  unfold orbitStripe
  rw [certEdge7_1, certEdge7_2, certEdge7_3, certEdge7_4, certEdge7_5, certEdge7_6]
  rfl

noncomputable def certPerm8 : Perm8 := unpackPerm 354277 (by decide)

lemma certEdge8_1 : orbitEdge 1 (certPerm8) = orbitEdge 0 (unpackPerm 342398 (by decide)) := by
  apply concrete_orbitEdge_move (1,5) (0,6)
  · decide
  · decide

lemma certEdge8_2 : orbitEdge 1 (certPerm8 * Equiv.swap 0 (vertex 0)) = orbitEdge 0 (unpackPerm 2736573 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (2,3)
  · decide
  · decide

lemma certEdge8_3 : orbitEdge 1 (certPerm8 * Equiv.swap (vertex 1) (vertex 0)) = orbitEdge 0 (unpackPerm 355299 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (2,3)
  · decide
  · decide

lemma certEdge8_4 : orbitEdge 0 (certPerm8) = orbitEdge 0 (unpackPerm 354277 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,0)
  · decide
  · decide

lemma certEdge8_5 : orbitEdge 0 (certPerm8 * Equiv.swap 0 (vertex 1)) = orbitEdge 0 (unpackPerm 2648037 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,0)
  · decide
  · decide

lemma certEdge8_6 : orbitEdge 0 (certPerm8 * Equiv.swap (vertex 0) (vertex 1)) = orbitEdge 0 (unpackPerm 348061 (by decide)) := by
  apply concrete_orbitEdge_move (1,5) (2,0)
  · decide
  · decide

lemma certRow8 : boundaryHom (orbitFace 0 1 certPerm8) =
    (certAtom 0 + certAtom 53 + certAtom 17) - (certAtom 13 + certAtom 40 + certAtom 9) := by
  rw [orbitFace_boundary (by decide : (0 : Leaf) ≠ 1)]
  unfold orbitStripe
  rw [certEdge8_1, certEdge8_2, certEdge8_3, certEdge8_4, certEdge8_5, certEdge8_6]
  rfl

noncomputable def certPerm9 : Perm8 := unpackPerm 354543 (by decide)

lemma certEdge9_1 : orbitEdge 1 (certPerm9) = orbitEdge 0 (unpackPerm 350182 (by decide)) := by
  apply concrete_orbitEdge_move (1,5) (0,6)
  · decide
  · decide

lemma certEdge9_2 : orbitEdge 1 (certPerm9 * Equiv.swap 0 (vertex 0)) = orbitEdge 0 (unpackPerm 2773407 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (2,3)
  · decide
  · decide

lemma certEdge9_3 : orbitEdge 1 (certPerm9 * Equiv.swap (vertex 1) (vertex 0)) = orbitEdge 0 (unpackPerm 347613 (by decide)) := by
  apply concrete_orbitEdge_move (1,0) (1,5)
  · decide
  · decide

lemma certEdge9_4 : orbitEdge 0 (certPerm9) = orbitEdge 0 (unpackPerm 350182 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (1,0)
  · decide
  · decide

lemma certEdge9_5 : orbitEdge 0 (certPerm9 * Equiv.swap 0 (vertex 1)) = orbitEdge 0 (unpackPerm 2648303 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,0)
  · decide
  · decide

lemma certEdge9_6 : orbitEdge 0 (certPerm9 * Equiv.swap (vertex 0) (vertex 1)) = orbitEdge 0 (unpackPerm 342447 (by decide)) := by
  apply concrete_orbitEdge_move (1,5) (2,0)
  · decide
  · decide

lemma certRow9 : boundaryHom (orbitFace 0 1 certPerm9) =
    (certAtom 10 + certAtom 63 + certAtom 7) - (certAtom 10 + certAtom 41 + certAtom 1) := by
  rw [orbitFace_boundary (by decide : (0 : Leaf) ≠ 1)]
  unfold orbitStripe
  rw [certEdge9_1, certEdge9_2, certEdge9_3, certEdge9_4, certEdge9_5, certEdge9_6]
  rfl

noncomputable def certPerm10 : Perm8 := unpackPerm 354655 (by decide)

lemma certEdge10_1 : orbitEdge 1 (certPerm10) = orbitEdge 0 (unpackPerm 350455 (by decide)) := by
  apply concrete_orbitEdge_move (2,3) (2,3)
  · decide
  · decide

lemma certEdge10_2 : orbitEdge 1 (certPerm10 * Equiv.swap 0 (vertex 0)) = orbitEdge 0 (unpackPerm 2748165 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (1,5)
  · decide
  · decide

lemma certEdge10_3 : orbitEdge 1 (certPerm10 * Equiv.swap (vertex 1) (vertex 0)) = orbitEdge 0 (unpackPerm 358827 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (1,5)
  · decide
  · decide

lemma certEdge10_4 : orbitEdge 0 (certPerm10) = orbitEdge 0 (unpackPerm 342839 (by decide)) := by
  apply concrete_orbitEdge_move (1,0) (1,0)
  · decide
  · decide

lemma certEdge10_5 : orbitEdge 0 (certPerm10 * Equiv.swap 0 (vertex 1)) = orbitEdge 0 (unpackPerm 2648415 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,0)
  · decide
  · decide

lemma certEdge10_6 : orbitEdge 0 (certPerm10 * Equiv.swap (vertex 0) (vertex 1)) = orbitEdge 0 (unpackPerm 358827 (by decide)) := by
  apply concrete_orbitEdge_move (1,5) (2,0)
  · decide
  · decide

lemma certRow10 : boundaryHom (orbitFace 0 1 certPerm10) =
    (certAtom 12 + certAtom 60 + certAtom 20) - (certAtom 2 + certAtom 42 + certAtom 20) := by
  rw [orbitFace_boundary (by decide : (0 : Leaf) ≠ 1)]
  unfold orbitStripe
  rw [certEdge10_1, certEdge10_2, certEdge10_3, certEdge10_4, certEdge10_5, certEdge10_6]
  rfl

noncomputable def certPerm11 : Perm8 := unpackPerm 358190 (by decide)

lemma certEdge11_1 : orbitEdge 1 (certPerm11) = orbitEdge 0 (unpackPerm 348061 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (2,3)
  · decide
  · decide

lemma certEdge11_2 : orbitEdge 1 (certPerm11 * Equiv.swap 0 (vertex 0)) = orbitEdge 0 (unpackPerm 2740710 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (2,3)
  · decide
  · decide

lemma certEdge11_3 : orbitEdge 1 (certPerm11 * Equiv.swap (vertex 1) (vertex 0)) = orbitEdge 0 (unpackPerm 342839 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (2,3)
  · decide
  · decide

lemma certEdge11_4 : orbitEdge 0 (certPerm11) = orbitEdge 0 (unpackPerm 358190 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,0)
  · decide
  · decide

lemma certEdge11_5 : orbitEdge 0 (certPerm11 * Equiv.swap 0 (vertex 1)) = orbitEdge 0 (unpackPerm 2651950 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,0)
  · decide
  · decide

lemma certEdge11_6 : orbitEdge 0 (certPerm11 * Equiv.swap (vertex 0) (vertex 1)) = orbitEdge 0 (unpackPerm 347613 (by decide)) := by
  apply concrete_orbitEdge_move (2,3) (1,0)
  · decide
  · decide

lemma certRow11 : boundaryHom (orbitFace 0 1 certPerm11) =
    (certAtom 9 + certAtom 57 + certAtom 2) - (certAtom 18 + certAtom 45 + certAtom 7) := by
  rw [orbitFace_boundary (by decide : (0 : Leaf) ≠ 1)]
  unfold orbitStripe
  rw [certEdge11_1, certEdge11_2, certEdge11_3, certEdge11_4, certEdge11_5, certEdge11_6]
  rfl

noncomputable def certPerm12 : Perm8 := unpackPerm 358309 (by decide)

lemma certEdge12_1 : orbitEdge 1 (certPerm12) = orbitEdge 0 (unpackPerm 343980 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (2,3)
  · decide
  · decide

lemma certEdge12_2 : orbitEdge 1 (certPerm12 * Equiv.swap 0 (vertex 0)) = orbitEdge 0 (unpackPerm 2736629 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (2,3)
  · decide
  · decide

lemma certEdge12_3 : orbitEdge 1 (certPerm12 * Equiv.swap (vertex 1) (vertex 0)) = orbitEdge 0 (unpackPerm 355131 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (2,3)
  · decide
  · decide

lemma certEdge12_4 : orbitEdge 0 (certPerm12) = orbitEdge 0 (unpackPerm 358309 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,0)
  · decide
  · decide

lemma certEdge12_5 : orbitEdge 0 (certPerm12 * Equiv.swap 0 (vertex 1)) = orbitEdge 0 (unpackPerm 2652069 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,0)
  · decide
  · decide

lemma certEdge12_6 : orbitEdge 0 (certPerm12 * Equiv.swap (vertex 0) (vertex 1)) = orbitEdge 0 (unpackPerm 355131 (by decide)) := by
  apply concrete_orbitEdge_move (1,5) (1,0)
  · decide
  · decide

lemma certRow12 : boundaryHom (orbitFace 0 1 certPerm12) =
    (certAtom 4 + certAtom 54 + certAtom 16) - (certAtom 19 + certAtom 47 + certAtom 16) := by
  rw [orbitFace_boundary (by decide : (0 : Leaf) ≠ 1)]
  unfold orbitStripe
  rw [certEdge12_1, certEdge12_2, certEdge12_3, certEdge12_4, certEdge12_5, certEdge12_6]
  rfl

noncomputable def certPerm13 : Perm8 := unpackPerm 359331 (by decide)

lemma certEdge13_1 : orbitEdge 1 (certPerm13) = orbitEdge 0 (unpackPerm 359331 (by decide)) := by
  apply concrete_orbitEdge_move (2,3) (1,5)
  · decide
  · decide

lemma certEdge13_2 : orbitEdge 1 (certPerm13 * Equiv.swap 0 (vertex 0)) = orbitEdge 0 (unpackPerm 2783046 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (1,5)
  · decide
  · decide

lemma certEdge13_3 : orbitEdge 1 (certPerm13 * Equiv.swap (vertex 1) (vertex 0)) = orbitEdge 0 (unpackPerm 358309 (by decide)) := by
  apply concrete_orbitEdge_move (1,0) (2,3)
  · decide
  · decide

lemma certEdge13_4 : orbitEdge 0 (certPerm13) = orbitEdge 0 (unpackPerm 359331 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,0)
  · decide
  · decide

lemma certEdge13_5 : orbitEdge 0 (certPerm13 * Equiv.swap 0 (vertex 1)) = orbitEdge 0 (unpackPerm 2653091 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,0)
  · decide
  · decide

lemma certEdge13_6 : orbitEdge 0 (certPerm13 * Equiv.swap (vertex 0) (vertex 1)) = orbitEdge 0 (unpackPerm 355103 (by decide)) := by
  apply concrete_orbitEdge_move (1,5) (1,0)
  · decide
  · decide

lemma certRow13 : boundaryHom (orbitFace 0 1 certPerm13) =
    (certAtom 22 + certAtom 66 + certAtom 19) - (certAtom 22 + certAtom 50 + certAtom 15) := by
  rw [orbitFace_boundary (by decide : (0 : Leaf) ≠ 1)]
  unfold orbitStripe
  rw [certEdge13_1, certEdge13_2, certEdge13_3, certEdge13_4, certEdge13_5, certEdge13_6]
  rfl

noncomputable def certPerm14 : Perm8 := unpackPerm 2722167 (by decide)

lemma certEdge14_1 : orbitEdge 1 (certPerm14) = orbitEdge 0 (unpackPerm 2648037 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (0,6)
  · decide
  · decide

lemma certEdge14_2 : orbitEdge 1 (certPerm14 * Equiv.swap 0 (vertex 0)) = orbitEdge 0 (unpackPerm 2636151 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (0,6)
  · decide
  · decide

lemma certEdge14_3 : orbitEdge 1 (certPerm14 * Equiv.swap (vertex 1) (vertex 0)) = orbitEdge 0 (unpackPerm 2640827 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,6)
  · decide
  · decide

lemma certEdge14_4 : orbitEdge 0 (certPerm14) = orbitEdge 0 (unpackPerm 2645734 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (2,0)
  · decide
  · decide

lemma certEdge14_5 : orbitEdge 0 (certPerm14 * Equiv.swap 0 (vertex 1)) = orbitEdge 0 (unpackPerm 2641373 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (2,0)
  · decide
  · decide

lemma certEdge14_6 : orbitEdge 0 (certPerm14 * Equiv.swap (vertex 0) (vertex 1)) = orbitEdge 0 (unpackPerm 2636151 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (2,0)
  · decide
  · decide

lemma certRow14 : boundaryHom (orbitFace 0 1 certPerm14) =
    (certAtom 40 + certAtom 24 + certAtom 31) - (certAtom 37 + certAtom 33 + certAtom 24) := by
  rw [orbitFace_boundary (by decide : (0 : Leaf) ≠ 1)]
  unfold orbitStripe
  rw [certEdge14_1, certEdge14_2, certEdge14_3, certEdge14_4, certEdge14_5, certEdge14_6]
  rfl

noncomputable def certPerm15 : Perm8 := unpackPerm 2723686 (by decide)

lemma certEdge15_1 : orbitEdge 1 (certPerm15) = orbitEdge 0 (unpackPerm 2639805 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (0,6)
  · decide
  · decide

lemma certEdge15_2 : orbitEdge 1 (certPerm15 * Equiv.swap 0 (vertex 0)) = orbitEdge 0 (unpackPerm 2648303 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (0,6)
  · decide
  · decide

lemma certEdge15_3 : orbitEdge 1 (certPerm15 * Equiv.swap (vertex 1) (vertex 0)) = orbitEdge 0 (unpackPerm 2652979 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,6)
  · decide
  · decide

lemma certEdge15_4 : orbitEdge 0 (certPerm15) = orbitEdge 0 (unpackPerm 2645244 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (2,0)
  · decide
  · decide

lemma certEdge15_5 : orbitEdge 0 (certPerm15 * Equiv.swap 0 (vertex 1)) = orbitEdge 0 (unpackPerm 2640883 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (2,0)
  · decide
  · decide

lemma certEdge15_6 : orbitEdge 0 (certPerm15 * Equiv.swap (vertex 0) (vertex 1)) = orbitEdge 0 (unpackPerm 2637670 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (2,0)
  · decide
  · decide

lemma certRow15 : boundaryHom (orbitFace 0 1 certPerm15) =
    (certAtom 29 + certAtom 41 + certAtom 49) - (certAtom 36 + certAtom 32 + certAtom 26) := by
  rw [orbitFace_boundary (by decide : (0 : Leaf) ≠ 1)]
  unfold orbitStripe
  rw [certEdge15_1, certEdge15_2, certEdge15_3, certEdge15_4, certEdge15_5, certEdge15_6]
  rfl

noncomputable def certPerm16 : Perm8 := unpackPerm 2723700 (by decide)

lemma certEdge16_1 : orbitEdge 1 (certPerm16) = orbitEdge 0 (unpackPerm 2639861 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (0,6)
  · decide
  · decide

lemma certEdge16_2 : orbitEdge 1 (certPerm16 * Equiv.swap 0 (vertex 0)) = orbitEdge 0 (unpackPerm 2648415 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (0,6)
  · decide
  · decide

lemma certEdge16_3 : orbitEdge 1 (certPerm16 * Equiv.swap (vertex 1) (vertex 0)) = orbitEdge 0 (unpackPerm 2653091 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,6)
  · decide
  · decide

lemma certEdge16_4 : orbitEdge 0 (certPerm16) = orbitEdge 0 (unpackPerm 2644222 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (2,0)
  · decide
  · decide

lemma certEdge16_5 : orbitEdge 0 (certPerm16 * Equiv.swap 0 (vertex 1)) = orbitEdge 0 (unpackPerm 2639861 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (2,0)
  · decide
  · decide

lemma certEdge16_6 : orbitEdge 0 (certPerm16 * Equiv.swap (vertex 0) (vertex 1)) = orbitEdge 0 (unpackPerm 2637159 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (2,0)
  · decide
  · decide

lemma certRow16 : boundaryHom (orbitFace 0 1 certPerm16) =
    (certAtom 30 + certAtom 42 + certAtom 50) - (certAtom 35 + certAtom 30 + certAtom 25) := by
  rw [orbitFace_boundary (by decide : (0 : Leaf) ≠ 1)]
  unfold orbitStripe
  rw [certEdge16_1, certEdge16_2, certEdge16_3, certEdge16_4, certEdge16_5, certEdge16_6]
  rfl

noncomputable def certPerm17 : Perm8 := unpackPerm 2736573 (by decide)

lemma certEdge17_1 : orbitEdge 1 (certPerm17) = orbitEdge 0 (unpackPerm 2640827 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (2,3)
  · decide
  · decide

lemma certEdge17_2 : orbitEdge 1 (certPerm17 * Equiv.swap 0 (vertex 0)) = orbitEdge 0 (unpackPerm 2649836 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (2,3)
  · decide
  · decide

lemma certEdge17_3 : orbitEdge 1 (certPerm17 * Equiv.swap (vertex 1) (vertex 0)) = orbitEdge 0 (unpackPerm 2651957 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (2,3)
  · decide
  · decide

lemma certEdge17_4 : orbitEdge 0 (certPerm17) = orbitEdge 0 (unpackPerm 2736573 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,0)
  · decide
  · decide

lemma certEdge17_5 : orbitEdge 0 (certPerm17 * Equiv.swap 0 (vertex 1)) = orbitEdge 0 (unpackPerm 2742726 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (2,0)
  · decide
  · decide

lemma certEdge17_6 : orbitEdge 0 (certPerm17 * Equiv.swap (vertex 0) (vertex 1)) = orbitEdge 0 (unpackPerm 2810339 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (0,0)
  · decide
  · decide

lemma certRow17 : boundaryHom (orbitFace 0 1 certPerm17) =
    (certAtom 31 + certAtom 43 + certAtom 46) - (certAtom 53 + certAtom 58 + certAtom 67) := by
  rw [orbitFace_boundary (by decide : (0 : Leaf) ≠ 1)]
  unfold orbitStripe
  rw [certEdge17_1, certEdge17_2, certEdge17_3, certEdge17_4, certEdge17_5, certEdge17_6]
  rfl

noncomputable def certPerm18 : Perm8 := unpackPerm 2739128 (by decide)

lemma certEdge18_1 : orbitEdge 1 (certPerm18) = orbitEdge 0 (unpackPerm 2739128 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (2,3)
  · decide
  · decide

lemma certEdge18_2 : orbitEdge 1 (certPerm18 * Equiv.swap 0 (vertex 0)) = orbitEdge 0 (unpackPerm 2739079 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (0,6)
  · decide
  · decide

lemma certEdge18_3 : orbitEdge 1 (certPerm18 * Equiv.swap (vertex 1) (vertex 0)) = orbitEdge 0 (unpackPerm 2776515 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,6)
  · decide
  · decide

lemma certEdge18_4 : orbitEdge 0 (certPerm18) = orbitEdge 0 (unpackPerm 2739128 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,0)
  · decide
  · decide

lemma certEdge18_5 : orbitEdge 0 (certPerm18 * Equiv.swap 0 (vertex 1)) = orbitEdge 0 (unpackPerm 2740710 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (2,0)
  · decide
  · decide

lemma certEdge18_6 : orbitEdge 0 (certPerm18 * Equiv.swap (vertex 0) (vertex 1)) = orbitEdge 0 (unpackPerm 2811872 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (0,0)
  · decide
  · decide

lemma certRow18 : boundaryHom (orbitFace 0 1 certPerm18) =
    (certAtom 56 + certAtom 55 + certAtom 64) - (certAtom 56 + certAtom 57 + certAtom 68) := by
  rw [orbitFace_boundary (by decide : (0 : Leaf) ≠ 1)]
  unfold orbitStripe
  rw [certEdge18_1, certEdge18_2, certEdge18_3, certEdge18_4, certEdge18_5, certEdge18_6]
  rfl

noncomputable def certPerm19 : Perm8 := unpackPerm 2742334 (by decide)

lemma certEdge19_1 : orbitEdge 1 (certPerm19) = orbitEdge 0 (unpackPerm 2744637 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (0,6)
  · decide
  · decide

lemma certEdge19_2 : orbitEdge 1 (certPerm19 * Equiv.swap 0 (vertex 0)) = orbitEdge 0 (unpackPerm 2748165 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (2,3)
  · decide
  · decide

lemma certEdge19_3 : orbitEdge 1 (certPerm19 * Equiv.swap (vertex 1) (vertex 0)) = orbitEdge 0 (unpackPerm 2783046 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (2,3)
  · decide
  · decide

lemma certEdge19_4 : orbitEdge 0 (certPerm19) = orbitEdge 0 (unpackPerm 2637684 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (1,0)
  · decide
  · decide

lemma certEdge19_5 : orbitEdge 0 (certPerm19 * Equiv.swap 0 (vertex 1)) = orbitEdge 0 (unpackPerm 2653483 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (1,0)
  · decide
  · decide

lemma certEdge19_6 : orbitEdge 0 (certPerm19 * Equiv.swap (vertex 0) (vertex 1)) = orbitEdge 0 (unpackPerm 2644222 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (1,0)
  · decide
  · decide

lemma certRow19 : boundaryHom (orbitFace 0 1 certPerm19) =
    (certAtom 59 + certAtom 60 + certAtom 66) - (certAtom 27 + certAtom 52 + certAtom 35) := by
  rw [orbitFace_boundary (by decide : (0 : Leaf) ≠ 1)]
  unfold orbitStripe
  rw [certEdge19_1, certEdge19_2, certEdge19_3, certEdge19_4, certEdge19_5, certEdge19_6]
  rfl

noncomputable def certPerm20 : Perm8 := unpackPerm 2743356 (by decide)

lemma certEdge20_1 : orbitEdge 1 (certPerm20) = orbitEdge 0 (unpackPerm 2748725 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (0,6)
  · decide
  · decide

lemma certEdge20_2 : orbitEdge 1 (certPerm20 * Equiv.swap 0 (vertex 0)) = orbitEdge 0 (unpackPerm 2773407 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (0,6)
  · decide
  · decide

lemma certEdge20_3 : orbitEdge 1 (certPerm20 * Equiv.swap (vertex 1) (vertex 0)) = orbitEdge 0 (unpackPerm 2810339 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,6)
  · decide
  · decide

lemma certEdge20_4 : orbitEdge 0 (certPerm20) = orbitEdge 0 (unpackPerm 2637670 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (1,0)
  · decide
  · decide

lemma certEdge20_5 : orbitEdge 0 (certPerm20 * Equiv.swap 0 (vertex 1)) = orbitEdge 0 (unpackPerm 2653469 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (1,0)
  · decide
  · decide

lemma certEdge20_6 : orbitEdge 0 (certPerm20 * Equiv.swap (vertex 0) (vertex 1)) = orbitEdge 0 (unpackPerm 2644215 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (1,0)
  · decide
  · decide

lemma certRow20 : boundaryHom (orbitFace 0 1 certPerm20) =
    (certAtom 61 + certAtom 63 + certAtom 67) - (certAtom 26 + certAtom 51 + certAtom 34) := by
  rw [orbitFace_boundary (by decide : (0 : Leaf) ≠ 1)]
  unfold orbitStripe
  rw [certEdge20_1, certEdge20_2, certEdge20_3, certEdge20_4, certEdge20_5, certEdge20_6]
  rfl

noncomputable def certPerm21 : Perm8 := unpackPerm 2743860 (by decide)

lemma certEdge21_1 : orbitEdge 1 (certPerm21) = orbitEdge 0 (unpackPerm 2736629 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (0,6)
  · decide
  · decide

lemma certEdge21_2 : orbitEdge 1 (certPerm21 * Equiv.swap 0 (vertex 0)) = orbitEdge 0 (unpackPerm 2777439 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (0,6)
  · decide
  · decide

lemma certEdge21_3 : orbitEdge 1 (certPerm21 * Equiv.swap (vertex 1) (vertex 0)) = orbitEdge 0 (unpackPerm 2814371 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,6)
  · decide
  · decide

lemma certEdge21_4 : orbitEdge 0 (certPerm21) = orbitEdge 0 (unpackPerm 2637159 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (1,0)
  · decide
  · decide

lemma certEdge21_5 : orbitEdge 0 (certPerm21 * Equiv.swap 0 (vertex 1)) = orbitEdge 0 (unpackPerm 2652958 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (1,0)
  · decide
  · decide

lemma certEdge21_6 : orbitEdge 0 (certPerm21 * Equiv.swap (vertex 0) (vertex 1)) = orbitEdge 0 (unpackPerm 2645748 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (1,0)
  · decide
  · decide

lemma certRow21 : boundaryHom (orbitFace 0 1 certPerm21) =
    (certAtom 54 + certAtom 65 + certAtom 69) - (certAtom 25 + certAtom 48 + certAtom 38) := by
  rw [orbitFace_boundary (by decide : (0 : Leaf) ≠ 1)]
  unfold orbitStripe
  rw [certEdge21_1, certEdge21_2, certEdge21_3, certEdge21_4, certEdge21_5, certEdge21_6]
  rfl

noncomputable def certPerm22 : Perm8 := unpackPerm 2744637 (by decide)

lemma certEdge22_1 : orbitEdge 1 (certPerm22) = orbitEdge 0 (unpackPerm 2640883 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (2,3)
  · decide
  · decide

lemma certEdge22_2 : orbitEdge 1 (certPerm22 * Equiv.swap 0 (vertex 0)) = orbitEdge 0 (unpackPerm 2649948 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (2,3)
  · decide
  · decide

lemma certEdge22_3 : orbitEdge 1 (certPerm22 * Equiv.swap (vertex 1) (vertex 0)) = orbitEdge 0 (unpackPerm 2652069 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (2,3)
  · decide
  · decide

lemma certEdge22_4 : orbitEdge 0 (certPerm22) = orbitEdge 0 (unpackPerm 2744637 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,0)
  · decide
  · decide

lemma certEdge22_5 : orbitEdge 0 (certPerm22 * Equiv.swap 0 (vertex 1)) = orbitEdge 0 (unpackPerm 2751840 (by decide)) := by
  apply concrete_orbitEdge_move (0,6) (1,0)
  · decide
  · decide

lemma certEdge22_6 : orbitEdge 0 (certPerm22 * Equiv.swap (vertex 0) (vertex 1)) = orbitEdge 0 (unpackPerm 2814371 (by decide)) := by
  apply concrete_orbitEdge_move (2,0) (0,0)
  · decide
  · decide

lemma certRow22 : boundaryHom (orbitFace 0 1 certPerm22) =
    (certAtom 32 + certAtom 44 + certAtom 47) - (certAtom 59 + certAtom 62 + certAtom 69) := by
  rw [orbitFace_boundary (by decide : (0 : Leaf) ≠ 1)]
  unfold orbitStripe
  rw [certEdge22_1, certEdge22_2, certEdge22_3, certEdge22_4, certEdge22_5, certEdge22_6]
  rfl

noncomputable def certPerm23 : Perm8 := unpackPerm 2754542 (by decide)

lemma certEdge23_1 : orbitEdge 1 (certPerm23) = orbitEdge 0 (unpackPerm 2649836 (by decide)) := by
  apply concrete_orbitEdge_move (1,1) (0,6)
  · decide
  · decide

lemma certEdge23_2 : orbitEdge 1 (certPerm23 * Equiv.swap 0 (vertex 0)) = orbitEdge 0 (unpackPerm 2645916 (by decide)) := by
  apply concrete_orbitEdge_move (2,3) (0,6)
  · decide
  · decide

lemma certEdge23_3 : orbitEdge 1 (certPerm23 * Equiv.swap (vertex 1) (vertex 0)) = orbitEdge 0 (unpackPerm 2637684 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,6)
  · decide
  · decide

lemma certEdge23_4 : orbitEdge 0 (certPerm23) = orbitEdge 0 (unpackPerm 2653469 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (2,0)
  · decide
  · decide

lemma certEdge23_5 : orbitEdge 0 (certPerm23 * Equiv.swap 0 (vertex 1)) = orbitEdge 0 (unpackPerm 2651950 (by decide)) := by
  apply concrete_orbitEdge_move (2,3) (2,0)
  · decide
  · decide

lemma certEdge23_6 : orbitEdge 0 (certPerm23 * Equiv.swap (vertex 0) (vertex 1)) = orbitEdge 0 (unpackPerm 2652979 (by decide)) := by
  apply concrete_orbitEdge_move (1,1) (2,0)
  · decide
  · decide

lemma certRow23 : boundaryHom (orbitFace 0 1 certPerm23) =
    (certAtom 43 + certAtom 39 + certAtom 27) - (certAtom 51 + certAtom 45 + certAtom 49) := by
  rw [orbitFace_boundary (by decide : (0 : Leaf) ≠ 1)]
  unfold orbitStripe
  rw [certEdge23_1, certEdge23_2, certEdge23_3, certEdge23_4, certEdge23_5, certEdge23_6]
  rfl

noncomputable def certPerm24 : Perm8 := unpackPerm 2754549 (by decide)

lemma certEdge24_1 : orbitEdge 1 (certPerm24) = orbitEdge 0 (unpackPerm 2649948 (by decide)) := by
  apply concrete_orbitEdge_move (1,1) (0,6)
  · decide
  · decide

lemma certEdge24_2 : orbitEdge 1 (certPerm24 * Equiv.swap 0 (vertex 0)) = orbitEdge 0 (unpackPerm 2645748 (by decide)) := by
  apply concrete_orbitEdge_move (2,3) (0,6)
  · decide
  · decide

lemma certEdge24_3 : orbitEdge 1 (certPerm24 * Equiv.swap (vertex 1) (vertex 0)) = orbitEdge 0 (unpackPerm 2637740 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (0,6)
  · decide
  · decide

lemma certEdge24_4 : orbitEdge 0 (certPerm24) = orbitEdge 0 (unpackPerm 2652958 (by decide)) := by
  apply concrete_orbitEdge_move (0,0) (2,0)
  · decide
  · decide

lemma certEdge24_5 : orbitEdge 0 (certPerm24 * Equiv.swap 0 (vertex 1)) = orbitEdge 0 (unpackPerm 2653483 (by decide)) := by
  apply concrete_orbitEdge_move (2,3) (2,0)
  · decide
  · decide

lemma certEdge24_6 : orbitEdge 0 (certPerm24 * Equiv.swap (vertex 0) (vertex 1)) = orbitEdge 0 (unpackPerm 2651957 (by decide)) := by
  apply concrete_orbitEdge_move (1,1) (2,0)
  · decide
  · decide

lemma certRow24 : boundaryHom (orbitFace 0 1 certPerm24) =
    (certAtom 44 + certAtom 38 + certAtom 28) - (certAtom 48 + certAtom 52 + certAtom 46) := by
  rw [orbitFace_boundary (by decide : (0 : Leaf) ≠ 1)]
  unfold orbitStripe
  rw [certEdge24_1, certEdge24_2, certEdge24_3, certEdge24_4, certEdge24_5, certEdge24_6]
  rfl

noncomputable def certW : Coefficients star 2 :=
  (-orbitFace 0 1 certPerm1) +
  (-orbitFace 0 1 certPerm2) +
  (orbitFace 0 1 certPerm3) +
  (orbitFace 0 1 certPerm4) +
  (orbitFace 0 1 certPerm5) +
  (-orbitFace 0 1 certPerm6) +
  (orbitFace 0 1 certPerm7) +
  (orbitFace 0 1 certPerm8) +
  (-orbitFace 0 1 certPerm9) +
  (-orbitFace 0 1 certPerm10) +
  (orbitFace 0 1 certPerm11) +
  (orbitFace 0 1 certPerm12) +
  (-orbitFace 0 1 certPerm13) +
  (orbitFace 0 1 certPerm14) +
  (-orbitFace 0 1 certPerm15) +
  (-orbitFace 0 1 certPerm16) +
  (orbitFace 0 1 certPerm17) +
  (orbitFace 0 1 certPerm18) +
  (-orbitFace 0 1 certPerm19) +
  (-orbitFace 0 1 certPerm20) +
  (-orbitFace 0 1 certPerm21) +
  (orbitFace 0 1 certPerm22) +
  (orbitFace 0 1 certPerm23) +
  (orbitFace 0 1 certPerm24)

noncomputable def certZ : Coefficients star 1 :=
  (1 : ℤ) • certAtom 0 +
  (1 : ℤ) • certAtom 1 +
  (1 : ℤ) • certAtom 2 +
  (1 : ℤ) • certAtom 3 +
  (1 : ℤ) • certAtom 4 +
  (1 : ℤ) • certAtom 5 +
  (-1 : ℤ) • certAtom 7 +
  (-1 : ℤ) • certAtom 8 +
  (-1 : ℤ) • certAtom 12 +
  (-1 : ℤ) • certAtom 13 +
  (-1 : ℤ) • certAtom 19 +
  (-1 : ℤ) • certAtom 23 +
  (1 : ℤ) • certAtom 25 +
  (1 : ℤ) • certAtom 26 +
  (1 : ℤ) • certAtom 27 +
  (1 : ℤ) • certAtom 28 +
  (1 : ℤ) • certAtom 31 +
  (1 : ℤ) • certAtom 32 +
  (-1 : ℤ) • certAtom 33 +
  (1 : ℤ) • certAtom 35 +
  (1 : ℤ) • certAtom 38 +
  (1 : ℤ) • certAtom 43 +
  (1 : ℤ) • certAtom 44 +
  (-1 : ℤ) • certAtom 45 +
  (-1 : ℤ) • certAtom 49 +
  (1 : ℤ) • certAtom 55 +
  (-1 : ℤ) • certAtom 59 +
  (-1 : ℤ) • certAtom 60 +
  (-1 : ℤ) • certAtom 61 +
  (-1 : ℤ) • certAtom 62 +
  (-1 : ℤ) • certAtom 63 +
  (-1 : ℤ) • certAtom 66 +
  (-1 : ℤ) • certAtom 67 +
  (-1 : ℤ) • certAtom 69

lemma certW_chain : certW ∈ chainGroup 2 :=
  ((chainGroup 2).add_mem ((chainGroup 2).add_mem ((chainGroup 2).add_mem ((chainGroup 2).add_mem ((chainGroup 2).add_mem ((chainGroup 2).add_mem ((chainGroup 2).add_mem ((chainGroup 2).add_mem ((chainGroup 2).add_mem ((chainGroup 2).add_mem ((chainGroup 2).add_mem ((chainGroup 2).add_mem ((chainGroup 2).add_mem ((chainGroup 2).add_mem ((chainGroup 2).add_mem ((chainGroup 2).add_mem ((chainGroup 2).add_mem ((chainGroup 2).add_mem ((chainGroup 2).add_mem ((chainGroup 2).add_mem ((chainGroup 2).add_mem ((chainGroup 2).add_mem ((chainGroup 2).add_mem ((chainGroup 2).neg_mem (orbitFace_chain 0 1 certPerm1)) ((chainGroup 2).neg_mem (orbitFace_chain 0 1 certPerm2))) (orbitFace_chain 0 1 certPerm3)) (orbitFace_chain 0 1 certPerm4)) (orbitFace_chain 0 1 certPerm5)) ((chainGroup 2).neg_mem (orbitFace_chain 0 1 certPerm6))) (orbitFace_chain 0 1 certPerm7)) (orbitFace_chain 0 1 certPerm8)) ((chainGroup 2).neg_mem (orbitFace_chain 0 1 certPerm9))) ((chainGroup 2).neg_mem (orbitFace_chain 0 1 certPerm10))) (orbitFace_chain 0 1 certPerm11)) (orbitFace_chain 0 1 certPerm12)) ((chainGroup 2).neg_mem (orbitFace_chain 0 1 certPerm13))) (orbitFace_chain 0 1 certPerm14)) ((chainGroup 2).neg_mem (orbitFace_chain 0 1 certPerm15))) ((chainGroup 2).neg_mem (orbitFace_chain 0 1 certPerm16))) (orbitFace_chain 0 1 certPerm17)) (orbitFace_chain 0 1 certPerm18)) ((chainGroup 2).neg_mem (orbitFace_chain 0 1 certPerm19))) ((chainGroup 2).neg_mem (orbitFace_chain 0 1 certPerm20))) ((chainGroup 2).neg_mem (orbitFace_chain 0 1 certPerm21))) (orbitFace_chain 0 1 certPerm22)) (orbitFace_chain 0 1 certPerm23)) (orbitFace_chain 0 1 certPerm24))

lemma certificate_even {A : Type*} [AddCommGroup A] (f : ℕ → A) :
    -((f 15 + f 62 + f 8) - (f 4 + f 28 + f 11)) +
    -((f 11 + f 61 + f 6) - (f 5 + f 29 + f 3)) +
    ((f 0 + f 55 + f 14) - (f 7 + f 33 + f 23)) +
    ((f 1 + f 65 + f 21) - (f 12 + f 34 + f 21)) +
    ((f 7 + f 68 + f 6) - (f 12 + f 36 + f 23)) +
    -((f 13 + f 64 + f 17) - (f 12 + f 37 + f 18)) +
    ((f 5 + f 58 + f 3) - (f 8 + f 39 + f 14)) +
    ((f 0 + f 53 + f 17) - (f 13 + f 40 + f 9)) +
    -((f 10 + f 63 + f 7) - (f 10 + f 41 + f 1)) +
    -((f 12 + f 60 + f 20) - (f 2 + f 42 + f 20)) +
    ((f 9 + f 57 + f 2) - (f 18 + f 45 + f 7)) +
    ((f 4 + f 54 + f 16) - (f 19 + f 47 + f 16)) +
    -((f 22 + f 66 + f 19) - (f 22 + f 50 + f 15)) +
    ((f 40 + f 24 + f 31) - (f 37 + f 33 + f 24)) +
    -((f 29 + f 41 + f 49) - (f 36 + f 32 + f 26)) +
    -((f 30 + f 42 + f 50) - (f 35 + f 30 + f 25)) +
    ((f 31 + f 43 + f 46) - (f 53 + f 58 + f 67)) +
    ((f 56 + f 55 + f 64) - (f 56 + f 57 + f 68)) +
    -((f 59 + f 60 + f 66) - (f 27 + f 52 + f 35)) +
    -((f 61 + f 63 + f 67) - (f 26 + f 51 + f 34)) +
    -((f 54 + f 65 + f 69) - (f 25 + f 48 + f 38)) +
    ((f 32 + f 44 + f 47) - (f 59 + f 62 + f 69)) +
    ((f 43 + f 39 + f 27) - (f 51 + f 45 + f 49)) +
    ((f 44 + f 38 + f 28) - (f 48 + f 52 + f 46)) = (2 : ℕ) • (
      (1 : ℤ) • f 0 +
      (1 : ℤ) • f 1 +
      (1 : ℤ) • f 2 +
      (1 : ℤ) • f 3 +
      (1 : ℤ) • f 4 +
      (1 : ℤ) • f 5 +
      (-1 : ℤ) • f 7 +
      (-1 : ℤ) • f 8 +
      (-1 : ℤ) • f 12 +
      (-1 : ℤ) • f 13 +
      (-1 : ℤ) • f 19 +
      (-1 : ℤ) • f 23 +
      (1 : ℤ) • f 25 +
      (1 : ℤ) • f 26 +
      (1 : ℤ) • f 27 +
      (1 : ℤ) • f 28 +
      (1 : ℤ) • f 31 +
      (1 : ℤ) • f 32 +
      (-1 : ℤ) • f 33 +
      (1 : ℤ) • f 35 +
      (1 : ℤ) • f 38 +
      (1 : ℤ) • f 43 +
      (1 : ℤ) • f 44 +
      (-1 : ℤ) • f 45 +
      (-1 : ℤ) • f 49 +
      (1 : ℤ) • f 55 +
      (-1 : ℤ) • f 59 +
      (-1 : ℤ) • f 60 +
      (-1 : ℤ) • f 61 +
      (-1 : ℤ) • f 62 +
      (-1 : ℤ) • f 63 +
      (-1 : ℤ) • f 66 +
      (-1 : ℤ) • f 67 +
      (-1 : ℤ) • f 69) := by
  abel

lemma cert_boundary : boundaryHom certW = (2 : ℕ) • certZ := by
  unfold certW certZ
  simp only [map_add, map_neg, certRow1, certRow2, certRow3, certRow4, certRow5, certRow6, certRow7, certRow8, certRow9, certRow10, certRow11, certRow12, certRow13, certRow14, certRow15, certRow16, certRow17, certRow18, certRow19, certRow20, certRow21, certRow22, certRow23, certRow24]
  exact certificate_even certAtom

lemma cert_pairing : pairing certZ = 1 := by
  unfold certZ
  simp only [map_add, map_zsmul, certAtom, pairing_orbitEdge]
  decide

lemma two_cancel {i : ℕ} {c d : Coefficients star i}
    (h : (2 : ℕ) • c = (2 : ℕ) • d) : c = d := by
  funext F p
  have he := congrArg (fun v : Coefficients star i => v F p) h
  change (2 : ℕ) • c F p = (2 : ℕ) • d F p at he
  simp only [two_nsmul] at he
  omega

lemma certZ_chain : IsChain certZ := by
  have h := boundary_isChain (show IsChain certW from certW_chain)
  change IsChain (boundaryHom certW) at h
  rw [cert_boundary] at h
  intro F p q hq
  have he := h F p q hq
  change (2 : ℕ) • certZ F (p*q) = (2 : ℕ) • certZ F p at he
  simp only [two_nsmul] at he
  omega

lemma certZ_cycle : boundary certZ = 0 := by
  have h := congrArg (boundaryHom (i := 0)) cert_boundary
  change boundary (boundary certW) = boundaryHom ((2 : ℕ) • certZ) at h
  rw [boundary_boundary_two, map_nsmul] at h
  apply two_cancel
  have h' : (2 : ℕ) • boundary certZ = 0 := h.symm
  simpa only [nsmul_zero] using h'

lemma star_torsion : HasTwoTorsion star := by
  refine ⟨certZ,certZ_chain,certZ_cycle,⟨certW,certW_chain,cert_boundary⟩,?_⟩
  rintro ⟨w,hw,he⟩
  have h := pairing_boundary hw
  change boundaryHom w = certZ at he
  rw [he,cert_pairing] at h
  exact (by decide : (1 : ZMod 2) ≠ 0) h

end StarCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1911_13297.main) := by
  intro h
  exact ((h 8 StarCounterexample.star).mpr StarCounterexample.star_torsion)
    StarCounterexample.star_planar
