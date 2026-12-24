import OMAReductions.R_mo_420865_R1

namespace OMA.P_mo_420865_R1_H1

open Finset Multiset

abbrev Sym (n : ℕ) := Equiv.Perm (Fin n)

/-! ### Cycle partitions and partition weights -/

def cyclePart {n : ℕ} (g : Sym n) : n.Partition where
  parts := g.cycleType + Multiset.replicate (n - g.support.card) 1
  parts_pos := by
    intro k hk
    rcases Multiset.mem_add.mp hk with hk | hk
    · exact lt_trans zero_lt_one (Equiv.Perm.one_lt_of_mem_cycleType hk)
    · rw [Multiset.eq_of_mem_replicate hk]
      exact zero_lt_one
  parts_sum := by
    have hg : g.support.card ≤ n := by simpa using g.support.card_le_univ
    simp [Equiv.Perm.sum_cycleType, Nat.add_sub_of_le hg]

lemma cyclePart_eq_iff {n : ℕ} {g h : Sym n} :
    cyclePart g = cyclePart h ↔ IsConj g h := by
  rw [Equiv.Perm.isConj_iff_cycleType_eq, Nat.Partition.ext_iff]
  constructor
  · intro he
    have hf (a : Sym n) : (cyclePart a).parts.filter (fun k ↦ 2 ≤ k) = a.cycleType := by
      change (a.cycleType + Multiset.replicate (n - a.support.card) 1).filter (fun k ↦ 2 ≤ k) = _
      rw [Multiset.filter_add,
        Multiset.filter_eq_self.mpr fun _ ↦ Equiv.Perm.two_le_of_mem_cycleType,
        Multiset.filter_eq_nil.mpr, add_zero]
      intro k hk
      rw [Multiset.eq_of_mem_replicate hk]
      decide
    rw [← hf g, ← hf h, he]
  · intro he
    change g.cycleType + Multiset.replicate (n - g.support.card) 1 =
      h.cycleType + Multiset.replicate (n - h.support.card) 1
    rw [← Equiv.Perm.sum_cycleType, ← Equiv.Perm.sum_cycleType, he]

lemma cyclePart_inv {n : ℕ} (g : Sym n) : cyclePart g⁻¹ = cyclePart g := by
  apply Nat.Partition.ext
  change g⁻¹.cycleType + Multiset.replicate (n - g⁻¹.support.card) 1 =
    g.cycleType + Multiset.replicate (n - g.support.card) 1
  rw [Equiv.Perm.cycleType_inv, Equiv.Perm.support_inv]

lemma cyclePart_surjective (n : ℕ) : Function.Surjective (cyclePart (n := n)) := by
  intro p
  let q := p.parts.filter (fun k ↦ 2 ≤ k)
  let r := p.parts.filter (fun k ↦ ¬ 2 ≤ k)
  have he : q + r = p.parts := Multiset.filter_add_not _ _
  have hs : q.sum + r.sum = n := by
    simpa only [Multiset.sum_add, p.parts_sum] using congrArg Multiset.sum he
  have hr : r = Multiset.replicate r.card 1 := by
    refine Multiset.eq_replicate_of_mem fun k hk ↦ ?_
    have hk' := Multiset.mem_filter.mp hk
    have := p.parts_pos hk'.1
    omega
  have hrs : r.sum = r.card := by rw [hr]; simp
  have hq : q.sum ≤ Fintype.card (Fin n) := by simp; omega
  obtain ⟨g, hg⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n)).mpr
    ⟨hq, fun _ hk ↦ (Multiset.mem_filter.mp hk).2⟩
  have hsupport : g.support.card = q.sum := by rw [← Equiv.Perm.sum_cycleType, hg]
  have hrc : n - g.support.card = r.card := by omega
  refine ⟨g, Nat.Partition.ext ?_⟩
  change g.cycleType + Multiset.replicate (n - g.support.card) 1 = p.parts
  rw [hg, hrc, ← hr, he]

def rowLen {n : ℕ} (p : n.Partition) (i : ℕ) : ℕ :=
  (p.parts.sort (· ≥ ·))[i]?.getD 0

noncomputable def partWeight {n : ℕ} (p : n.Partition) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ rowLen p i + (n - 1 - i))

lemma partWeight_apply {n : ℕ} (p : n.Partition) (i : Fin n) :
    partWeight p i = rowLen p i + (n - 1 - i) := rfl

lemma card_le_sum_of_pos (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) : s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.card_cons, Multiset.sum_cons]
    have ha : 0 < a := hs a (Multiset.mem_cons_self a t)
    have ht : t.card ≤ t.sum := ih (fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))
    omega

lemma parts_card_le {n : ℕ} (p : n.Partition) : p.parts.card ≤ n := by
  simpa [p.parts_sum] using card_le_sum_of_pos p.parts (fun _ hx ↦ p.parts_pos hx)

lemma sum_list_getElem?_getD (l : List ℕ) :
    ∑ i ∈ Finset.range l.length, l[i]?.getD 0 = l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
    simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
    rw [ih, add_comm]

lemma sum_rowLen {n : ℕ} (p : n.Partition) : ∑ i : Fin n, rowLen p i = n := by
  set l := p.parts.sort (· ≥ ·)
  have hlen : l.length ≤ n := by
    simpa [l, Multiset.length_sort] using parts_card_le p
  have hsum_l : l.sum = n := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
  calc ∑ i : Fin n, rowLen p i
      = ∑ i ∈ Finset.range n, l[i]?.getD 0 :=
        Fin.sum_univ_eq_sum_range (fun i ↦ l[i]?.getD 0) n
    _ = ∑ i ∈ Finset.range l.length, l[i]?.getD 0 +
          ∑ i ∈ Finset.Ico l.length n, l[i]?.getD 0 :=
        (Finset.sum_range_add_sum_Ico _ hlen).symm
    _ = ∑ i ∈ Finset.range l.length, l[i]?.getD 0 + 0 := by
        congr 1
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_Ico] at hi
        rw [List.getElem?_eq_none hi.1]
        rfl
    _ = l.sum := by rw [add_zero, sum_list_getElem?_getD]
    _ = n := hsum_l

lemma rowLen_antitone {n : ℕ} (p : n.Partition) {i j : ℕ} (hij : i ≤ j) :
    rowLen p j ≤ rowLen p i := by
  set l := p.parts.sort (· ≥ ·)
  have hsort : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort p.parts (· ≥ ·)
  by_cases hj : j < l.length
  · have hi : i < l.length := lt_of_le_of_lt hij hj
    simp only [rowLen, l, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Option.getD_some]
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsort i j hi hj hlt
  · simp only [rowLen, l, List.getElem?_eq_none (not_lt.mp hj), Option.getD_none]
    exact Nat.zero_le _

lemma partWeight_strictAnti {n : ℕ} (p : n.Partition) :
    StrictAnti (fun i : Fin n ↦ partWeight p i) := by
  intro i j hij
  simp only [partWeight_apply]
  have h1 : rowLen p j ≤ rowLen p i := rowLen_antitone p hij.le
  have h2 : n - 1 - (j : ℕ) < n - 1 - (i : ℕ) := by omega
  omega

lemma partWeight_injective (n : ℕ) : Function.Injective (partWeight (n := n)) := by
  intro p q hpq
  have hrow : ∀ i : Fin n, rowLen p i = rowLen q i := by
    intro i
    have h := congrArg (fun f : Fin n →₀ ℕ ↦ f i) hpq
    simp only [partWeight_apply] at h
    omega
  set lp := p.parts.sort (· ≥ ·)
  set lq := q.parts.sort (· ≥ ·)
  have hlp : lp.length ≤ n := by simpa [lp, Multiset.length_sort] using parts_card_le p
  have hlq : lq.length ≤ n := by simpa [lq, Multiset.length_sort] using parts_card_le q
  have hpos_p : ∀ x ∈ lp, 0 < x := by
    intro x hx
    exact p.parts_pos ((Multiset.mem_sort _).mp hx)
  have hpos_q : ∀ x ∈ lq, 0 < x := by
    intro x hx
    exact q.parts_pos ((Multiset.mem_sort _).mp hx)
  have hget : ∀ i : ℕ, lp[i]? = lq[i]? := by
    intro i
    by_cases hi : i < n
    · have h := hrow ⟨i, hi⟩
      change lp[i]?.getD 0 = lq[i]?.getD 0 at h
      cases hp : lp[i]? with
      | none =>
        cases hq : lq[i]? with
        | none => rfl
        | some b =>
          have hb : 0 < b := hpos_q b (List.mem_of_getElem? hq)
          simp [hp, hq] at h; omega
      | some a =>
        cases hq : lq[i]? with
        | none =>
          have ha : 0 < a := hpos_p a (List.mem_of_getElem? hp)
          simp [hp, hq] at h; omega
        | some b =>
          simp [hp, hq] at h
          rw [h]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hlist : lp = lq := List.ext_getElem? hget
  apply Nat.Partition.ext
  rw [← Multiset.sort_eq (s := p.parts) (r := (· ≥ ·)),
    ← Multiset.sort_eq (s := q.parts) (r := (· ≥ ·))]
  change (lp : Multiset ℕ) = (lq : Multiset ℕ)
  rw [hlist]

noncomputable def vandermondePoly (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (MvPolynomial.X i - MvPolynomial.X j)

noncomputable def powerSumPoly {n : ℕ} (cycles : n.Partition) : MvPolynomial (Fin n) ℤ :=
  (cycles.parts.map (fun k ↦ ∑ i : Fin n, MvPolynomial.X i ^ k)).prod

noncomputable def chi {n : ℕ} (shape cycles : n.Partition) : ℤ :=
  MvPolynomial.coeff (partWeight shape) (vandermondePoly n * powerSumPoly cycles)

lemma mvPoly_coeff_finset_sum {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) (d : σ →₀ ℕ) :
    MvPolynomial.coeff d (∑ i ∈ s, f i) = ∑ i ∈ s, MvPolynomial.coeff d (f i) := by
  simpa only [MvPolynomial.lcoeff_apply] using map_sum (MvPolynomial.lcoeff R d) f s

lemma mvPoly_prod_monomial {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → σ →₀ ℕ) (a : ι → R) :
    ∏ i ∈ s, MvPolynomial.monomial (f i) (a i) =
      MvPolynomial.monomial (∑ i ∈ s, f i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, ih, MvPolynomial.monomial_mul, Finset.sum_insert hx,
      Finset.prod_insert hx]

/-! ### Step 1: Permutation representations and characters -/

abbrev Colorings {n : ℕ} (α : Fin n →₀ ℕ) : Type :=
  {f : Fin n → Fin n // ∀ i : Fin n, (Finset.univ.filter (fun x ↦ f x = i)).card = α i}

instance {n : ℕ} (α : Fin n →₀ ℕ) : MulAction (Sym n) (Colorings α) where
  smul g f := ⟨fun x ↦ f.1 (g⁻¹ x), fun i ↦ by
    rw [← f.2 i]
    refine Finset.card_bij (fun x _ ↦ g⁻¹ x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
    · intro x _ y _ hxy
      exact g⁻¹.injective hxy
    · intro y hy
      refine ⟨g y, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      simpa using hy⟩
  one_smul f := by ext x; rfl
  mul_smul g h f := by ext x; rfl

noncomputable def permRep {G X : Type*} [Group G] [MulAction G X] :
    Representation ℂ G (X → ℂ) where
  toFun g :=
    { toFun := fun v x ↦ v (g⁻¹ • x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext v x; simp
  map_mul' g h := by ext v x; simp [mul_smul]

lemma permRep_character {G X : Type*} [Group G] [Fintype X] [DecidableEq X] [MulAction G X]
    (g : G) :
    (permRep (G := G) (X := X)).character g =
      (Fintype.card (MulAction.fixedBy X g) : ℂ) := by
  classical
  let b := Pi.basisFun ℂ X
  change LinearMap.trace ℂ (X → ℂ) (permRep g) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hterm (x : X) :
      (b.repr (permRep g (b x))) x = if g • x = x then (1 : ℂ) else 0 := by
    simp only [b, Pi.basisFun_repr, Pi.basisFun_apply, permRep, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
    have hiff : g⁻¹ • x = x ↔ g • x = x := inv_smul_eq_iff.trans eq_comm
    simp [hiff]
  simp_rw [hterm]
  rw [Finset.sum_boole, Fintype.card_subtype]
  rfl

noncomputable def psi {n : ℕ} (α : Fin n →₀ ℕ) (g : Sym n) : ℕ :=
  Fintype.card (MulAction.fixedBy (Colorings α) g)

lemma psi_inv {n : ℕ} (α : Fin n →₀ ℕ) (g : Sym n) : psi α g⁻¹ = psi α g := by
  unfold psi
  refine Fintype.card_congr ?_
  refine Equiv.subtypeEquivRight fun f ↦ ?_
  change g⁻¹ • f = f ↔ g • f = f
  exact inv_smul_eq_iff.trans eq_comm

abbrev Orbits {n : ℕ} (g : Sym n) : Type :=
  {c : Sym n // c ∈ g.cycleFactorsFinset} ⊕ {x : Fin n // x ∉ g.support}

def orbLen {n : ℕ} (g : Sym n) : Orbits g → ℕ
  | Sum.inl c => c.1.support.card
  | Sum.inr _ => 1

def orbOf {n : ℕ} (g : Sym n) (x : Fin n) : Orbits g :=
  if hx : x ∈ g.support then
    Sum.inl ⟨g.cycleOf x, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx⟩
  else
    Sum.inr ⟨x, hx⟩

lemma orbOf_apply_self {n : ℕ} (g : Sym n) (x : Fin n) : orbOf g (g x) = orbOf g x := by
  unfold orbOf
  have hmem : g x ∈ g.support ↔ x ∈ g.support := by
    simp only [Equiv.Perm.mem_support, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  by_cases hx : x ∈ g.support
  · rw [dif_pos (hmem.mpr hx), dif_pos hx]
    congr 1
    apply Subtype.ext
    exact Equiv.Perm.cycleOf_self_apply g x
  · rw [dif_neg (mt hmem.mp hx), dif_neg hx]
    congr 1
    apply Subtype.ext
    exact Equiv.Perm.notMem_support.mp hx

lemma card_orbOf_fiber {n : ℕ} (g : Sym n) (o : Orbits g) :
    (Finset.univ.filter (fun x : Fin n ↦ orbOf g x = o)).card = orbLen g o := by
  cases o with
  | inl c =>
    have hEq : Finset.univ.filter (fun x : Fin n ↦ orbOf g x = Sum.inl c) = c.1.support := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hc := Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2
      constructor
      · intro h
        unfold orbOf at h
        split_ifs at h with hx
        simp only [Sum.inl.injEq] at h
        have hval : g.cycleOf x = c.1 := congrArg Subtype.val h
        rw [← hval, Equiv.Perm.mem_support_cycleOf_iff]
        exact ⟨Equiv.Perm.SameCycle.rfl, hx⟩
      · intro hx
        have hgx : g x ≠ x := by
          have := hc.2 x hx
          rwa [← this, ← Equiv.Perm.mem_support]
        unfold orbOf
        rw [dif_pos (Equiv.Perm.mem_support.mpr hgx)]
        simp only [Sum.inl.injEq]
        apply Subtype.ext
        exact (Equiv.Perm.cycle_is_cycleOf hx c.2).symm
    rw [hEq]
    rfl
  | inr x =>
    have hEq : Finset.univ.filter (fun y : Fin n ↦ orbOf g y = Sum.inr x) = {x.1} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      unfold orbOf
      split_ifs with hy
      · constructor
        · intro h; exact absurd h (by simp)
        · rintro rfl; exact absurd hy x.2
      · simp only [Sum.inr.injEq, Subtype.ext_iff]
    rw [hEq, Finset.card_singleton]
    rfl

lemma powerSumPoly_cyclePart {n : ℕ} (g : Sym n) :
    powerSumPoly (cyclePart g) =
      ∏ o : Orbits g, ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ orbLen g o := by
  unfold powerSumPoly
  change ((g.cycleType + Multiset.replicate (n - g.support.card) 1).map _).prod = _
  rw [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate]
  rw [Fintype.prod_sum_type]
  congr 1
  · rw [Equiv.Perm.cycleType_def, Multiset.map_map]
    change (∏ c ∈ g.cycleFactorsFinset, ∑ i : Fin n,
        (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ c.support.card) = _
    rw [← Finset.prod_coe_sort g.cycleFactorsFinset]
    rfl
  · have hcard : Fintype.card {x : Fin n // x ∉ g.support} = n - g.support.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      congr 1
      exact Fintype.card_coe g.support
    simp only [orbLen, Finset.prod_const, Finset.card_univ, hcard]

lemma apply_eq_of_sameCycle {n : ℕ} {g : Sym n} {f : Fin n → Fin n}
    (hinv : ∀ x, f (g x) = f x) {x y : Fin n} (h : g.SameCycle x y) : f x = f y := by
  obtain ⟨k, rfl⟩ := h
  have hinv' : ∀ z, f (g⁻¹ z) = f z := fun z ↦ by simpa using (hinv (g⁻¹ z)).symm
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hinv, ih]
  | pred k ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv', ih]

lemma coeff_powerSumPoly {n : ℕ} (α : Fin n →₀ ℕ) (g : Sym n) :
    MvPolynomial.coeff α (powerSumPoly (cyclePart g)) = (psi α g : ℤ) := by
  classical
  rw [powerSumPoly_cyclePart, Fintype.prod_sum, mvPoly_coeff_finset_sum]
  have hmon (col : Orbits g → Fin n) :
      (∏ o : Orbits g, (MvPolynomial.X (col o) : MvPolynomial (Fin n) ℤ) ^ orbLen g o) =
        MvPolynomial.monomial (∑ o : Orbits g, Finsupp.single (col o) (orbLen g o)) 1 := by
    have h1 (o : Orbits g) :
        (MvPolynomial.X (col o) : MvPolynomial (Fin n) ℤ) ^ orbLen g o =
          MvPolynomial.monomial (Finsupp.single (col o) (orbLen g o)) 1 := by
      rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
        mul_one]
    simp_rw [h1]
    rw [mvPoly_prod_monomial]
    simp
  simp_rw [hmon, MvPolynomial.coeff_monomial]
  rw [Finset.sum_boole]
  norm_cast
  unfold psi
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr ?_
  have hfiber_sum (col : Orbits g → Fin n) (i : Fin n) :
      (Finset.univ.filter (fun x : Fin n ↦ col (orbOf g x) = i)).card =
        (∑ o : Orbits g, Finsupp.single (col o) (orbLen g o)) i := by
    rw [Finsupp.finsetSum_apply]
    simp_rw [Finsupp.single_apply]
    rw [← Finset.sum_filter (p := fun o : Orbits g ↦ col o = i)]
    simp_rw [← card_orbOf_fiber g]
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h ↦ ⟨orbOf g x, h, rfl⟩, fun ⟨o, ho, hx⟩ ↦ hx ▸ ho⟩
    · intro o₁ _ o₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      exact hne (hx₁.symm.trans hx₂)
  refine
    { toFun := fun ⟨col, hcol⟩ ↦
        ⟨⟨fun x ↦ col (orbOf g x), fun i ↦ by
            rw [hfiber_sum col i, hcol]⟩,
          by
            apply Subtype.ext
            funext x
            change col (orbOf g (g⁻¹ x)) = col (orbOf g x)
            have h := orbOf_apply_self g (g⁻¹ x)
            simpa using congrArg col h.symm⟩
      invFun := fun ⟨f, hf⟩ ↦
        ⟨fun o ↦
          match o with
          | Sum.inl c =>
            let hc := Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2
            f.1 (hc.1.nonempty_support.choose)
          | Sum.inr x => f.1 x.1,
         by
          have hinv : ∀ x, f.1 (g x) = f.1 x := by
            intro x
            have h := congrArg (fun a : Colorings α ↦ a.1 (g x)) hf
            change f.1 (g⁻¹ (g x)) = f.1 (g x) at h
            simpa using h.symm
          have hcol_eq : ∀ x : Fin n,
              (match orbOf g x with
                | Sum.inl c =>
                  let hc := Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2
                  f.1 (hc.1.nonempty_support.choose)
                | Sum.inr y => f.1 y.1) = f.1 x := by
            intro x
            unfold orbOf
            split_ifs with hx
            · dsimp only
              set c : {c : Sym n // c ∈ g.cycleFactorsFinset} :=
                ⟨g.cycleOf x, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx⟩
              have hc := Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2
              have hmem : hc.1.nonempty_support.choose ∈ (g.cycleOf x).support :=
                hc.1.nonempty_support.choose_spec
              have hsc := (Equiv.Perm.mem_support_cycleOf_iff.mp hmem).1
              exact (apply_eq_of_sameCycle hinv hsc).symm
            · rfl
          ext i
          rw [← hfiber_sum]
          simp_rw [hcol_eq]
          exact f.2 i⟩
      left_inv := by
        rintro ⟨col, hcol⟩
        apply Subtype.ext
        funext o
        cases o with
        | inl c =>
          dsimp only
          have hc := Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2
          have hmem : hc.1.nonempty_support.choose ∈ c.1.support :=
            hc.1.nonempty_support.choose_spec
          have hgx : g (hc.1.nonempty_support.choose) ≠ hc.1.nonempty_support.choose := by
            have := hc.2 _ hmem
            rwa [← this, ← Equiv.Perm.mem_support]
          have horb : orbOf g (hc.1.nonempty_support.choose) = Sum.inl c := by
            unfold orbOf
            rw [dif_pos (Equiv.Perm.mem_support.mpr hgx)]
            congr 1
            apply Subtype.ext
            exact (Equiv.Perm.cycle_is_cycleOf hmem c.2).symm
          rw [horb]
        | inr x =>
          dsimp only
          have horb : orbOf g x.1 = Sum.inr x := by
            unfold orbOf
            rw [dif_neg x.2]
          rw [horb]
      right_inv := by
        rintro ⟨f, hf⟩
        apply Subtype.ext
        apply Subtype.ext
        funext x
        have hinv : ∀ y, f.1 (g y) = f.1 y := by
          intro y
          have h := congrArg (fun a : Colorings α ↦ a.1 (g y)) hf
          change f.1 (g⁻¹ (g y)) = f.1 (g y) at h
          simpa using h.symm
        dsimp only
        unfold orbOf
        split_ifs with hx
        · dsimp only
          set c : {c : Sym n // c ∈ g.cycleFactorsFinset} :=
            ⟨g.cycleOf x, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx⟩
          have hc := Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2
          have hmem : hc.1.nonempty_support.choose ∈ (g.cycleOf x).support :=
            hc.1.nonempty_support.choose_spec
          exact (apply_eq_of_sameCycle hinv (Equiv.Perm.mem_support_cycleOf_iff.mp hmem).1).symm
        · rfl }

/-! ### Step 2: Vandermonde expansion and integrality of inner products -/

noncomputable def deltaPerm {n : ℕ} (σ : Sym n) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ n - 1 - (σ i).val)

lemma deltaPerm_apply {n : ℕ} (σ : Sym n) (i : Fin n) :
    deltaPerm σ i = n - 1 - (σ i).val := rfl

lemma sum_deltaPerm {n : ℕ} (σ : Sym n) :
    ∑ i : Fin n, deltaPerm σ i = ∑ i : Fin n, (n - 1 - i.val) := by
  simp only [deltaPerm_apply]
  exact Equiv.sum_comp σ (fun j : Fin n ↦ n - 1 - j.val)

lemma sum_partWeight_sub_deltaPerm {n : ℕ} (p : n.Partition) (σ : Sym n)
    (h : deltaPerm σ ≤ partWeight p) :
    ∑ i : Fin n, (partWeight p - deltaPerm σ) i = n := by
  have h1 : ∀ i : Fin n, (partWeight p - deltaPerm σ) i + deltaPerm σ i = partWeight p i := by
    intro i
    simp only [Finsupp.tsub_apply]
    exact Nat.sub_add_cancel (h i)
  have h2 : ∑ i : Fin n, ((partWeight p - deltaPerm σ) i + deltaPerm σ i) =
      ∑ i : Fin n, partWeight p i :=
    Finset.sum_congr rfl (fun i _ ↦ h1 i)
  rw [Finset.sum_add_distrib, sum_deltaPerm] at h2
  have h3 : ∑ i : Fin n, partWeight p i = n + ∑ i : Fin n, (n - 1 - i.val) := by
    simp_rw [partWeight_apply, Finset.sum_add_distrib, sum_rowLen]
  omega

lemma prod_sub_eq_det_rev_vandermonde {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (v i - v j)) =
      (Matrix.of fun i j : Fin n ↦ v i ^ (n - 1 - j.val)).det := by
  have hM : (Matrix.of fun i j : Fin n ↦ v i ^ (n - 1 - j.val)) =
      Matrix.reindex Fin.revPerm Fin.revPerm (Matrix.vandermonde (v ∘ Fin.rev)) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.vandermonde_apply, Function.comp_apply, Fin.revPerm_symm, Fin.revPerm_apply,
      Fin.rev_rev, Fin.val_rev]
    congr 1
    omega
  rw [hM, Matrix.det_reindex_self, Matrix.det_vandermonde]
  have hIoi (i : Fin n) : Finset.univ.filter (i < ·) = Finset.Ioi i := by
    ext j; simp
  simp_rw [hIoi]
  rw [Finset.prod_sigma', Finset.prod_sigma']
  refine Finset.prod_bij (fun p _ ↦ ⟨Fin.rev p.2, Fin.rev p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp ⊢
    exact Fin.rev_lt_rev.mpr hp
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    exact Sigma.ext (Fin.rev_injective h.2) (heq_of_eq (Fin.rev_injective h.1))
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp
    refine ⟨⟨Fin.rev j, Fin.rev i⟩, ?_, by simp⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and]
    exact Fin.rev_lt_rev.mpr hp
  · rintro ⟨i, j⟩ _
    simp

lemma vandermondePoly_eq_sum (n : ℕ) :
    vandermondePoly n =
      ∑ σ : Sym n, (Equiv.Perm.sign σ : ℤ) • MvPolynomial.monomial (deltaPerm σ) 1 := by
  unfold vandermondePoly
  rw [prod_sub_eq_det_rev_vandermonde, Matrix.det_apply]
  refine Fintype.sum_equiv (Equiv.inv (Sym n)) _ _ fun σ ↦ ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, Matrix.of_apply]
  congr 1
  have hprod : (∏ i : Fin n, (MvPolynomial.X (σ i) : MvPolynomial (Fin n) ℤ) ^ (n - 1 - i.val)) =
      ∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) ℤ) ^ (n - 1 - (σ⁻¹ j).val) := by
    refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
    simp
  rw [hprod]
  have h1 (j : Fin n) :
      (MvPolynomial.X j : MvPolynomial (Fin n) ℤ) ^ (n - 1 - (σ⁻¹ j).val) =
        MvPolynomial.monomial (Finsupp.single j (n - 1 - (σ⁻¹ j).val)) 1 := by
    rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  simp_rw [h1]
  rw [mvPoly_prod_monomial, Finset.prod_const_one]
  apply congrArg (fun d ↦ MvPolynomial.monomial d (1 : ℤ))
  ext j
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, deltaPerm_apply]

lemma coeff_monomial_one_mul {σ R : Type*} [CommSemiring R] (d w : σ →₀ ℕ)
    (F : MvPolynomial σ R) :
    MvPolynomial.coeff w (MvPolynomial.monomial d 1 * F) =
      if d ≤ w then MvPolynomial.coeff (w - d) F else 0 := by
  rw [← MvPolynomial.coeff_coe, MvPolynomial.coe_mul, MvPolynomial.coe_monomial,
    MvPowerSeries.coeff_monomial_mul]
  simp

lemma chi_eq_sum_psi {n : ℕ} (shape : n.Partition) (g : Sym n) :
    chi shape (cyclePart g) =
      ∑ σ : Sym n,
        if deltaPerm σ ≤ partWeight shape then
          (Equiv.Perm.sign σ : ℤ) * (psi (partWeight shape - deltaPerm σ) g : ℤ)
        else 0 := by
  unfold chi
  rw [vandermondePoly_eq_sum, Finset.sum_mul, mvPoly_coeff_finset_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [smul_mul_assoc, MvPolynomial.coeff_smul, coeff_monomial_one_mul]
  split_ifs with h
  · rw [coeff_powerSumPoly, smul_eq_mul]
  · simp

lemma inner_char_psi_eq_nat {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (Sym n) V) (α : Fin n →₀ ℕ) :
    ∃ m : ℕ, (Fintype.card (Sym n) : ℂ)⁻¹ *
        ∑ g : Sym n, ρ.character g * (psi α g : ℂ) = (m : ℂ) := by
  have hne : (Nat.card (Sym n) : ℂ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let _ : Invertible (Nat.card (Sym n) : ℂ) := invertibleOfNonzero hne
  refine ⟨Module.finrank ℂ (Representation.IntertwiningMap (permRep (G := Sym n) (X := Colorings α)) ρ), ?_⟩
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank
    (permRep (G := Sym n) (X := Colorings α)) ρ
  rw [Nat.card_eq_fintype_card] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [permRep_character]
  congr 1
  exact congrArg (Nat.cast (R := ℂ)) (psi_inv α g).symm

lemma inner_char_chi_eq_int {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (Sym n) V) (shape : n.Partition) :
    ∃ k : ℤ, (Fintype.card (Sym n) : ℂ)⁻¹ *
        ∑ g : Sym n, ρ.character g * (chi shape (cyclePart g) : ℂ) = (k : ℂ) := by
  choose m hm using fun α : Fin n →₀ ℕ ↦ inner_char_psi_eq_nat ρ α
  refine ⟨∑ σ : Sym n,
    if deltaPerm σ ≤ partWeight shape then
      (Equiv.Perm.sign σ : ℤ) * (m (partWeight shape - deltaPerm σ) : ℤ)
    else 0, ?_⟩
  simp_rw [chi_eq_sum_psi, Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases h : deltaPerm σ ≤ partWeight shape
  · simp only [h, ↓reduceIte]
    have hmul :
        (∑ g : Sym n, (Fintype.card (Sym n) : ℂ)⁻¹ *
          (ρ.character g * ((Equiv.Perm.sign σ : ℂ) * (psi (partWeight shape - deltaPerm σ) g : ℂ)))) =
        (Equiv.Perm.sign σ : ℂ) * ((Fintype.card (Sym n) : ℂ)⁻¹ *
          ∑ g : Sym n, ρ.character g * (psi (partWeight shape - deltaPerm σ) g : ℂ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ by ring
    rw [hmul, hm]
  · simp only [h, ↓reduceIte, mul_zero, Finset.sum_const_zero]

/-! ### Step 3: Burnside double counting and contingency tables -/

abbrev Contingency {n : ℕ} (α β : Fin n →₀ ℕ) : Type :=
  {M : Fin n → Fin n → ℕ // (∀ i, ∑ j, M i j = α i) ∧ (∀ j, ∑ i, M i j = β j)}

noncomputable instance instFintypeContingency {n : ℕ} (α β : Fin n →₀ ℕ) :
    Fintype (Contingency α β) := by
  have hfin : Set.Finite {M : Fin n → Fin n → ℕ |
      (∀ i, ∑ j, M i j = α i) ∧ (∀ j, ∑ i, M i j = β j)} := by
    let B := ∑ i : Fin n, α i
    refine (Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ Set.finite_le_nat B).subset ?_
    rintro M ⟨hrow, _⟩ i _ j _
    calc M i j ≤ ∑ j', M i j' := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      _ = α i := hrow i
      _ ≤ ∑ i', α i' := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact hfin.fintype

def contingencyOfPair {n : ℕ} {α β : Fin n →₀ ℕ} (p : Colorings α × Colorings β) :
    Contingency α β :=
  ⟨fun i j ↦ (Finset.univ.filter (fun x : Fin n ↦ p.1.1 x = i ∧ p.2.1 x = j)).card,
   ⟨fun i ↦ by
      rw [← Finset.card_biUnion]
      · convert p.1.2 i using 2
        ext x
        simp
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x h₁ h₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact hne (h₁.2.symm.trans h₂.2),
    fun j ↦ by
      rw [← Finset.card_biUnion]
      · convert p.2.2 j using 2
        ext x
        simp
      · intro i₁ _ i₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x h₁ h₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact hne (h₁.1.symm.trans h₂.1)⟩⟩

lemma contingencyOfPair_smul {n : ℕ} {α β : Fin n →₀ ℕ} (g : Sym n)
    (p : Colorings α × Colorings β) :
    contingencyOfPair (g • p) = contingencyOfPair p := by
  apply Subtype.ext
  ext i j
  dsimp only [contingencyOfPair]
  refine Finset.card_bij (fun x _ ↦ g⁻¹ x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx
  · intro x _ y _ hxy
    exact g⁻¹.injective hxy
  · intro y hy
    refine ⟨g y, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    change p.1.1 (g⁻¹ (g y)) = i ∧ p.2.1 (g⁻¹ (g y)) = j
    simpa using hy

lemma sum_psi_mul_psi {n : ℕ} (α β : Fin n →₀ ℕ)
    (hα : ∑ i : Fin n, α i = n) :
    ∑ g : Sym n, psi α g * psi β g =
      Fintype.card (Contingency α β) * Fintype.card (Sym n) := by
  classical
  have hfix (g : Sym n) :
      psi α g * psi β g = Fintype.card (MulAction.fixedBy (Colorings α × Colorings β) g) := by
    unfold psi
    rw [← Fintype.card_prod]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨⟨f₁, h₁⟩, ⟨f₂, h₂⟩⟩ ↦ ⟨(f₁, f₂), Prod.ext h₁ h₂⟩
        invFun := fun ⟨⟨f₁, f₂⟩, h⟩ ↦ ⟨⟨f₁, congrArg Prod.fst h⟩, ⟨f₂, congrArg Prod.snd h⟩⟩
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  simp_rw [hfix]
  rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group]
  congr 1
  let φ : MulAction.orbitRel.Quotient (Sym n) (Colorings α × Colorings β) → Contingency α β :=
    Quotient.lift contingencyOfPair fun p q h ↦ by
      obtain ⟨g, rfl⟩ := h
      exact contingencyOfPair_smul g q
  have hinj : Function.Injective φ := by
    intro a b hab
    induction a using Quotient.inductionOn' with | h p =>
    induction b using Quotient.inductionOn' with | h q =>
    change contingencyOfPair p = contingencyOfPair q at hab
    rw [Quotient.eq'']
    change ∃ g : Sym n, g • q = p
    have hcard (ij : Fin n × Fin n) :
        Fintype.card {x : Fin n // p.1.1 x = ij.1 ∧ p.2.1 x = ij.2} =
          Fintype.card {x : Fin n // q.1.1 x = ij.1 ∧ q.2.1 x = ij.2} := by
      have h := congrArg (fun M : Contingency α β ↦ M.1 ij.1 ij.2) hab
      simpa only [contingencyOfPair, Fintype.card_subtype] using h
    let e_ij (ij : Fin n × Fin n) :
        {x : Fin n // p.1.1 x = ij.1 ∧ p.2.1 x = ij.2} ≃
          {x : Fin n // q.1.1 x = ij.1 ∧ q.2.1 x = ij.2} :=
      Fintype.equivOfCardEq (hcard ij)
    let ep : Fin n ≃ Σ ij : Fin n × Fin n, {x : Fin n // p.1.1 x = ij.1 ∧ p.2.1 x = ij.2} :=
      { toFun := fun x ↦ ⟨(p.1.1 x, p.2.1 x), ⟨x, rfl, rfl⟩⟩
        invFun := fun s ↦ s.2.1
        left_inv := fun _ ↦ rfl
        right_inv := by
          rintro ⟨⟨i, j⟩, ⟨x, h₁, h₂⟩⟩
          dsimp only at h₁ h₂
          subst h₁; subst h₂; rfl }
    let eq_ : Fin n ≃ Σ ij : Fin n × Fin n, {x : Fin n // q.1.1 x = ij.1 ∧ q.2.1 x = ij.2} :=
      { toFun := fun x ↦ ⟨(q.1.1 x, q.2.1 x), ⟨x, rfl, rfl⟩⟩
        invFun := fun s ↦ s.2.1
        left_inv := fun _ ↦ rfl
        right_inv := by
          rintro ⟨⟨i, j⟩, ⟨x, h₁, h₂⟩⟩
          dsimp only at h₁ h₂
          subst h₁; subst h₂; rfl }
    let g_inv : Sym n := ep.trans ((Equiv.sigmaCongrRight e_ij).trans eq_.symm)
    refine ⟨g_inv⁻¹, ?_⟩
    apply Prod.ext <;> apply Subtype.ext <;> funext x
    · change q.1.1 ((g_inv⁻¹)⁻¹ x) = p.1.1 x
      rw [inv_inv]
      exact (e_ij (p.1.1 x, p.2.1 x) ⟨x, rfl, rfl⟩).2.1
    · change q.2.1 ((g_inv⁻¹)⁻¹ x) = p.2.1 x
      rw [inv_inv]
      exact (e_ij (p.1.1 x, p.2.1 x) ⟨x, rfl, rfl⟩).2.2
  have hsurj : Function.Surjective φ := by
    intro M
    let T := Σ ij : Fin n × Fin n, Fin (M.1 ij.1 ij.2)
    have hcardT : Fintype.card (Fin n) = Fintype.card T := by
      rw [Fintype.card_fin, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [Fintype.sum_prod_type]
      simp_rw [M.2.1, hα]
    let e : Fin n ≃ T := Fintype.equivOfCardEq hcardT
    have hfib (i j : Fin n) :
        (Finset.univ.filter (fun x : Fin n ↦ (e x).1.1 = i ∧ (e x).1.2 = j)).card = M.1 i j := by
      rw [← Finset.card_fin (M.1 i j)]
      symm
      refine Finset.card_bij (fun (k : Fin (M.1 i j)) _ ↦ e.symm ⟨(i, j), k⟩) ?_ ?_ ?_
      · intro k _
        simp only [Finset.mem_filter, Finset.mem_univ, Equiv.apply_symm_apply, and_self]
      · intro k₁ _ k₂ _ hk
        have h1 := e.symm.injective hk
        exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        cases he : e x with
        | mk ij k =>
          cases ij with
          | mk i' j' =>
            simp only [he] at hx
            rcases hx with ⟨rfl, rfl⟩
            refine ⟨k, Finset.mem_univ _, ?_⟩
            rw [← he, Equiv.symm_apply_apply]
    let f₁ : Colorings α :=
      ⟨fun x ↦ (e x).1.1, fun i ↦ by
        rw [← M.2.1 i]
        simp_rw [← hfib i]
        rw [← Finset.card_biUnion]
        · congr 1; ext x; simp
        · intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x h₁ h₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          exact hne (h₁.2.symm.trans h₂.2)⟩
    let f₂ : Colorings β :=
      ⟨fun x ↦ (e x).1.2, fun j ↦ by
        rw [← M.2.2 j]
        simp_rw [← fun i ↦ hfib i j]
        rw [← Finset.card_biUnion]
        · congr 1; ext x; simp
        · intro i₁ _ i₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x h₁ h₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          exact hne (h₁.1.symm.trans h₂.1)⟩
    refine ⟨Quotient.mk'' (f₁, f₂), ?_⟩
    apply Subtype.ext
    ext i j
    exact hfib i j
  exact Fintype.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)

/-! ### Formal power series and Cauchy determinant -/

noncomputable def sumFinsupp {n : ℕ} (α β : Fin n →₀ ℕ) : (Fin n ⊕ Fin n) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim α β)

lemma sumFinsupp_inl {n : ℕ} (α β : Fin n →₀ ℕ) (i : Fin n) :
    sumFinsupp α β (Sum.inl i) = α i := rfl

lemma sumFinsupp_inr {n : ℕ} (α β : Fin n →₀ ℕ) (j : Fin n) :
    sumFinsupp α β (Sum.inr j) = β j := rfl

lemma sumFinsupp_le_iff {n : ℕ} (α₁ β₁ α₂ β₂ : Fin n →₀ ℕ) :
    sumFinsupp α₁ β₁ ≤ sumFinsupp α₂ β₂ ↔ α₁ ≤ α₂ ∧ β₁ ≤ β₂ := by
  simp only [Finsupp.le_def, Sum.forall, sumFinsupp_inl, sumFinsupp_inr]

lemma sumFinsupp_sub {n : ℕ} (α₁ β₁ α₂ β₂ : Fin n →₀ ℕ) :
    sumFinsupp α₁ β₁ - sumFinsupp α₂ β₂ = sumFinsupp (α₁ - α₂) (β₁ - β₂) := by
  ext x; cases x <;> rfl

lemma sumFinsupp_add {n : ℕ} (α₁ β₁ α₂ β₂ : Fin n →₀ ℕ) :
    sumFinsupp α₁ β₁ + sumFinsupp α₂ β₂ = sumFinsupp (α₁ + α₂) (β₁ + β₂) := by
  ext x; cases x <;> rfl

noncomputable def unitVec {n : ℕ} (i j : Fin n) : (Fin n ⊕ Fin n) →₀ ℕ :=
  Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1

noncomputable def geomSeries {n : ℕ} (i j : Fin n) : MvPowerSeries (Fin n ⊕ Fin n) ℤ :=
  fun d ↦ if d = d (Sum.inl i) • unitVec i j then 1 else 0

lemma coeff_geomSeries {n : ℕ} (i j : Fin n) (d : (Fin n ⊕ Fin n) →₀ ℕ) :
    MvPowerSeries.coeff d (geomSeries i j) =
      if d = d (Sum.inl i) • unitVec i j then 1 else 0 := rfl

lemma coeff_geomSeries_eq_one_iff {n : ℕ} (i j : Fin n) (d : (Fin n ⊕ Fin n) →₀ ℕ) :
    d = d (Sum.inl i) • unitVec i j ↔ ∃ k : ℕ, d = k • unitVec i j := by
  constructor
  · intro h; exact ⟨d (Sum.inl i), h⟩
  · rintro ⟨k, rfl⟩
    congr 1
    simp [unitVec]

lemma one_sub_mul_geomSeries {n : ℕ} (i j : Fin n) :
    (1 - MvPowerSeries.X (Sum.inl i) * MvPowerSeries.X (Sum.inr j)) * geomSeries i j = 1 := by
  classical
  ext d
  rw [sub_mul, one_mul, map_sub, MvPowerSeries.coeff_one]
  have hXY : (MvPowerSeries.X (Sum.inl i) : MvPowerSeries (Fin n ⊕ Fin n) ℤ) *
      MvPowerSeries.X (Sum.inr j) = MvPowerSeries.monomial (unitVec i j) 1 := by
    rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, mul_one, unitVec]
  rw [hXY, MvPowerSeries.coeff_monomial_mul]
  simp only [one_mul]
  by_cases hd0 : d = 0
  · subst hd0
    have hnot : ¬ unitVec i j ≤ (0 : (Fin n ⊕ Fin n) →₀ ℕ) := by
      intro h
      have := h (Sum.inl i)
      simp [unitVec] at this
    simp [coeff_geomSeries, hnot]
  · rw [if_neg hd0, coeff_geomSeries, coeff_geomSeries]
    by_cases hform : ∃ k : ℕ, d = k • unitVec i j
    · obtain ⟨k, rfl⟩ := hform
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at hd0
        · exact hk
      have hle : unitVec i j ≤ k • unitVec i j := by
        intro x
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact Nat.le_mul_of_pos_left _ hk
      have hsub : k • unitVec i j - unitVec i j = (k - 1) • unitVec i j := by
        ext x
        simp only [Finsupp.tsub_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        cases k with
        | zero => omega
        | succ m => simp [Nat.succ_mul]
      rw [if_pos ((coeff_geomSeries_eq_one_iff i j _).mpr ⟨k, rfl⟩), if_pos hle, hsub,
        if_pos ((coeff_geomSeries_eq_one_iff i j _).mpr ⟨k - 1, rfl⟩), sub_self]
    · rw [if_neg (mt (coeff_geomSeries_eq_one_iff i j d).mp hform)]
      split_ifs with hle hsub
      · exfalso
        obtain ⟨m, hm⟩ := (coeff_geomSeries_eq_one_iff i j _).mp hsub
        apply hform
        refine ⟨m + 1, ?_⟩
        rw [add_smul, one_smul, ← hm, tsub_add_cancel_of_le hle]
      · simp
      · simp

lemma coeff_prod_geomSeries {n : ℕ} (α β : Fin n →₀ ℕ) :
    MvPowerSeries.coeff (sumFinsupp α β) (∏ p : Fin n × Fin n, geomSeries p.1 p.2) =
      (Fintype.card (Contingency α β) : ℤ) := by
  classical
  rw [MvPowerSeries.coeff_prod]
  let P (l : (Fin n × Fin n) →₀ ((Fin n ⊕ Fin n) →₀ ℕ)) : Prop :=
    ∀ p : Fin n × Fin n, l p = (l p (Sum.inl p.1)) • unitVec p.1 p.2
  have hprod (l : (Fin n × Fin n) →₀ ((Fin n ⊕ Fin n) →₀ ℕ)) :
      (∏ p : Fin n × Fin n, MvPowerSeries.coeff (l p) (geomSeries p.1 p.2)) =
        if P l then (1 : ℤ) else 0 := by
    by_cases h : P l
    · rw [if_pos h]
      apply Finset.prod_eq_one
      intro p _
      rw [coeff_geomSeries, if_pos (h p)]
    · rw [if_neg h]
      dsimp only [P] at h
      push Not at h
      obtain ⟨p, hp⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ p) (by rw [coeff_geomSeries, if_neg hp])
  simp_rw [hprod]
  rw [Finset.sum_boole]
  norm_cast
  rw [← Fintype.card_coe]
  refine Fintype.card_congr ?_
  have hunit_inl (i' j' i : Fin n) (k : ℕ) :
      (k • unitVec i' j') (Sum.inl i) = if i' = i then k else 0 := by
    simp [unitVec, Finsupp.single_apply]
  have hunit_inr (i' j' j : Fin n) (k : ℕ) :
      (k • unitVec i' j') (Sum.inr j) = if j' = j then k else 0 := by
    simp [unitVec, Finsupp.single_apply]
  refine
    { toFun := fun ⟨l, hl⟩ ↦
        ⟨fun i j ↦ l (i, j) (Sum.inl i),
         ⟨fun i ↦ by
            rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl
            have hsum := congrArg (fun f : (Fin n ⊕ Fin n) →₀ ℕ ↦ f (Sum.inl i)) hl.1.1
            rw [Finsupp.finsetSum_apply, sumFinsupp_inl, Fintype.sum_prod_type] at hsum
            rw [← hsum]
            symm
            rw [Finset.sum_eq_single i]
            · intro i' _ hi
              apply Finset.sum_eq_zero
              intro j _
              rw [hl.2 (i', j), hunit_inl, if_neg hi]
            · intro h; exact absurd (Finset.mem_univ _) h,
          fun j ↦ by
            rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl
            have hsum := congrArg (fun f : (Fin n ⊕ Fin n) →₀ ℕ ↦ f (Sum.inr j)) hl.1.1
            rw [Finsupp.finsetSum_apply, sumFinsupp_inr, Fintype.sum_prod_type] at hsum
            rw [← hsum, Finset.sum_comm]
            symm
            rw [Finset.sum_eq_single j]
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              conv_lhs => rw [hl.2 (i, j)]
              rw [hunit_inr, if_pos rfl]
            · intro j' _ hj
              apply Finset.sum_eq_zero
              intro i _
              rw [hl.2 (i, j'), hunit_inr, if_neg hj]
            · intro h; exact absurd (Finset.mem_univ _) h⟩⟩
      invFun := fun M ↦
        ⟨Finsupp.equivFunOnFinite.symm (fun p : Fin n × Fin n ↦ M.1 p.1 p.2 • unitVec p.1 p.2),
         by
          rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
          refine ⟨⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, fun p ↦ ?_⟩
          · ext x
            rw [Finsupp.finsetSum_apply, Fintype.sum_prod_type]
            cases x with
            | inl i =>
              rw [sumFinsupp_inl, ← M.2.1 i, Finset.sum_eq_single i]
              · refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finsupp.equivFunOnFinite_symm_apply_apply, hunit_inl, if_pos rfl]
              · intro i' _ hi
                apply Finset.sum_eq_zero
                intro j _
                rw [Finsupp.equivFunOnFinite_symm_apply_apply, hunit_inl, if_neg hi]
              · intro h; exact absurd (Finset.mem_univ _) h
            | inr j =>
              rw [sumFinsupp_inr, ← M.2.2 j, Finset.sum_comm, Finset.sum_eq_single j]
              · refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finsupp.equivFunOnFinite_symm_apply_apply, hunit_inr, if_pos rfl]
              · intro j' _ hj
                apply Finset.sum_eq_zero
                intro i _
                rw [Finsupp.equivFunOnFinite_symm_apply_apply, hunit_inr, if_neg hj]
              · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finsupp.equivFunOnFinite_symm_apply_apply, hunit_inl, if_pos rfl]⟩
      left_inv := by
        rintro ⟨l, hl⟩
        apply Subtype.ext
        ext p x
        rw [Finset.mem_filter] at hl
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        exact congrArg (fun f : (Fin n ⊕ Fin n) →₀ ℕ ↦ f x) (hl.2 p).symm
      right_inv := by
        intro M
        apply Subtype.ext
        ext i j
        dsimp only
        rw [Finsupp.equivFunOnFinite_symm_apply_apply, hunit_inl, if_pos rfl] }

/-! ### Step 4: Cauchy determinant identity and orthogonality -/

lemma cauchy_row_elim_scalar {K : Type*} [Field K] (a b c d : K)
    (h1 : 1 - a * d ≠ 0) (h2 : 1 - c * b ≠ 0) (h3 : 1 - c * d ≠ 0) :
    -((1 - a * b) / (1 - c * b)) * (1 - a * d)⁻¹ + (1 - c * d)⁻¹ =
      ((a - c) / (1 - c * b)) * ((b - d) / (1 - a * d)) * (1 - c * d)⁻¹ := by
  have hmul : ((1 - c * b) * (1 - a * d) * (1 - c * d)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2 h1) h3
  apply mul_right_cancel₀ hmul
  have hlhs : (-((1 - a * b) / (1 - c * b)) * (1 - a * d)⁻¹ + (1 - c * d)⁻¹) *
      ((1 - c * b) * (1 - a * d) * (1 - c * d)) =
      -(1 - a * b) * (1 - c * d) + (1 - c * b) * (1 - a * d) := by
    rw [add_mul, neg_mul]
    congr 1
    · rw [div_eq_mul_inv]
      calc -((1 - a * b) * (1 - c * b)⁻¹ * (1 - a * d)⁻¹) *
            ((1 - c * b) * (1 - a * d) * (1 - c * d))
          = -(1 - a * b) * ((1 - c * b)⁻¹ * (1 - c * b)) *
            ((1 - a * d)⁻¹ * (1 - a * d)) * (1 - c * d) := by ring
        _ = -(1 - a * b) * (1 - c * d) := by
            rw [inv_mul_cancel₀ h2, inv_mul_cancel₀ h1]; ring
    · calc (1 - c * d)⁻¹ * ((1 - c * b) * (1 - a * d) * (1 - c * d))
          = (1 - c * b) * (1 - a * d) * ((1 - c * d)⁻¹ * (1 - c * d)) := by ring
        _ = (1 - c * b) * (1 - a * d) := by rw [inv_mul_cancel₀ h3, mul_one]
  have hrhs : (((a - c) / (1 - c * b)) * ((b - d) / (1 - a * d)) * (1 - c * d)⁻¹) *
      ((1 - c * b) * (1 - a * d) * (1 - c * d)) = (a - c) * (b - d) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc (a - c) * (1 - c * b)⁻¹ * ((b - d) * (1 - a * d)⁻¹) * (1 - c * d)⁻¹ *
          ((1 - c * b) * (1 - a * d) * (1 - c * d))
        = (a - c) * (b - d) * ((1 - c * b)⁻¹ * (1 - c * b)) *
          ((1 - a * d)⁻¹ * (1 - a * d)) * ((1 - c * d)⁻¹ * (1 - c * d)) := by ring
      _ = (a - c) * (b - d) := by
          rw [inv_mul_cancel₀ h2, inv_mul_cancel₀ h1, inv_mul_cancel₀ h3]; ring
  rw [hlhs, hrhs]
  ring

lemma cauchy_det_field {K : Type*} [Field K] :
    ∀ {n : ℕ} (x y : Fin n → K), (∀ i j, 1 - x i * y j ≠ 0) →
      (Matrix.of fun i j : Fin n ↦ (1 - x i * y j)⁻¹).det =
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (x i - x j)) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (y i - y j)) /
        ∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j)
  | 0, _, _, _ => by simp
  | n + 1, x, y, hne => by
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i j ↦ (1 - x i * y j)⁻¹
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      Matrix.of fun i j ↦
        if i = j then 1
        else if j = 0 then -((1 - x 0 * y 0) / (1 - x i * y 0))
        else 0
    have hL_lower : L.IsLowerTriangular := by
      intro i j hij
      have hne_ij : i ≠ j := ne_of_lt hij
      have hj0 : j ≠ 0 := by intro hj; subst hj; exact Fin.not_lt_zero i hij
      simp [L, hne_ij, hj0]
    have hL_det : L.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular L hL_lower]
      apply Finset.prod_eq_one
      intro i _
      simp [L]
    have hLM_00 : (L * M) 0 0 = (1 - x 0 * y 0)⁻¹ := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp [L, M, Ne.symm (Fin.succ_ne_zero _)]
    have hLM_succ0 (k : Fin n) : (L * M) k.succ 0 = 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have htail : ∑ j : Fin n, L k.succ j.succ * M j.succ 0 = M k.succ 0 := by
        rw [Finset.sum_eq_single k]
        · simp [L]
        · intro j _ hjk
          simp [L, (Fin.succ_injective _).ne hjk.symm]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [htail]
      have h0 : L k.succ 0 = -((1 - x 0 * y 0) / (1 - x k.succ * y 0)) := by
        simp [L, Fin.succ_ne_zero k]
      rw [h0]
      simp only [M, Matrix.of_apply]
      have h00 := hne 0 0
      rw [div_eq_mul_inv, neg_mul, mul_assoc, mul_comm (1 - x k.succ * y 0)⁻¹,
        ← mul_assoc, mul_inv_cancel₀ h00, one_mul, neg_add_cancel]
    have hLM_sub (k l : Fin n) :
        (L * M) k.succ l.succ =
          ((x 0 - x k.succ) / (1 - x k.succ * y 0)) *
          ((y 0 - y l.succ) / (1 - x 0 * y l.succ)) *
          (1 - x k.succ * y l.succ)⁻¹ := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have htail : ∑ j : Fin n, L k.succ j.succ * M j.succ l.succ = M k.succ l.succ := by
        rw [Finset.sum_eq_single k]
        · simp [L]
        · intro j _ hjk
          simp [L, (Fin.succ_injective _).ne hjk.symm]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [htail]
      have h0 : L k.succ 0 = -((1 - x 0 * y 0) / (1 - x k.succ * y 0)) := by
        simp [L, Fin.succ_ne_zero k]
      rw [h0]
      simp only [M, Matrix.of_apply]
      exact cauchy_row_elim_scalar (x 0) (y 0) (x k.succ) (y l.succ)
        (hne 0 l.succ) (hne k.succ 0) (hne k.succ l.succ)
    have hdet_LM : (L * M).det =
        (1 - x 0 * y 0)⁻¹ * ((L * M).submatrix Fin.succ Fin.succ).det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have htail : ∑ i : Fin n, (-1) ^ (i.succ : ℕ) * (L * M) i.succ 0 *
          ((L * M).submatrix i.succ.succAbove Fin.succ).det = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [hLM_succ0 i, mul_zero, zero_mul]
      rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, hLM_00, Fin.succAbove_zero]
    let B : Matrix (Fin n) (Fin n) K := Matrix.of fun k l : Fin n ↦ (1 - x k.succ * y l.succ)⁻¹
    let C : Matrix (Fin n) (Fin n) K :=
      Matrix.of fun k l : Fin n ↦ ((y 0 - y l.succ) / (1 - x 0 * y l.succ)) * B k l
    have hsub_eq : (L * M).submatrix Fin.succ Fin.succ =
        Matrix.of fun k l : Fin n ↦ ((x 0 - x k.succ) / (1 - x k.succ * y 0)) * C k l := by
      ext k l
      simp only [Matrix.submatrix_apply, Matrix.of_apply, C, B, hLM_sub, mul_assoc]
    have hdet_sub : ((L * M).submatrix Fin.succ Fin.succ).det =
        (∏ k : Fin n, (x 0 - x k.succ) / (1 - x k.succ * y 0)) *
        (∏ l : Fin n, (y 0 - y l.succ) / (1 - x 0 * y l.succ)) * B.det := by
      rw [hsub_eq, Matrix.det_mul_column, Matrix.det_mul_row, mul_assoc]
    have hM_det : M.det = (L * M).det := by
      rw [Matrix.det_mul, hL_det, one_mul]
    rw [hM_det, hdet_LM, hdet_sub,
      cauchy_det_field (fun k : Fin n ↦ x k.succ) (fun l : Fin n ↦ y l.succ)
        (fun k l ↦ hne k.succ l.succ)]
    have hprod_filt (z : Fin (n + 1) → K) :
        (∏ i : Fin (n + 1), ∏ j ∈ Finset.univ.filter (i < ·), (z i - z j)) =
          (∏ k : Fin n, (z 0 - z k.succ)) *
          (∏ k : Fin n, ∏ l ∈ Finset.univ.filter (k < ·), (z k.succ - z l.succ)) := by
      rw [Fin.prod_univ_succ]
      congr 1
      · refine Finset.prod_bij (fun j hj ↦ j.pred (ne_of_gt (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj))) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ h
          exact Fin.pred_inj.mp h
        · intro k _
          refine ⟨k.succ, ?_, by simp⟩
          simp [Fin.succ_pos]
        · intro j hj
          simp
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        refine Finset.prod_bij (fun j hj ↦ j.pred (ne_of_gt (lt_trans (Fin.succ_pos k) (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj)))) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact Fin.lt_def.mpr (by
            have hj' : k.val + 1 < j.val := by simpa [Fin.lt_def, Fin.val_succ] using hj
            simp only [Fin.val_pred]
            omega)
        · intro j₁ hj₁ j₂ hj₂ h
          exact Fin.pred_inj.mp h
        · intro l hl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
          refine ⟨l.succ, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Fin.succ_lt_succ_iff.mpr hl
        · intro j hj
          simp
    have hdenom :
        (∏ i : Fin (n + 1), ∏ j : Fin (n + 1), (1 - x i * y j)) =
          (1 - x 0 * y 0) *
          (∏ l : Fin n, (1 - x 0 * y l.succ)) *
          (∏ k : Fin n, (1 - x k.succ * y 0)) *
          (∏ k : Fin n, ∏ l : Fin n, (1 - x k.succ * y l.succ)) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp_rw [Fin.prod_univ_succ, Finset.prod_mul_distrib]
      ring
    rw [hprod_filt x, hprod_filt y, hdenom, Finset.prod_div_distrib, Finset.prod_div_distrib]
    have hd0 : (1 - x 0 * y 0) ≠ 0 := hne 0 0
    have hd1 : (∏ l : Fin n, (1 - x 0 * y l.succ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ ↦ hne 0 l.succ
    have hd2 : (∏ k : Fin n, (1 - x k.succ * y 0)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ hne k.succ 0
    have hd3 : (∏ k : Fin n, ∏ l : Fin n, (1 - x k.succ * y l.succ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ Finset.prod_ne_zero_iff.mpr fun l _ ↦ hne k.succ l.succ
    field_simp

lemma cauchy_det_mvPolynomial (n : ℕ) :
    (Matrix.of fun i j : Fin n ↦
        ∏ j' ∈ Finset.univ.erase j,
          (1 - (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin n) ℤ) *
            MvPolynomial.X (Sum.inr j'))).det =
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
        ((MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin n) ℤ) -
          MvPolynomial.X (Sum.inl j))) *
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
        ((MvPolynomial.X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin n) ℤ) -
          MvPolynomial.X (Sum.inr j))) := by
  let R := MvPolynomial (Fin n ⊕ Fin n) ℤ
  let K := FractionRing R
  let f : R →+* K := algebraMap R K
  apply IsFractionRing.injective R K
  rw [RingHom.map_det]
  let x : Fin n → K := fun i ↦ f (MvPolynomial.X (Sum.inl i))
  let y : Fin n → K := fun j ↦ f (MvPolynomial.X (Sum.inr j))
  have hne : ∀ i j, 1 - x i * y j ≠ 0 := by
    intro i j h
    have hpoly : (1 - (MvPolynomial.X (Sum.inl i) : R) * MvPolynomial.X (Sum.inr j)) = 0 := by
      apply IsFractionRing.injective R K
      simpa [x, y, f, map_sub, map_one, map_mul] using h
    have h0 := congrArg (MvPolynomial.coeff 0) hpoly
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, if_pos rfl,
      MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial,
      if_neg] at h0
    · norm_num at h0
    · intro hsum
      have := congrArg (fun g : (Fin n ⊕ Fin n) →₀ ℕ ↦ g (Sum.inl i)) hsum
      simp at this
  let B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j : Fin n ↦ (1 - x i * y j)⁻¹
  have hmap : f.mapMatrix (Matrix.of fun i j : Fin n ↦
        ∏ j' ∈ Finset.univ.erase j,
          (1 - (MvPolynomial.X (Sum.inl i) : R) * MvPolynomial.X (Sum.inr j'))) =
      Matrix.of fun i j : Fin n ↦
        (∏ j' : Fin n, (1 - x i * y j')) * B i j := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_prod, map_sub,
      map_one, map_mul, B]
    change (∏ j' ∈ Finset.univ.erase j, (1 - x i * y j')) =
      (∏ j' : Fin n, (1 - x i * y j')) * (1 - x i * y j)⁻¹
    rw [← Finset.mul_prod_erase Finset.univ (fun j' ↦ 1 - x i * y j') (Finset.mem_univ j),
      mul_comm (1 - x i * y j), mul_assoc, mul_inv_cancel₀ (hne i j), mul_one]
  rw [hmap, Matrix.det_mul_column (fun i : Fin n ↦ ∏ j' : Fin n, (1 - x i * y j')) B,
    cauchy_det_field x y hne]
  have hdenom : (∏ i : Fin n, ∏ j : Fin n, (1 - x i * y j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ hne i j
  rw [mul_div_cancel₀ _ hdenom]
  simp only [map_mul, map_prod, map_sub, x, y, f]

lemma cauchy_det_mvPowerSeries (n : ℕ) :
    (Matrix.of fun i j : Fin n ↦ geomSeries i j).det =
      ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
        ((MvPowerSeries.X (Sum.inl i) : MvPowerSeries (Fin n ⊕ Fin n) ℤ) -
          MvPowerSeries.X (Sum.inl j))) *
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
        ((MvPowerSeries.X (Sum.inr i) : MvPowerSeries (Fin n ⊕ Fin n) ℤ) -
          MvPowerSeries.X (Sum.inr j)))) *
      (∏ p : Fin n × Fin n, geomSeries p.1 p.2) := by
  let φ : MvPolynomial (Fin n ⊕ Fin n) ℤ →+* MvPowerSeries (Fin n ⊕ Fin n) ℤ :=
    MvPolynomial.coeToMvPowerSeries.ringHom
  have hpoly := congrArg φ (cauchy_det_mvPolynomial n)
  rw [RingHom.map_det] at hpoly
  let A := φ.mapMatrix (Matrix.of fun i j : Fin n ↦
    ∏ j' ∈ Finset.univ.erase j,
      (1 - (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin n) ℤ) *
        MvPolynomial.X (Sum.inr j')))
  have hmat : (Matrix.of fun i j : Fin n ↦ geomSeries i j) =
      Matrix.of fun i j : Fin n ↦ (∏ j' : Fin n, geomSeries i j') * A i j := by
    ext i j
    simp only [A, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, map_prod, map_sub,
      map_one, map_mul, φ, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
    rw [← Finset.mul_prod_erase Finset.univ (fun j' ↦ geomSeries i j') (Finset.mem_univ j)]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : ∀ j' ∈ Finset.univ.erase j,
        geomSeries i j' *
          (1 - MvPowerSeries.X (Sum.inl i) * MvPowerSeries.X (Sum.inr j')) = 1 := by
      intro j' _
      rw [mul_comm, one_sub_mul_geomSeries]
    rw [Finset.prod_eq_one h1, mul_one]
  rw [hmat, Matrix.det_mul_column, hpoly, mul_comm, Fintype.prod_prod_type]
  congr 1
  simp only [map_mul, map_prod, map_sub, φ, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coe_X]

lemma coeff_det_geomSeries {n : ℕ} (a b : Fin n →₀ ℕ)
    (ha : StrictAnti (fun i : Fin n ↦ a i)) (hb : StrictAnti (fun i : Fin n ↦ b i)) :
    MvPowerSeries.coeff (sumFinsupp a b) (Matrix.of fun i j : Fin n ↦ geomSeries i j).det =
      if a = b then 1 else 0 := by
  classical
  rw [Matrix.det_apply, map_sum]
  have hunit_inl (i' j' i : Fin n) (k : ℕ) :
      (k • unitVec i' j') (Sum.inl i) = if i' = i then k else 0 := by
    simp [unitVec, Finsupp.single_apply]
  have hunit_inr (i' j' j : Fin n) (k : ℕ) :
      (k • unitVec i' j') (Sum.inr j) = if j' = j then k else 0 := by
    simp [unitVec, Finsupp.single_apply]
  have hterm (σ : Sym n) :
      MvPowerSeries.coeff (sumFinsupp a b)
          (∏ i : Fin n, geomSeries (σ i) i) =
        if ∀ i : Fin n, a (σ i) = b i then 1 else 0 := by
    rw [MvPowerSeries.coeff_prod]
    let Q (l : Fin n →₀ ((Fin n ⊕ Fin n) →₀ ℕ)) : Prop :=
      ∀ i : Fin n, l i = (l i (Sum.inl (σ i))) • unitVec (σ i) i
    have hprod (l : Fin n →₀ ((Fin n ⊕ Fin n) →₀ ℕ)) :
        (∏ i : Fin n, MvPowerSeries.coeff (l i) (geomSeries (σ i) i)) =
          if Q l then (1 : ℤ) else 0 := by
      by_cases h : Q l
      · rw [if_pos h]
        exact Finset.prod_eq_one fun i _ ↦ by rw [coeff_geomSeries, if_pos (h i)]
      · rw [if_neg h]
        dsimp only [Q] at h
        push Not at h
        obtain ⟨i, hi⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [coeff_geomSeries, if_neg hi])
    simp_rw [hprod]
    split_ifs with hab
    · let l₀ : Fin n →₀ ((Fin n ⊕ Fin n) →₀ ℕ) :=
        Finsupp.equivFunOnFinite.symm (fun i ↦ b i • unitVec (σ i) i)
      have hl₀_mem : l₀ ∈ Finset.finsuppAntidiag Finset.univ (sumFinsupp a b) := by
        rw [Finset.mem_finsuppAntidiag]
        refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
        ext x
        rw [Finsupp.finsetSum_apply]
        cases x with
        | inl j =>
          rw [sumFinsupp_inl, Finset.sum_eq_single (σ⁻¹ j)]
          · simp only [l₀, Finsupp.equivFunOnFinite_symm_apply_apply, Equiv.Perm.inv_def,
              Equiv.apply_symm_apply, hunit_inl, ↓reduceIte]
            exact (hab (σ.symm j)).symm.trans (by simp)
          · intro i _ hi
            have hne : σ i ≠ j := fun h ↦ hi (by
              rw [← h, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
            simp only [l₀, Finsupp.equivFunOnFinite_symm_apply_apply, hunit_inl, if_neg hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        | inr j =>
          rw [sumFinsupp_inr, Finset.sum_eq_single j]
          · simp only [l₀, Finsupp.equivFunOnFinite_symm_apply_apply, hunit_inr, ↓reduceIte]
          · intro i _ hi
            simp only [l₀, Finsupp.equivFunOnFinite_symm_apply_apply, hunit_inr, if_neg hi]
          · intro h; exact absurd (Finset.mem_univ _) h
      have hl₀_Q : Q l₀ := fun i ↦ by
        simp [l₀, Finsupp.equivFunOnFinite_symm_apply_apply, hunit_inl]
      rw [Finset.sum_eq_single l₀]
      · exact if_pos hl₀_Q
      · intro l hl hne
        rw [if_neg]
        intro hQ
        apply hne
        rw [Finset.mem_finsuppAntidiag] at hl
        ext i x
        have hbi : l i (Sum.inl (σ i)) = b i := by
          have hsum := congrArg (fun f : (Fin n ⊕ Fin n) →₀ ℕ ↦ f (Sum.inr i)) hl.1
          rw [Finsupp.finsetSum_apply, sumFinsupp_inr] at hsum
          rw [Finset.sum_eq_single i] at hsum
          · rw [hQ i, hunit_inr, if_pos rfl] at hsum
            exact hsum
          · intro j _ hj
            rw [hQ j, hunit_inr, if_neg hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hQ i, hbi]
        rfl
      · intro h; exact absurd hl₀_mem h
    · apply Finset.sum_eq_zero
      intro l hl
      rw [if_neg]
      intro hQ
      apply hab
      rw [Finset.mem_finsuppAntidiag] at hl
      intro i
      have ha_i : a (σ i) = l i (Sum.inl (σ i)) := by
        have hsum := congrArg (fun f : (Fin n ⊕ Fin n) →₀ ℕ ↦ f (Sum.inl (σ i))) hl.1
        rw [Finsupp.finsetSum_apply, sumFinsupp_inl] at hsum
        rw [Finset.sum_eq_single i] at hsum
        · rw [hQ i, hunit_inl, if_pos rfl] at hsum
          exact hsum.symm
        · intro j _ hj
          rw [hQ j, hunit_inl, if_neg (σ.injective.ne hj)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hb_i : b i = l i (Sum.inl (σ i)) := by
        have hsum := congrArg (fun f : (Fin n ⊕ Fin n) →₀ ℕ ↦ f (Sum.inr i)) hl.1
        rw [Finsupp.finsetSum_apply, sumFinsupp_inr] at hsum
        rw [Finset.sum_eq_single i] at hsum
        · rw [hQ i, hunit_inr, if_pos rfl] at hsum
          exact hsum.symm
        · intro j _ hj
          rw [hQ j, hunit_inr, if_neg hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [ha_i, hb_i]
  simp_rw [Units.smul_def, map_zsmul, zsmul_eq_mul, Matrix.of_apply, hterm]
  have honly (σ : Sym n) (h : ∀ i : Fin n, a (σ i) = b i) : σ = 1 := by
    have hmono : StrictMono σ := by
      intro i j hij
      have hbj : b j < b i := hb hij
      rw [← h j, ← h i] at hbj
      by_contra hnot
      rcases le_or_gt (σ j) (σ i) with hle | hgt
      · rcases hle.eq_or_lt with heq | hlt
        · exact absurd (σ.injective heq) (ne_of_gt hij)
        · exact absurd (ha hlt) (not_lt_of_gt hbj)
      · exact hnot hgt
    have hle : ∀ i : Fin n, i ≤ σ i := fun i ↦ by
      cases n with
      | zero => exact Fin.elim0 i
      | succ m =>
        induction i using Fin.induction with
        | zero => exact Fin.zero_le _
        | succ k ih =>
          have hlt : σ k.castSucc < σ k.succ := hmono Fin.castSucc_lt_succ
          exact Fin.le_def.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt))
    have hsum : ∑ i : Fin n, (σ i).val = ∑ i : Fin n, i.val :=
      Equiv.sum_comp σ (fun i : Fin n ↦ i.val)
    ext i
    have hle_val : ∀ j ∈ Finset.univ, j.val ≤ (σ j).val := fun j _ ↦ hle j
    have heq := (Finset.sum_eq_sum_iff_of_le hle_val).mp hsum.symm i (Finset.mem_univ i)
    exact heq.symm
  rw [Finset.sum_eq_single (1 : Sym n)]
  · simp only [map_one, Units.val_one, Int.cast_one, one_mul]
    by_cases h : a = b
    · rw [if_pos h, if_pos (fun i ↦ by simp [h])]
    · rw [if_neg h, if_neg (fun hall ↦ h (Finsupp.ext fun i ↦ by simpa using hall i))]
  · intro σ _ hne
    rw [if_neg (fun h ↦ hne (honly σ h)), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma vandermonde_xy_expansion (n : ℕ) :
    ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
        ((MvPowerSeries.X (Sum.inl i) : MvPowerSeries (Fin n ⊕ Fin n) ℤ) -
          MvPowerSeries.X (Sum.inl j))) *
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
        ((MvPowerSeries.X (Sum.inr i) : MvPowerSeries (Fin n ⊕ Fin n) ℤ) -
          MvPowerSeries.X (Sum.inr j)))) =
      ∑ σ : Sym n, ∑ τ : Sym n,
        ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ)) •
          MvPowerSeries.monomial (sumFinsupp (deltaPerm σ) (deltaPerm τ)) 1 := by
  have hx : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
      ((MvPowerSeries.X (Sum.inl i) : MvPowerSeries (Fin n ⊕ Fin n) ℤ) -
        MvPowerSeries.X (Sum.inl j))) =
      ∑ σ : Sym n, (Equiv.Perm.sign σ : ℤ) •
        MvPowerSeries.monomial (sumFinsupp (deltaPerm σ) 0) 1 := by
    let emb : MvPolynomial (Fin n) ℤ →+* MvPowerSeries (Fin n ⊕ Fin n) ℤ :=
      MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.rename Sum.inl).toRingHom
    have h := congrArg emb (vandermondePoly_eq_sum n)
    have hlhs : emb (vandermondePoly n) =
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
          ((MvPowerSeries.X (Sum.inl i) : MvPowerSeries (Fin n ⊕ Fin n) ℤ) -
            MvPowerSeries.X (Sum.inl j)) := by
      simp [emb, vandermondePoly, map_prod, map_sub]
    rw [hlhs, map_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [emb, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      zsmul_eq_mul, map_mul, map_intCast, MvPolynomial.rename_monomial,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_monomial]
    congr 1
    apply congrArg (fun d ↦ MvPowerSeries.monomial d (1 : ℤ))
    ext x
    cases x with
    | inl i => simp [sumFinsupp_inl, Finsupp.mapDomain_apply Sum.inl_injective]
    | inr j =>
      rw [sumFinsupp_inr, Finsupp.zero_apply, Finsupp.mapDomain_of_notMem_range]
      simp
  have hy : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
      ((MvPowerSeries.X (Sum.inr i) : MvPowerSeries (Fin n ⊕ Fin n) ℤ) -
        MvPowerSeries.X (Sum.inr j))) =
      ∑ τ : Sym n, (Equiv.Perm.sign τ : ℤ) •
        MvPowerSeries.monomial (sumFinsupp 0 (deltaPerm τ)) 1 := by
    let emb : MvPolynomial (Fin n) ℤ →+* MvPowerSeries (Fin n ⊕ Fin n) ℤ :=
      MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.rename Sum.inr).toRingHom
    have h := congrArg emb (vandermondePoly_eq_sum n)
    have hlhs : emb (vandermondePoly n) =
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
          ((MvPowerSeries.X (Sum.inr i) : MvPowerSeries (Fin n ⊕ Fin n) ℤ) -
            MvPowerSeries.X (Sum.inr j)) := by
      simp [emb, vandermondePoly, map_prod, map_sub]
    rw [hlhs, map_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [emb, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      zsmul_eq_mul, map_mul, map_intCast, MvPolynomial.rename_monomial,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_monomial]
    congr 1
    apply congrArg (fun d ↦ MvPowerSeries.monomial d (1 : ℤ))
    ext x
    cases x with
    | inl i =>
      rw [sumFinsupp_inl, Finsupp.zero_apply, Finsupp.mapDomain_of_notMem_range]
      simp
    | inr j => simp [sumFinsupp_inr, Finsupp.mapDomain_apply Sum.inr_injective]
  rw [hx, hy, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [smul_mul_smul_comm, MvPowerSeries.monomial_mul_monomial, mul_one, sumFinsupp_add,
    add_zero, zero_add]

theorem chi_orthogonality {n : ℕ} (lam mu : n.Partition) :
    ∑ g : Sym n, chi lam (cyclePart g) * chi mu (cyclePart g) =
      if lam = mu then (Fintype.card (Sym n) : ℤ) else 0 := by
  have hmain := congrArg (MvPowerSeries.coeff (sumFinsupp (partWeight lam) (partWeight mu)))
    (cauchy_det_mvPowerSeries n)
  rw [coeff_det_geomSeries (partWeight lam) (partWeight mu)
    (partWeight_strictAnti lam) (partWeight_strictAnti mu)] at hmain
  simp only [(partWeight_injective n).eq_iff] at hmain
  rw [vandermonde_xy_expansion, Finset.sum_mul, map_sum] at hmain
  have hrhs :
      (∑ σ : Sym n, MvPowerSeries.coeff (sumFinsupp (partWeight lam) (partWeight mu))
          ((∑ τ : Sym n, ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ)) •
              MvPowerSeries.monomial (sumFinsupp (deltaPerm σ) (deltaPerm τ)) 1) *
            ∏ p : Fin n × Fin n, geomSeries p.1 p.2)) =
      ∑ σ : Sym n, ∑ τ : Sym n,
        if deltaPerm σ ≤ partWeight lam ∧ deltaPerm τ ≤ partWeight mu then
          (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) *
            (Fintype.card (Contingency (partWeight lam - deltaPerm σ)
              (partWeight mu - deltaPerm τ)) : ℤ)
        else 0 := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [smul_mul_assoc, map_zsmul, zsmul_eq_mul, Int.cast_id, MvPowerSeries.coeff_monomial_mul,
      one_mul]
    simp only [sumFinsupp_le_iff]
    split_ifs with h
    · rw [sumFinsupp_sub, coeff_prod_geomSeries]
    · simp
  rw [hrhs] at hmain
  have hmul := congrArg (· * (Fintype.card (Sym n) : ℤ)) hmain.symm
  rw [Finset.sum_mul] at hmul
  have hlhs_eq :
      (∑ σ : Sym n, (∑ τ : Sym n,
          if deltaPerm σ ≤ partWeight lam ∧ deltaPerm τ ≤ partWeight mu then
            (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) *
              (Fintype.card (Contingency (partWeight lam - deltaPerm σ)
                (partWeight mu - deltaPerm τ)) : ℤ)
          else 0) * (Fintype.card (Sym n) : ℤ)) =
      ∑ g : Sym n, chi lam (cyclePart g) * chi mu (cyclePart g) := by
    symm
    calc ∑ g : Sym n, chi lam (cyclePart g) * chi mu (cyclePart g)
        = ∑ g : Sym n, ∑ σ : Sym n, ∑ τ : Sym n,
            if deltaPerm σ ≤ partWeight lam ∧ deltaPerm τ ≤ partWeight mu then
              (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) *
                ((psi (partWeight lam - deltaPerm σ) g : ℤ) *
                  (psi (partWeight mu - deltaPerm τ) g : ℤ))
            else 0 := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [chi_eq_sum_psi, chi_eq_sum_psi, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          by_cases hσ : deltaPerm σ ≤ partWeight lam <;> by_cases hτ : deltaPerm τ ≤ partWeight mu
          · simp only [hσ, hτ, and_self, ↓reduceIte]; ring
          · simp [hσ, hτ]
          · simp [hσ, hτ]
          · simp [hσ, hτ]
      _ = ∑ σ : Sym n, ∑ τ : Sym n, ∑ g : Sym n,
            if deltaPerm σ ≤ partWeight lam ∧ deltaPerm τ ≤ partWeight mu then
              (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) *
                ((psi (partWeight lam - deltaPerm σ) g : ℤ) *
                  (psi (partWeight mu - deltaPerm τ) g : ℤ))
            else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_comm
      _ = ∑ σ : Sym n, (∑ τ : Sym n,
            if deltaPerm σ ≤ partWeight lam ∧ deltaPerm τ ≤ partWeight mu then
              (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) *
                (Fintype.card (Contingency (partWeight lam - deltaPerm σ)
                  (partWeight mu - deltaPerm τ)) : ℤ)
            else 0) * (Fintype.card (Sym n) : ℤ) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          by_cases h : deltaPerm σ ≤ partWeight lam ∧ deltaPerm τ ≤ partWeight mu
          · simp only [h.1, h.2, and_self, ↓reduceIte]
            rw [← Finset.mul_sum]
            have hburn := congrArg (Nat.cast (R := ℤ))
              (sum_psi_mul_psi (partWeight lam - deltaPerm σ) (partWeight mu - deltaPerm τ)
                (sum_partWeight_sub_deltaPerm lam σ h.1))
            push_cast at hburn
            rw [hburn]
            ring
          · simp [h]
  rw [hlhs_eq] at hmul
  rw [hmul]
  split_ifs <;> simp

/-! ### Step 5: Positivity of character degrees `chi lam (cyclePart 1) > 0` -/

lemma factorial_mul_coeff_sum_X_pow (n : ℕ) :
    ∀ (m : ℕ) (α : Fin n →₀ ℕ), ∑ i : Fin n, α i = m →
      (∏ i : Fin n, ((α i).factorial : ℤ)) *
        MvPolynomial.coeff α ((∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)) ^ m) =
        (m.factorial : ℤ)
  | 0, α, hα => by
    have h0 : α = 0 := by
      ext i
      have hi := Finset.single_le_sum (f := fun j : Fin n ↦ α j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    subst h0
    simp
  | m + 1, α, hα => by
    rw [pow_succ', Finset.sum_mul, mvPoly_coeff_finset_sum, Finset.mul_sum]
    have hterm (j : Fin n) :
        (∏ i : Fin n, ((α i).factorial : ℤ)) *
          MvPolynomial.coeff α (MvPolynomial.X j *
            (∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)) ^ m) =
          (α j : ℤ) * (m.factorial : ℤ) := by
      let ej : Fin n →₀ ℕ := Finsupp.single j 1
      have hXj : (MvPolynomial.X j : MvPolynomial (Fin n) ℤ) =
          MvPolynomial.monomial ej 1 := rfl
      rw [hXj, coeff_monomial_one_mul]
      by_cases hj : 1 ≤ α j
      · have hle : ej ≤ α := by
          intro i
          by_cases hij : i = j
          · subst hij; simpa [ej] using hj
          · simp [ej, Ne.symm hij]
        rw [if_pos hle]
        have hsum_sub : ∑ i : Fin n, (α - ej) i = m := by
          have h1 : ∀ i : Fin n, (α - ej) i + ej i = α i := fun i ↦
            Nat.sub_add_cancel (hle i)
          have h2 : ∑ i : Fin n, ((α - ej) i + ej i) = ∑ i : Fin n, α i :=
            Finset.sum_congr rfl (fun i _ ↦ h1 i)
          rw [Finset.sum_add_distrib] at h2
          have hej : ∑ i : Fin n, ej i = 1 := by
            simp [ej, Finsupp.single_apply]
          omega
        have hprod_split : (∏ i : Fin n, ((α i).factorial : ℤ)) =
            (α j : ℤ) * (∏ i : Fin n, (((α - ej) i).factorial : ℤ)) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ (fun i ↦ (((α - ej) i).factorial : ℤ))
              (Finset.mem_univ j)]
          have hfac : ((α j).factorial : ℤ) = (α j : ℤ) * (((α j - 1).factorial : ℤ)) := by
            cases h : α j with
            | zero => omega
            | succ k => simp [Nat.factorial_succ]
          have heq_sub : (α - ej) j = α j - 1 := by simp [ej]
          rw [heq_sub, hfac, mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hne : i ≠ j := Finset.ne_of_mem_erase hi
          simp [ej, Ne.symm hne]
        rw [hprod_split, mul_assoc, factorial_mul_coeff_sum_X_pow n m _ hsum_sub]
      · have hnot : ¬ ej ≤ α := by
          intro hle
          have := hle j
          simp [ej] at this
          omega
        have haj : α j = 0 := by omega
        rw [if_neg hnot, mul_zero, haj, Nat.cast_zero, zero_mul]
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    norm_cast
    rw [hα, Nat.factorial_succ]

lemma chi_one_pos {n : ℕ} (lam : n.Partition) : 0 < chi lam (cyclePart 1) := by
  have hp1 : powerSumPoly (cyclePart (1 : Sym n)) =
      (∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)) ^ n := by
    unfold powerSumPoly
    change (((1 : Sym n).cycleType + Multiset.replicate (n - (1 : Sym n).support.card) 1).map _).prod = _
    simp
  have hchi : chi lam (cyclePart 1) =
      ∑ σ : Sym n,
        if deltaPerm σ ≤ partWeight lam then
          (Equiv.Perm.sign σ : ℤ) *
            MvPolynomial.coeff (partWeight lam - deltaPerm σ)
              ((∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)) ^ n)
        else 0 := by
    unfold chi
    rw [hp1, vandermondePoly_eq_sum, Finset.sum_mul, mvPoly_coeff_finset_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [smul_mul_assoc, MvPolynomial.coeff_smul, coeff_monomial_one_mul]
    split_ifs <;> simp
  let a : Fin n → ℕ := fun i ↦ partWeight lam i
  have hfac_pos : (0 : ℤ) < ∏ i : Fin n, ((a i).factorial : ℤ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  suffices hmul : 0 < (∏ i : Fin n, ((a i).factorial : ℤ)) * chi lam (cyclePart 1) by
    nlinarith
  rw [hchi, Finset.mul_sum]
  have hterm (σ : Sym n) :
      (∏ i : Fin n, ((a i).factorial : ℤ)) *
        (if deltaPerm σ ≤ partWeight lam then
          (Equiv.Perm.sign σ : ℤ) *
            MvPolynomial.coeff (partWeight lam - deltaPerm σ)
              ((∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)) ^ n)
        else 0) =
      (n.factorial : ℤ) * ((Equiv.Perm.sign σ : ℤ) *
        ∏ i : Fin n, ((a i).descFactorial (n - 1 - (σ i).val) : ℤ)) := by
    by_cases hle : deltaPerm σ ≤ partWeight lam
    · rw [if_pos hle]
      have hfac_eq (i : Fin n) :
          ((a i).factorial : ℤ) =
            ((a i).descFactorial (n - 1 - (σ i).val) : ℤ) *
              (((partWeight lam - deltaPerm σ) i).factorial : ℤ) := by
        have hi : n - 1 - (σ i).val ≤ a i := hle i
        have hnat := Nat.factorial_mul_descFactorial hi
        simp only [Finsupp.tsub_apply, deltaPerm_apply]
        exact_mod_cast ((mul_comm _ _).trans hnat).symm
      have hprod : (∏ i : Fin n, ((a i).factorial : ℤ)) =
          (∏ i : Fin n, ((a i).descFactorial (n - 1 - (σ i).val) : ℤ)) *
          (∏ i : Fin n, (((partWeight lam - deltaPerm σ) i).factorial : ℤ)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ hfac_eq i
      rw [hprod]
      have hmn := factorial_mul_coeff_sum_X_pow n n (partWeight lam - deltaPerm σ)
        (sum_partWeight_sub_deltaPerm lam σ hle)
      calc _ = (Equiv.Perm.sign σ : ℤ) *
              (∏ i : Fin n, ((a i).descFactorial (n - 1 - (σ i).val) : ℤ)) *
              ((∏ i : Fin n, (((partWeight lam - deltaPerm σ) i).factorial : ℤ)) *
                MvPolynomial.coeff (partWeight lam - deltaPerm σ)
                  ((∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)) ^ n)) := by ring
        _ = (Equiv.Perm.sign σ : ℤ) *
              (∏ i : Fin n, ((a i).descFactorial (n - 1 - (σ i).val) : ℤ)) *
              (n.factorial : ℤ) := by rw [hmn]
        _ = _ := by ring
    · rw [if_neg hle, mul_zero]
      have hex : ∃ i : Fin n, a i < n - 1 - (σ i).val := by
        by_contra hall
        push Not at hall
        exact hle hall
      obtain ⟨i, hi⟩ := hex
      have h0 : ∏ j : Fin n, ((a j).descFactorial (n - 1 - (σ j).val) : ℤ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi, Nat.cast_zero])
      rw [h0, mul_zero, mul_zero]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  apply mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have hdet :
      (∑ σ : Sym n, (Equiv.Perm.sign σ : ℤ) *
          ∏ i : Fin n, ((a i).descFactorial (n - 1 - (σ i).val) : ℤ)) =
        (Matrix.of fun i j : Fin n ↦ ((a i).descFactorial (n - 1 - j.val) : ℤ)).det := by
    rw [Matrix.det_apply]
    refine Fintype.sum_equiv (Equiv.inv (Sym n)) _ _ fun σ ↦ ?_
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
    congr 1
    refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
    simp
  rw [hdet]
  have hreidx :
      (Matrix.of fun i j : Fin n ↦ ((a i).descFactorial (n - 1 - j.val) : ℤ)) =
        Matrix.reindex Fin.revPerm Fin.revPerm
          (Matrix.of fun i j : Fin n ↦ (descPochhammer ℤ j.val).eval (a (Fin.rev i) : ℤ)) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Fin.revPerm_symm,
      Fin.revPerm_apply, Fin.rev_rev, descPochhammer_eval_eq_descFactorial, Fin.val_rev]
    congr 2
    omega
  rw [hreidx, Matrix.det_reindex_self,
    ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
      (fun i : Fin n ↦ (a (Fin.rev i) : ℤ))
      (fun j : Fin n ↦ descPochhammer ℤ j.val)
      (fun j ↦ descPochhammer_natDegree ℤ j.val)
      (fun j ↦ monic_descPochhammer ℤ j.val),
    Matrix.det_vandermonde]
  refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
  rw [Finset.mem_Ioi] at hj
  have hlt : a (Fin.rev i) < a (Fin.rev j) :=
    partWeight_strictAnti lam (Fin.rev_lt_rev.mpr hj)
  omega

/-! ### Step 6: Basis expansion, Parseval identity, and main theorem -/

theorem main_H1 :
    ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (Equiv.Perm (Fin n)) V), ρ.IsIrreducible →
      ∃ shape : n.Partition, ∀ g, (ρ.character g).re = (chi shape (cyclePart g) : ℝ) := by
  intro n V _ _ _ ρ hρ
  have _ : ρ.IsIrreducible := hρ
  have hcard_pos : (Fintype.card (Sym n) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hncard_ne : (Nat.card (Sym n) : ℂ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]; exact hcard_pos
  let _ : Invertible (Nat.card (Sym n) : ℂ) := invertibleOfNonzero hncard_ne
  choose rep hrep using cyclePart_surjective n
  let f : n.Partition → ℂ := fun p ↦ ρ.character (rep p)
  have hf_eq (g : Sym n) : ρ.character g = f (cyclePart g) := by
    show ρ.character g = ρ.character (rep (cyclePart g))
    have hconj : IsConj g (rep (cyclePart g)) :=
      cyclePart_eq_iff.mp (hrep (cyclePart g)).symm
    obtain ⟨c, hc⟩ := isConj_iff.mp hconj
    rw [← hc, Representation.char_conj]
  let B : (n.Partition → ℂ) → (n.Partition → ℂ) → ℂ := fun u w ↦
    (Fintype.card (Sym n) : ℂ)⁻¹ * ∑ g : Sym n, u (cyclePart g) * w (cyclePart g)
  let v : n.Partition → (n.Partition → ℂ) := fun lam p ↦ (chi lam p : ℂ)
  have hB_ortho (lam mu : n.Partition) : B (v lam) (v mu) = if lam = mu then 1 else 0 := by
    change (Fintype.card (Sym n) : ℂ)⁻¹ *
        ∑ g : Sym n, (chi lam (cyclePart g) : ℂ) * (chi mu (cyclePart g) : ℂ) = _
    have h := congrArg (Int.cast (R := ℂ)) (chi_orthogonality lam mu)
    push_cast at h
    rw [h]
    split_ifs with heq
    · exact inv_mul_cancel₀ hcard_pos
    · simp
  have hB_sum_left (c : n.Partition → ℂ) (u : n.Partition → (n.Partition → ℂ))
      (w : n.Partition → ℂ) :
      B (∑ i : n.Partition, c i • u i) w = ∑ i : n.Partition, c i * B (u i) w := by
    simp only [B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun g _ ↦ by ring
  have hB_sum_right (c : n.Partition → ℂ) (u : n.Partition → ℂ)
      (w : n.Partition → (n.Partition → ℂ)) :
      B u (∑ i : n.Partition, c i • w i) = ∑ i : n.Partition, c i * B u (w i) := by
    simp only [B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun g _ ↦ by ring
  have hv_li : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc mu
    have h0 : B (∑ lam : n.Partition, c lam • v lam) (v mu) = 0 := by
      rw [hc]
      simp [B]
    rw [hB_sum_left] at h0
    simp_rw [hB_ortho] at h0
    simpa using h0
  have hv_span : Submodule.span ℂ (Set.range v) = ⊤ :=
    hv_li.span_eq_top_of_card_eq_finrank' (Module.finrank_fintype_fun_eq_card ℂ).symm
  have hf_mem : f ∈ Submodule.span ℂ (Set.range v) := hv_span ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun ℂ] at hf_mem
  obtain ⟨c, hc⟩ := hf_mem
  choose k hk using fun lam : n.Partition ↦ inner_char_chi_eq_int ρ lam
  have hc_eq (mu : n.Partition) : c mu = (k mu : ℂ) := by
    have h1 : B f (v mu) = (k mu : ℂ) := by
      change (Fintype.card (Sym n) : ℂ)⁻¹ *
          ∑ g : Sym n, f (cyclePart g) * (chi mu (cyclePart g) : ℂ) = _
      simp_rw [← hf_eq]
      exact hk mu
    rw [← hc, hB_sum_left] at h1
    simp_rw [hB_ortho] at h1
    simpa using h1
  have hf_exp : f = ∑ lam : n.Partition, (k lam : ℂ) • v lam := by
    rw [← hc]
    refine Finset.sum_congr rfl fun lam _ ↦ by rw [hc_eq]
  have hBff_one : B f f = 1 := by
    have hchar_inv (g : Sym n) : ρ.character g⁻¹ = ρ.character g := by
      have hconj : IsConj g g⁻¹ := cyclePart_eq_iff.mp (cyclePart_inv g).symm
      obtain ⟨h, hh⟩ := isConj_iff.mp hconj
      rw [← hh, Representation.char_conj]
    have horth := Representation.char_orthonormal ρ ρ
    rw [if_pos ⟨Representation.Equiv.refl ρ⟩, Nat.card_eq_fintype_card] at horth
    change (Fintype.card (Sym n) : ℂ)⁻¹ * ∑ g : Sym n, f (cyclePart g) * f (cyclePart g) = 1
    simp_rw [← hf_eq]
    convert horth using 2
    refine Finset.sum_congr rfl fun g _ ↦ by rw [hchar_inv]
  have hBff_sum : B f f = ((∑ lam : n.Partition, (k lam) ^ 2 : ℤ) : ℂ) := by
    conv_lhs => rw [hf_exp]
    rw [hB_sum_left]
    simp_rw [hB_sum_right, hB_ortho]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Int.cast_sum, sq, Int.cast_mul]
  have hsum_sq : ∑ lam : n.Partition, (k lam) ^ 2 = 1 := by
    apply Int.cast_injective (α := ℂ)
    rw [← hBff_sum, hBff_one, Int.cast_one]
  have hex : ∃ shape : n.Partition, k shape ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ lam : n.Partition, (k lam) ^ 2 = 0 :=
      Finset.sum_eq_zero fun lam _ ↦ by simp [hall lam]
    omega
  obtain ⟨shape, hshape_ne⟩ := hex
  have hsq_pos : 1 ≤ (k shape) ^ 2 := by
    have hcases : k shape ≤ -1 ∨ 1 ≤ k shape := by omega
    rcases hcases with h | h <;> nlinarith
  have hsq_le : (k shape) ^ 2 ≤ 1 := by
    rw [← hsum_sq]
    exact Finset.single_le_sum (fun lam _ ↦ sq_nonneg (k lam)) (Finset.mem_univ shape)
  have hsq_eq : (k shape) ^ 2 = 1 := le_antisymm hsq_le hsq_pos
  have hrest_zero : ∀ lam : n.Partition, lam ≠ shape → k lam = 0 := by
    intro lam hne
    have hsum_erase : ∑ mu ∈ Finset.univ.erase shape, (k mu) ^ 2 = 0 := by
      have h := Finset.add_sum_erase Finset.univ (fun mu : n.Partition ↦ (k mu) ^ 2)
        (Finset.mem_univ shape)
      omega
    have hlam_sq : (k lam) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun mu _ ↦ sq_nonneg (k mu))).mp hsum_erase lam
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
    exact sq_eq_zero_iff.mp hlam_sq
  have hf_single : f = (k shape : ℂ) • v shape := by
    rw [hf_exp, Finset.sum_eq_single shape]
    · intro lam _ hne; simp [hrest_zero lam hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdim_pos : 0 < Module.finrank ℂ V := by
    have : IsSimpleModule (MonoidAlgebra ℂ (Sym n)) ρ.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hρ
    have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (Sym n)) ρ.asModule
    exact Module.finrank_pos
  have h1 : (Module.finrank ℂ V : ℂ) = (k shape : ℂ) * (chi shape (cyclePart 1) : ℂ) := by
    rw [← Representation.char_one ρ, hf_eq 1, hf_single]
    rfl
  have h1_int : (Module.finrank ℂ V : ℤ) = k shape * chi shape (cyclePart 1) := by
    apply Int.cast_injective (α := ℂ)
    simpa [Int.cast_mul] using h1
  have hchi_pos : 0 < chi shape (cyclePart 1) := chi_one_pos shape
  have hk_pm : k shape = 1 ∨ k shape = -1 := sq_eq_one_iff.mp hsq_eq
  have hk_one : k shape = 1 := by
    rcases hk_pm with h | h
    · exact h
    · exfalso
      rw [h] at h1_int
      omega
  refine ⟨shape, fun g ↦ ?_⟩
  rw [hf_eq g, hf_single, hk_one]
  simp [v]

end OMA.P_mo_420865_R1_H1

theorem OMA.solution : OMA.R_mo_420865_R1.H1 := by
  intro n V _ _ _ ρ hρ
  obtain ⟨shape, hshape⟩ := OMA.P_mo_420865_R1_H1.main_H1 n V ρ hρ
  refine ⟨shape, fun g ↦ ?_⟩
  rw [OMA.R_mo_420865_R1.entry_formula, OMA.R_mo_420865_R1.permPartition_parts]
  exact hshape g
