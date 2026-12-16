import OMAReductions.R_wp_is_every_finitely_presented_periodic_group_finite_R1

/-!
A finite quotient separating a given element can be chosen of least order.
Then every nontrivial normal subgroup contains the image of that element.
A uniform bound for these quotients allows all finite tests to be replaced
by a finite collection of permutation representations.

Their common kernel has no proper subgroup of finite index. If nontrivial,
it is finitely generated, so it maps onto an infinite simple group.
-/

namespace OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1_H2_R2

/-- Bound only the finite quotients with a nonidentity element common to
all nontrivial normal subgroups. The bound may depend on the presentation. -/
def H1 : Prop :=
  ∀ (n : ℕ) (R : Finset (FreeGroup (Fin n))), 2 ≤ n → R.Nonempty →
    let G := PresentedGroup (R : Set (FreeGroup (Fin n)))
    IsMulTorsion G → ∃ b : ℕ, ∀ (Q : Type) [Group Q] [Finite Q] (f : G →* Q),
      Function.Surjective f →
      (∃ q : Q, q ≠ 1 ∧ ∀ L : Subgroup Q, L.Normal → L ≠ ⊥ → q ∈ L) →
      Nat.card Q ≤ b

/-- Exclude infinite simple images of the finite residual when it has
finite index and no proper subgroup of finite index. -/
def H2 : Prop :=
  ∀ (n : ℕ) (R : Finset (FreeGroup (Fin n))), 2 ≤ n → R.Nonempty →
    let G := PresentedGroup (R : Set (FreeGroup (Fin n)))
    IsMulTorsion G → ∀ H : Subgroup G, H.Normal → H.FiniteIndex → Group.FG H →
      (∀ U : Subgroup H, U.FiniteIndex → U = ⊤) →
      ∀ (S : Type) [Group S] [IsSimpleGroup S] [Infinite S] (π : H →* S),
        ¬ Function.Surjective π

variable {G : Type} [Group G]

private theorem separate {x : G} (N : Subgroup G) [N.Normal] [N.FiniteIndex] (hx : x ∉ N) :
    ∃ (K : Subgroup G) (_ : K.Normal) (_ : K.FiniteIndex), x ∉ K ∧
      ∀ L : Subgroup (G ⧸ K), L.Normal → L ≠ ⊥ → (QuotientGroup.mk' K) x ∈ L := by
  classical
  let P (d : ℕ) := ∃ K : Subgroup G, K.Normal ∧ K.FiniteIndex ∧ x ∉ K ∧ K.index = d
  have hp : ∃ d, P d := ⟨_, N, inferInstance, inferInstance, hx, rfl⟩
  obtain ⟨K, hK, hfin, hxK, he⟩ := Nat.find_spec hp
  refine ⟨K, hK, hfin, hxK, ?_⟩
  intro L hL hn
  let f := QuotientGroup.mk' K
  have hker : Subgroup.comap f ⊥ = K := QuotientGroup.ker_mk' K
  have hlt : K < L.comap f := by
    have hi := Subgroup.comap_injective (QuotientGroup.mk'_surjective K)
    exact lt_of_le_of_ne (hker.symm.trans_le (Subgroup.comap_mono bot_le))
      (fun e => hn (hi (e.symm.trans hker.symm)))
  by_contra hout
  have hf := Subgroup.finiteIndex_of_le hlt.le
  have hmin := Nat.find_min' hp (show P (L.comap f).index from
    ⟨_, hL.comap f, hf, hout, rfl⟩)
  exact (Subgroup.index_strictAnti hlt).not_ge (he.trans_le hmin)

private theorem finite_representations [Group.FG G] (F : Type) [Group F] [Finite F] :
    Finite (G →* F) := by
  obtain ⟨s, hs, hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let := hf.to_subtype
  refine Finite.of_injective (fun f : G →* F => fun x : s => f x) ?_
  intro f g he
  exact MonoidHom.eq_of_eqOn_dense hs (fun x hx => congrFun he ⟨x, hx⟩)

private theorem finite_tests [Group.FG G] (b : ℕ)
    (bound : ∀ (Q : Type) [Group Q] [Finite Q] (f : G →* Q),
      Function.Surjective f →
      (∃ q : Q, q ≠ 1 ∧ ∀ L : Subgroup Q, L.Normal → L ≠ ⊥ → q ∈ L) →
      Nat.card Q ≤ b) :
    ∃ H : Subgroup G, H.Normal ∧ H.FiniteIndex ∧
      ∀ N : Subgroup G, N.Normal → N.FiniteIndex → H ≤ N := by
  let H := ⨅ i : Fin (b+1), ⨅ f : G →* Equiv.Perm (Fin i.val), f.ker
  have hn : H.Normal := by
    constructor
    intro x hx y
    simp only [H, Subgroup.mem_iInf] at hx ⊢
    exact fun i f => (inferInstance : f.ker.Normal).conj_mem x (hx i f) y
  have hf : H.FiniteIndex := by
    apply Subgroup.finiteIndex_iInf
    intro i
    let := finite_representations (G := G) (Equiv.Perm (Fin i.val))
    exact Subgroup.finiteIndex_iInf fun f => Subgroup.finiteIndex_ker f
  refine ⟨H, hn, hf, ?_⟩
  intro N hN hfin x hx
  by_contra hxN
  obtain ⟨K, hK, hfi, hxK, hmon⟩ := separate N hxN
  let q := QuotientGroup.mk' K
  have hne : q x ≠ 1 := fun e => hxK ((QuotientGroup.eq_one_iff x).mp e)
  have hb := bound (G ⧸ K) q (QuotientGroup.mk'_surjective K) ⟨q x, hne, hmon⟩
  let i : Fin (b+1) := ⟨Nat.card (G ⧸ K), Nat.lt_succ_of_le hb⟩
  let e := (Finite.equivFin (G ⧸ K)).permCongrHom
  let a := MulAction.toPermHom (G ⧸ K) (G ⧸ K)
  let f : G →* Equiv.Perm (Fin i.val) := e.toMonoidHom.comp (a.comp q)
  have he : e (a (q x)) = 1 := (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx i) f)
  apply hne
  have ha : Function.Injective a := MulAction.toPerm_injective
  exact ha (e.injective (he.trans (by rw [map_one, map_one])))

private theorem no_finite_index (H : Subgroup G) [H.FiniteIndex]
    (hmin : ∀ N : Subgroup G, N.Normal → N.FiniteIndex → H ≤ N)
    (U : Subgroup H) (hu : U.FiniteIndex) : U = ⊤ := by
  let K := U.map H.subtype
  have hk : K.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, Subgroup.index_map_subtype]
    exact mul_ne_zero hu.index_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hle := (hmin K.normalCore K.normalCore_normal K.finiteIndex_normalCore).trans
    K.normalCore_le
  apply top_unique
  intro x _
  obtain ⟨y, hy, hxy⟩ := Subgroup.mem_map.mp (hle x.property)
  have hey : y = x := Subtype.ext hxy
  exact hey ▸ hy

-- A directed union of proper normal subgroups cannot contain a finite
-- generating set. This provides the chain bound for maximality.
private theorem maximal_kernel [Group.FG G] [Nontrivial G] :
    ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊤ ∧
      ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → M ≤ N → N ≤ M := by
  classical
  let A := {N : Subgroup G | N.Normal ∧ N ≠ ⊤}
  have chains : ∀ c ⊆ A, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ U ∈ A, ∀ z ∈ c, z ≤ U := by
    intro c hc hchain y hy
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    have hd := hchain.directedOn.directed_val
    let U := ⨆ i : c, i.val
    have hu : U.Normal := by
      constructor
      intro x hx g
      obtain ⟨i, hi⟩ := (Subgroup.mem_iSup_of_directed hd).mp hx
      exact (Subgroup.mem_iSup_of_directed hd).mpr
        ⟨i, (hc i.property).1.conj_mem x hi g⟩
    refine ⟨U, ⟨hu, ?_⟩, fun z hz => le_iSup (fun i : c => i.val) ⟨z, hz⟩⟩
    intro ht
    have cover (s : Finset G) : ∃ i : c, ∀ x ∈ s, x ∈ i.val := by
      induction s using Finset.induction_on with
      | empty => exact ⟨⟨y, hy⟩, by simp⟩
      | @insert a s _ ih =>
        obtain ⟨i, hi⟩ := ih
        have ha : a ∈ U := ht.symm ▸ Subgroup.mem_top a
        obtain ⟨j, hj⟩ := (Subgroup.mem_iSup_of_directed hd).mp ha
        obtain ⟨k, hik, hjk⟩ := hd i j
        refine ⟨k, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact hjk hj
        · exact hik (hi x hxs)
    obtain ⟨s, hs, hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
    obtain ⟨i, hi⟩ := cover hf.toFinset
    apply (hc i.property).2
    apply top_unique
    rw [← hs, Subgroup.closure_le]
    exact fun x hx => hi x (hf.mem_toFinset.mpr hx)
  obtain ⟨M, _, hm⟩ := zorn_le_nonempty₀ A chains ⊥ ⟨inferInstance, bot_ne_top⟩
  exact ⟨M, hm.1.1, hm.1.2, fun _ hn hne hle => hm.2 ⟨hn, hne⟩ hle⟩

private theorem simple_image [Group.FG G] [Nontrivial G]
    (hindex : ∀ U : Subgroup G, U.FiniteIndex → U = ⊤) :
    ∃ (S : Type) (_ : Group S) (_ : IsSimpleGroup S) (_ : Infinite S) (π : G →* S),
      Function.Surjective π := by
  obtain ⟨M, hn, hproper, hmax⟩ := maximal_kernel (G := G)
  have hnt : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.mpr hproper
  have hinf : Infinite (G ⧸ M) :=
    ⟨fun _ => hproper (hindex M Subgroup.finiteIndex_of_finite_quotient)⟩
  let f := QuotientGroup.mk' M
  have hs : IsSimpleGroup (G ⧸ M) := by
    constructor
    intro L hL
    have hi := Subgroup.comap_injective (QuotientGroup.mk'_surjective M)
    have hk : Subgroup.comap f ⊥ = M := QuotientGroup.ker_mk' M
    by_cases ht : L.comap f = ⊤
    · exact Or.inr (hi (ht.trans (Subgroup.comap_top f).symm))
    have hle : M ≤ L.comap f := hk.symm.trans_le (Subgroup.comap_mono bot_le)
    exact Or.inl (hi ((le_antisymm (hmax _ (hL.comap f) ht hle) hle).trans hk.symm))
  exact ⟨G ⧸ M, inferInstance, hs, hinf, f, QuotientGroup.mk'_surjective M⟩

theorem main : H1 → H2 → OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1.H2 := by
  intro h1 h2 n R hn hr ht
  let G := PresentedGroup (R : Set (FreeGroup (Fin n)))
  have hfg : Group.FG G := Group.fg_iff.mpr
    ⟨_, PresentedGroup.closure_range_of (R : Set (FreeGroup (Fin n))), Set.finite_range _⟩
  obtain ⟨b, hb⟩ := h1 n R hn hr ht
  obtain ⟨H, hnorm, hfin, hmin⟩ := finite_tests (G := G) b hb
  have hindex := no_finite_index H hmin
  have hgen := Subgroup.fg_of_index_ne_zero H
  rcases subsingleton_or_nontrivial H with hs | hs
  · apply Nat.finite_of_card_ne_zero
    rw [← H.index_mul_card, Nat.card_eq_one_iff_unique.mpr ⟨hs, inferInstance⟩, mul_one]
    exact hfin.index_ne_zero
  obtain ⟨S, _, hsimple, hinf, π, hπ⟩ := simple_image hindex
  exact (h2 n R hn hr ht H hnorm hfin hgen hindex S π hπ).elim

end OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1_H2_R2
