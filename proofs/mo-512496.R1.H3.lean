import OMAReductions.R_mo_512496_R1

namespace OMA.P_mo_512496_R1_H3

open OMA.S_mo_512496 Matrix SimpleGraph

private lemma det_sq_eq_of_equiv {M N : Type} [Fintype M] [DecidableEq M]
    (A : Matrix M N ℚ) (g₁ g₂ : M ≃ N) :
    (A.submatrix id g₁).det ^ 2 = (A.submatrix id g₂).det ^ 2 := by
  rw [show A.submatrix id g₁ = (A.submatrix id g₂).submatrix id (g₁.trans g₂.symm) by ext; simp,
    det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign (g₁.trans g₂.symm)) with h | h <;> simp [h]

private noncomputable def edgeInc {W : Type} [DecidableEq W] (e : Sym2 W) (u : W) : ℚ :=
  (if u = e.out.1 then 1 else 0) - if u = e.out.2 then 1 else 0

private lemma out_mk {W : Type} (a b : W) : Quot.out s(a, b) = (a, b) ∨ Quot.out s(a, b) = (b, a) :=
  (Sym2.mk_eq_mk_iff (p := Quot.out s(a, b)) (q := (a, b))).1 (Quot.out_eq _)

private lemma edgeInc_mk {W : Type} [DecidableEq W] {a b : W} (hab : a ≠ b) (u : W) :
    edgeInc s(a, b) u = (if (Quot.out s(a, b)).1 = a then 1 else -1) *
      ((if u = a then 1 else 0) - if u = b then 1 else 0) := by
  rcases out_mk a b with h | h <;> simp [edgeInc, h, hab.symm]

private lemma lapMatrix_eq_sum_edgeInc {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (u w : W) :
    G.lapMatrix ℚ u w = ∑ e ∈ G.edgeFinset, edgeInc e u * edgeInc e w := by
  have h (e) (he : e ∈ G.edgeFinset) : edgeInc e u * edgeInc e w =
      if u = w then (if u ∈ e then 1 else 0) else -(if s(u, w) = e then 1 else 0) := by
    induction e using Sym2.ind with | _ a b => ?_
    have := G.ne_of_adj (by simpa using he)
    rcases out_mk a b with h | h <;> simp only [edgeInc, h] <;> clear h <;>
      by_cases u = a <;> by_cases u = b <;> by_cases w = a <;> by_cases w = b <;> simp_all [eq_comm]
  rw [Finset.sum_congr rfl h]
  by_cases huw : u = w
  · subst huw
    simp [lapMatrix, degMatrix, Finset.sum_boole, ← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree]
  · simp [lapMatrix, degMatrix, huw, Finset.sum_ite_eq]

private noncomputable def minorSq {M N : Type} [Fintype M] [DecidableEq M]
    (B : Matrix M N ℚ) (S : Finset N) : ℚ :=
  if h : S.card = Fintype.card M then
    (B.submatrix id fun i => (Fintype.equivOfCardEq (by simp [h]) i : S).val).det ^ 2
  else 0

private lemma minorSq_eq_of_equiv {M N : Type} [Fintype M] [DecidableEq M]
    (B : Matrix M N ℚ) (S : Finset N) (g : M ≃ S) :
    minorSq B S = (B.submatrix id fun i => (g i).val).det ^ 2 := by
  rw [minorSq, dif_pos (by simpa using (Fintype.card_congr g).symm)]
  exact det_sq_eq_of_equiv (of fun i (e : S) => B i e) _ g

private lemma det_mul_transpose_eq_sum_powersetCard {M N : Type}
    [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (B : Matrix M N ℚ) :
    (B * B.transpose).det =
      ∑ S ∈ (Finset.univ : Finset N).powersetCard (Fintype.card M), minorSq B S := by
  classical
  rw [Matrix.det_apply']
  have hexp (σ : Equiv.Perm M) :
      ((Equiv.Perm.sign σ : ℤ) : ℚ) * (∏ i : M, (B * B.transpose) (σ i) i) =
        ∑ f : M → N, (∏ i : M, B i (f i)) *
          (((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i : M, B (σ i) (f i)) := by
    have hprod : (∏ i : M, (B * B.transpose) (σ i) i) =
        ∑ f : M → N, ∏ i : M, (B (σ i) (f i) * B i (f i)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      have hps := Finset.prod_univ_sum (fun _ : M => (Finset.univ : Finset N))
        (fun i j => B (σ i) j * B i j)
      simpa using hps
    rw [hprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  have hsum_step : (∑ σ : Equiv.Perm M, ((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i : M, (B * B.transpose) (σ i) i) =
      ∑ σ : Equiv.Perm M, ∑ f : M → N, (∏ i : M, B i (f i)) *
        (((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i : M, B (σ i) (f i)) :=
    Finset.sum_congr rfl fun σ _ => hexp σ
  rw [hsum_step, Finset.sum_comm]
  have hinner (f : M → N) :
      (∑ x : Equiv.Perm M, (∏ i : M, B i (f i)) *
        (((Equiv.Perm.sign x : ℤ) : ℚ) * ∏ i : M, B (x i) (f i))) =
      (∏ i : M, B i (f i)) * (B.submatrix id f).det := by
    rw [← Finset.mul_sum, Matrix.det_apply']
    rfl
  simp_rw [hinner]
  let Inj : Finset (M → N) := Finset.univ.filter Function.Injective
  have hfilter : (∑ f : M → N, (∏ i : M, B i (f i)) * (B.submatrix id f).det) =
      ∑ f ∈ Inj, (∏ i : M, B i (f i)) * (B.submatrix id f).det := by
    refine (Finset.sum_subset (Finset.subset_univ Inj) ?_).symm
    intro f _ hf
    have hnot : ¬Function.Injective f := fun hi => hf (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hi⟩)
    unfold Function.Injective at hnot
    push Not at hnot
    obtain ⟨i₁, i₂, hfeq, hne⟩ := hnot
    have hdet0 : (B.submatrix id f).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun k => by simp [Matrix.submatrix_apply, hfeq])
    rw [hdet0, mul_zero]
  rw [hfilter]
  let P := (Finset.univ : Finset N).powersetCard (Fintype.card M)
  have hmaps : ∀ f ∈ Inj, Finset.univ.image f ∈ P := by
    intro f hf
    have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hScard : S.card = Fintype.card M := (Finset.mem_powersetCard.mp hS).2
  let g₀ : M ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hScard])
  let B₀ : Matrix M M ℚ := B.submatrix id (fun i : M => (g₀ i).val)
  have hminor : minorSq B S = B₀.det ^ 2 := minorSq_eq_of_equiv B S g₀
  rw [hminor]
  let φ : Equiv.Perm M → (M → N) := fun τ i => (g₀ (τ i)).val
  have hbij : (∑ f ∈ Inj.filter (fun f => Finset.univ.image f = S),
      (∏ i : M, B i (f i)) * (B.submatrix id f).det) =
      ∑ τ ∈ (Finset.univ : Finset (Equiv.Perm M)),
        (∏ i : M, B i (φ τ i)) * (B.submatrix id (φ τ)).det := by
    refine (Finset.sum_bij (fun τ _ => φ τ) ?_ ?_ ?_ ?_).symm
    · intro τ _
      have hinj_φ : Function.Injective (φ τ) :=
        Subtype.val_injective.comp (g₀.injective.comp τ.injective)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj_φ⟩, ?_⟩
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, φ]
      constructor
      · rintro ⟨i, rfl⟩
        exact (g₀ (τ i)).property
      · intro hy
        exact ⟨τ.symm (g₀.symm ⟨y, hy⟩), by simp⟩
    · intro τ₁ _ τ₂ _ hφ
      ext i
      have h1 : (g₀ (τ₁ i)).val = (g₀ (τ₂ i)).val := congrFun hφ i
      exact g₀.injective (Subtype.ext h1)
    · intro f hf
      obtain ⟨hf_inj_mem, hf_img⟩ := Finset.mem_filter.mp hf
      have hf_inj : Function.Injective f := (Finset.mem_filter.mp hf_inj_mem).2
      let fS : M → S := fun i => ⟨f i, by rw [← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
      have hfS_inj : Function.Injective fS := fun i₁ i₂ h => hf_inj (congrArg Subtype.val h)
      have hfS_bij : Function.Bijective fS :=
        (Fintype.bijective_iff_injective_and_card fS).mpr
          ⟨hfS_inj, by rw [Fintype.card_coe, hScard]⟩
      let ef : M ≃ S := Equiv.ofBijective fS hfS_bij
      let τ : Equiv.Perm M := ef.trans g₀.symm
      refine ⟨τ, Finset.mem_univ τ, ?_⟩
      funext i
      change (g₀ (g₀.symm (ef i))).val = f i
      rw [Equiv.apply_symm_apply]
      rfl
    · intro τ _
      rfl
  rw [hbij]
  have hperm (τ : Equiv.Perm M) :
      (B.submatrix id (φ τ)).det = ((Equiv.Perm.sign τ : ℤ) : ℚ) * B₀.det := by
    have hsub : B.submatrix id (φ τ) = B₀.submatrix id τ := by
      ext i j
      rfl
    rw [hsub, Matrix.det_permute']
  simp_rw [hperm]
  have hpull : (∑ τ : Equiv.Perm M,
      (∏ i : M, B i (φ τ i)) * (((Equiv.Perm.sign τ : ℤ) : ℚ) * B₀.det)) =
      (∑ τ : Equiv.Perm M, ((Equiv.Perm.sign τ : ℤ) : ℚ) * ∏ i : M, B₀ᵀ (τ i) i) * B₀.det := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hp : (∏ i : M, B i (φ τ i)) = ∏ i : M, B₀ᵀ (τ i) i := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [B₀, φ, Matrix.transpose_apply, Matrix.submatrix_apply]
    rw [hp]
    ring
  rw [hpull]
  have hdetT : (∑ τ : Equiv.Perm M, ((Equiv.Perm.sign τ : ℤ) : ℚ) * ∏ i : M, B₀ᵀ (τ i) i) =
      B₀.det := by
    rw [← Matrix.det_transpose B₀, Matrix.det_apply']
  rw [hdetT, sq]

private def graphOfEdges {W : Type} (G : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel G.Adj] (S : Finset {e : Sym2 W // e ∈ G.edgeFinset}) : SimpleGraph W :=
  SimpleGraph.fromEdgeSet (Subtype.val '' (S : Set {e : Sym2 W // e ∈ G.edgeFinset}))

private lemma graphOfEdges_adj {W : Type} (G : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel G.Adj] (S : Finset {e : Sym2 W // e ∈ G.edgeFinset}) (a b : W) :
    (graphOfEdges G S).Adj a b ↔ ∃ e ∈ S, e.val = s(a, b) := by
  dsimp only [graphOfEdges]
  rw [SimpleGraph.fromEdgeSet_adj]
  simp only [Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨⟨e, heS, heq⟩, _⟩
    exact ⟨e, heS, heq⟩
  · rintro ⟨e, heS, heq⟩
    have hadj : G.Adj a b := by
      have hm := e.property
      rw [heq, SimpleGraph.mem_edgeFinset] at hm
      exact hm
    exact ⟨⟨e, heS, heq⟩, G.ne_of_adj hadj⟩

private lemma graphOfEdges_le {W : Type} (G : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel G.Adj] (S : Finset {e : Sym2 W // e ∈ G.edgeFinset}) :
    graphOfEdges G S ≤ G := by
  intro a b hadj
  obtain ⟨e, _, heq⟩ := (graphOfEdges_adj G S a b).mp hadj
  have hm := e.property
  rw [heq, SimpleGraph.mem_edgeFinset] at hm
  exact hm

private lemma graphOfEdges_edgeFinset {W : Type} (G : SimpleGraph W) [Fintype W] [DecidableEq W]
    [DecidableRel G.Adj] (S : Finset {e : Sym2 W // e ∈ G.edgeFinset})
    [DecidableRel (graphOfEdges G S).Adj] :
    (graphOfEdges G S).edgeFinset = S.map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext e₀
  simp only [SimpleGraph.mem_edgeFinset, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  induction e₀ using Sym2.ind with
  | _ a b =>
    exact graphOfEdges_adj G S a b

private lemma tree_minor {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (root : W)
    (S : Finset {e : Sym2 W // e ∈ G.edgeFinset}) (hS : S.card = Fintype.card {u : W // u ≠ root})
    (hT : (graphOfEdges G S).IsTree) :
    minorSq (of fun (x : {u : W // u ≠ root}) (e : {e : Sym2 W // e ∈ G.edgeFinset}) =>
      edgeInc e.val x.val) S = 1 := by
  let H := graphOfEdges G S
  have key (v : {u // u ≠ root}) : ∃ u, H.Adj v u ∧ H.dist u root < H.dist v root := by
    obtain ⟨v, hv⟩ := v
    obtain ⟨_ | ⟨h, q⟩, hp⟩ := hT.connected.exists_walk_length_eq_dist v root
    · exact (hv rfl).elim
    · exact ⟨_, h, by have := dist_le q; simp [H] at hp ⊢; omega⟩
  choose par hadj hlt using key
  choose q hq hq' using fun v => (graphOfEdges_adj G S _ _).1 (hadj v)
  let p : {u // u ≠ root} → S := fun v => ⟨q v, hq v⟩
  have hp : Function.Injective p := fun v w h => by
    have := congrArg (fun z : S => z.1.1) h
    simp only [p, hq'] at this
    rcases Sym2.eq_iff.1 this with ⟨h, -⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h
    · exact (lt_asymm (h2 ▸ hlt v) (h1 ▸ hlt w)).elim
  let _ : LinearOrder {u // u ≠ root} := LinearOrder.lift' (fun v => toLex (H.dist v root, Fintype.equivFin _ v))
    fun v w h => (Fintype.equivFin _).injective (Prod.ext_iff.1 h).2
  rw [minorSq_eq_of_equiv _ S (Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).2
    ⟨hp, by simp [hS]⟩)), det_of_isUpperTriangular fun i j (h : j < i) => ?_, ← Finset.prod_pow]
  · exact Finset.prod_eq_one fun i _ => by
      have := (hadj i).ne
      simp [p, hq', edgeInc_mk this, this, ite_pow]
  · have := (Prod.Lex.toLex_lt_toLex'.1 h).1
    have h2 : ↑i ≠ par j := fun e => by have := hlt j; rw [← e] at this; omega
    simp [p, hq', edgeInc_mk (hadj j).ne, h2, Subtype.coe_ne_coe.2 h.ne']

private lemma minorSq_eq_zero_of_not_tree {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (root : W)
    (S : Finset {e : Sym2 W // e ∈ G.edgeFinset})
    (hScard : S.card = Fintype.card {u : W // u ≠ root})
    (hnot : ¬(graphOfEdges G S).IsTree) :
    minorSq (Matrix.of fun (x : {u : W // u ≠ root}) (e : {e : Sym2 W // e ∈ G.edgeFinset}) =>
      edgeInc e.val x.val) S = 0 := by
  classical
  let V' := {u : W // u ≠ root}
  let E := {e : Sym2 W // e ∈ G.edgeFinset}
  let B : Matrix V' E ℚ := Matrix.of fun x e => edgeInc e.val x.val
  let H := graphOfEdges G S
  have hV_card : Fintype.card W = Fintype.card V' + 1 :=
    (Fintype.card_congr (Equiv.optionSubtypeNe root)).symm.trans Fintype.card_option
  obtain ⟨u₀, hu₀_not_root⟩ : ∃ u₀, ¬H.Reachable u₀ root := by
    by_contra! h
    exact hnot (H.isTree_iff_connected_and_card.2 ⟨@Connected.mk _ _ (fun u v => (h u).trans (h v).symm) ⟨root⟩, by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← H.edgeFinset_card,
        graphOfEdges_edgeFinset G S, Finset.card_map, hScard, hV_card]⟩)
  have hu₀_ne : u₀ ≠ root :=
    fun h => hu₀_not_root (h ▸ SimpleGraph.Reachable.refl (G := H) root)
  let g₀ : V' ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hScard])
  rw [minorSq_eq_of_equiv B S g₀]
  let M_S : Matrix V' V' ℚ := B.submatrix id (fun i : V' => (g₀ i).val)
  suffices hdet0 : M_S.det = 0 by
    change M_S.det ^ 2 = 0
    rw [hdet0, zero_pow (by norm_num)]
  rw [← Matrix.det_transpose]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  let w : V' → ℚ := fun x => if H.Reachable x.val u₀ then 1 else 0
  have hw_ne : w ≠ 0 := by
    intro hz
    have h1 : w ⟨u₀, hu₀_ne⟩ = 0 := congrFun hz ⟨u₀, hu₀_ne⟩
    have h2 : w ⟨u₀, hu₀_ne⟩ = 1 := if_pos (SimpleGraph.Reachable.refl u₀)
    linarith
  refine ⟨w, hw_ne, ?_⟩
  ext y
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, M_S, B,
    Matrix.submatrix_apply, Matrix.of_apply, id_eq]
  rcases g₀ y with ⟨⟨e_val, he_G⟩, he_S⟩
  dsimp only
  induction e_val using Sym2.ind with
  | _ a b =>
    have hadj_H : H.Adj a b := (graphOfEdges_adj G S a b).mpr ⟨⟨s(a, b), he_G⟩, he_S, rfl⟩
    have hab : a ≠ b := H.ne_of_adj hadj_H
    by_cases hra : H.Reachable a u₀
    · have hrb : H.Reachable b u₀ := hadj_H.symm.reachable.trans hra
      have ha_ne : a ≠ root := fun h => hu₀_not_root (h ▸ hra.symm)
      have hb_ne : b ≠ root := fun h => hu₀_not_root (h ▸ hrb.symm)
      let xa : V' := ⟨a, ha_ne⟩
      let xb : V' := ⟨b, hb_ne⟩
      have hxab : xa ≠ xb := fun h => hab (congrArg Subtype.val h)
      have hterm (x : V') : edgeInc s(a, b) x.val * w x =
          (if (Quot.out s(a, b)).1 = a then (1 : ℚ) else -1) *
            ((if x = xa then 1 else 0) - (if x = xb then 1 else 0)) := by
        rw [edgeInc_mk hab x.val]
        by_cases hxa : x = xa
        · subst hxa
          have hwa : w xa = 1 := if_pos hra
          have hxa_b : xa.val ≠ b := hab
          rw [hwa, if_pos (rfl : xa.val = a), if_neg hxa_b, if_pos (rfl : xa = xa), if_neg hxab,
            mul_one]
        · by_cases hxb : x = xb
          · subst hxb
            have hwb : w xb = 1 := if_pos hrb
            have hxb_a : xb.val ≠ a := hab.symm
            rw [hwb, if_neg hxb_a, if_pos (rfl : xb.val = b), if_neg hxa, if_pos (rfl : xb = xb),
              mul_one]
          · have hna : x.val ≠ a := fun h => hxa (Subtype.ext h)
            have hnb : x.val ≠ b := fun h => hxb (Subtype.ext h)
            rw [if_neg hxa, if_neg hxb, if_neg hna, if_neg hnb]
            split_ifs <;> ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_ite_eq' Finset.univ xa (fun _ => (1 : ℚ)),
        Finset.sum_ite_eq' Finset.univ xb (fun _ => (1 : ℚ)),
        if_pos (Finset.mem_univ xa), if_pos (Finset.mem_univ xb), sub_self, mul_zero]
    · have hrb : ¬H.Reachable b u₀ := fun hb => hra (hadj_H.reachable.trans hb)
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [edgeInc_mk hab x.val]
      by_cases hxa : x.val = a
      · have hw0 : w x = 0 := if_neg (hxa ▸ hra)
        rw [hw0, mul_zero]
      · by_cases hxb : x.val = b
        · have hw0 : w x = 0 := if_neg (hxb ▸ hrb)
          rw [hw0, mul_zero]
        · simp [hxa, hxb]

theorem kirchhoff_general {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (root : W) :
    let ι (x : {u : W // u ≠ root}) : W := x.val
    (trees G : ℚ) = ((G.lapMatrix ℚ).submatrix ι ι).det := by
  classical
  intro ι
  let V' := {u : W // u ≠ root}
  let E := {e : Sym2 W // e ∈ G.edgeFinset}
  let B : Matrix V' E ℚ := Matrix.of fun x e => edgeInc e.val x.val
  have hlap : (G.lapMatrix ℚ).submatrix ι ι = B * B.transpose := by
    ext x y
    simp only [Matrix.submatrix_apply, ι, Matrix.mul_apply, Matrix.transpose_apply, B,
      Matrix.of_apply, lapMatrix_eq_sum_edgeInc G x.val y.val]
    exact (Finset.sum_coe_sort G.edgeFinset
      (fun e => edgeInc e x.val * edgeInc e y.val)).symm
  rw [hlap, det_mul_transpose_eq_sum_powersetCard B]
  let P := (Finset.univ : Finset E).powersetCard (Fintype.card V')
  have hminor_eval : ∀ S ∈ P,
      minorSq B S = if (graphOfEdges G S).IsTree then 1 else 0 := by
    intro S hS
    have hScard : S.card = Fintype.card V' := (Finset.mem_powersetCard.mp hS).2
    by_cases htree : (graphOfEdges G S).IsTree
    · rw [if_pos htree]
      exact tree_minor G root S hScard htree
    · rw [if_neg htree]
      exact minorSq_eq_zero_of_not_tree G root S hScard htree
  rw [Finset.sum_congr rfl hminor_eval, Finset.sum_boole]
  congr 1
  unfold trees
  rw [Nat.card_eq_fintype_card]
  have hV_card : Fintype.card W = Fintype.card V' + 1 :=
    (Fintype.card_congr (Equiv.optionSubtypeNe root)).symm.trans Fintype.card_option
  let TreeSub := {T : SimpleGraph W // T ≤ G ∧ T.IsTree}
  let edgesOf (T : SimpleGraph W) : Finset E :=
    Finset.univ.filter (fun e : E => e.val ∈ T.edgeSet)
  have hgraph_edgesOf (T : SimpleGraph W) (hTG : T ≤ G) :
      graphOfEdges G (edgesOf T) = T := by
    ext a b
    rw [graphOfEdges_adj]
    constructor
    · rintro ⟨e, he, heq⟩
      have hm : e.val ∈ T.edgeSet := (Finset.mem_filter.mp he).2
      rw [heq] at hm
      simpa using hm
    · intro hadj
      have heG : s(a, b) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (hTG hadj)
      refine ⟨⟨s(a, b), heG⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hadj⟩
  have hedgesOf_graph (S : Finset E) : edgesOf (graphOfEdges G S) = S := by
    ext e
    simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases e with ⟨e_val, heG⟩
    induction e_val using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, graphOfEdges_adj]
      constructor
      · rintro ⟨e', he'S, heq⟩
        have : e' = ⟨s(a, b), heG⟩ := Subtype.ext heq
        rwa [← this]
      · intro hmem
        exact ⟨⟨s(a, b), heG⟩, hmem, rfl⟩
  let eq_trees : TreeSub ≃ {S : Finset E // S ∈ P ∧ (graphOfEdges G S).IsTree} :=
    { toFun := fun ⟨T, hTG, hT⟩ =>
        ⟨edgesOf T,
         ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            have h1 : ((graphOfEdges G (edgesOf T)).edgeFinset).card = (edgesOf T).card := by
              rw [graphOfEdges_edgeFinset G (edgesOf T), Finset.card_map]
            rw [hgraph_edgesOf T hTG] at h1
            have h2 := hT.card_edgeFinset
            omega⟩,
          by rwa [hgraph_edgesOf T hTG]⟩⟩
      invFun := fun ⟨S, _, hS_tree⟩ =>
        ⟨graphOfEdges G S, graphOfEdges_le G S, hS_tree⟩
      left_inv := fun ⟨T, hTG, _⟩ => Subtype.ext (hgraph_edgesOf T hTG)
      right_inv := fun ⟨S, _, _⟩ => Subtype.ext (hedgesOf_graph S) }
  rw [Fintype.card_congr eq_trees, Fintype.card_subtype]
  congr 1; ext; simp

end OMA.P_mo_512496_R1_H3

theorem OMA.solution : OMA.R_mo_512496_R1.H3 := by
  intro k fork _
  exact @OMA.P_mo_512496_R1_H3.kirchhoff_general
    {p : OMA.S_mo_512496.Square k // p.1.1 ≠ p.2.1} _ _
    (OMA.S_mo_512496.signed k fork)
    (Classical.decRel (OMA.S_mo_512496.signed k fork).Adj)
    ⟨((0, false), (1, true)), by simp⟩
