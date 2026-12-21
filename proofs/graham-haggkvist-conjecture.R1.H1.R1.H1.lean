import OMAReductions.R_graham_haggkvist_conjecture_R1_H1_R1

/-!
# Proof of graham-haggkvist-conjecture.R1.H1.R1.H1: P_4-decomposition of 8-regular bipartite graphs

Proves `OMA.R_graham_haggkvist_conjecture_R1_H1_R1.H1` unconditionally: every finite bipartite
`8`-regular simple graph decomposes into edge-disjoint copies of the 4-edge path `P_4`.

Method:
1. By König/Hall 1-factorization (`one_factorization`), decompose the edges between bipartition
   classes `A` and `B` into `8` edge-disjoint perfect matchings `τ : Fin 8 → (A ≃ B)`.
2. Group them into two blocks of `4` matchings `(m0, m1, m2, m3)`.
3. For each block, let `π = m0.symm.trans m1 : Equiv.Perm B`. Every `b : B` yields a 5-vertex path
   `(pick0 b (s b), b, m0.symm b, π b, pick1 (π b) (s (π b)))` where
   `pick0 b 0 = m2.symm b`, `pick0 b 1 = m3.symm b`, `pick1 b 0 = m3.symm b`, `pick1 b 1 = m2.symm b`.
4. Choose `s : B → Fin 2` via `perm_orbit_switch` so that `pick0 b (s b) ≠ pick1 (π b) (s (π b))`
   for every `b : B` (on 2-cycles `s = (0, 1)` works unconditionally; on `≥ 3`-cycles, injectivity of
   `m2.symm` and `m3.symm` guarantees that among any two consecutive vertices `b, π b`, at least one
   has a constant row in the compatibility relation `R`).
5. Combine the two blocks and transport along the isomorphism `pathSimpleGraph 5 ≃g T`.
-/

open scoped BigOperators
open OMA.S_graham_haggkvist_conjecture

namespace OMA.P_graham_haggkvist_conjecture_R1_H1_R1_H1

/-! ### Section 1: Path graph and isomorphism transport -/

private def pathSimpleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

private lemma pathSimpleGraph_edgeFinset_card (m : ℕ)
    [Fintype (pathSimpleGraph (m + 1)).edgeSet] :
    (pathSimpleGraph (m + 1)).edgeFinset.card = m := by
  classical
  let f : Fin m → Sym2 (Fin (m + 1)) := fun i =>
    s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩)
  have hfinj : Function.Injective f := by
    intro i j hij
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (by simpa using congrArg Fin.val h1)
    · have hv1 : i.1 = j.1 + 1 := congrArg Fin.val h1
      have hv2 : i.1 + 1 = j.1 := congrArg Fin.val h2
      omega
  have heq : (pathSimpleGraph (m + 1)).edgeFinset = Finset.univ.image f := by
    ext e
    induction e using Sym2.ind with
    | _ i j =>
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image, Finset.mem_univ, true_and]
      change (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ↔
        ∃ k : Fin m, f k = s(i, j)
      constructor
      · rintro (h | h)
        · refine ⟨⟨i.1, by omega⟩, ?_⟩
          apply Sym2.eq_iff.mpr
          left
          exact ⟨Fin.ext rfl, Fin.ext h⟩
        · refine ⟨⟨j.1, by omega⟩, ?_⟩
          apply Sym2.eq_iff.mpr
          right
          exact ⟨Fin.ext rfl, Fin.ext h⟩
      · rintro ⟨k, hk⟩
        rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          have hv1 : k.1 = i.1 := congrArg Fin.val h1
          have hv2 : k.1 + 1 = j.1 := congrArg Fin.val h2
          omega
        · right
          have hv1 : k.1 = j.1 := congrArg Fin.val h1
          have hv2 : k.1 + 1 = i.1 := congrArg Fin.val h2
          omega
  rw [heq, Finset.card_image_of_injective _ hfinj, Finset.card_fin]

private lemma tree_iso_pathSimpleGraph {m : ℕ} (T : SimpleGraph (Fin (m + 1)))
    (hT : T.IsTree) (hdiam : ∃ x y : Fin (m + 1), T.dist x y = m) :
    Nonempty (pathSimpleGraph (m + 1) ≃g T) := by
  classical
  obtain ⟨x, y, hxy⟩ := hdiam
  obtain ⟨p0, hp0len⟩ := hT.connected.exists_walk_length_eq_dist x y
  let p : T.Walk x y := p0.bypass
  have hp : p.IsPath := p0.bypass_isPath
  have hplen_le : p.length ≤ m := by
    calc p.length ≤ p0.length := p0.length_bypass_le_length
      _ = T.dist x y := hp0len
      _ = m := hxy
  have hplen_ge : m ≤ p.length := hxy.symm.trans_le (SimpleGraph.dist_le p)
  have hplen : p.length = m := Nat.le_antisymm hplen_le hplen_ge
  let f : Fin (m + 1) → Fin (m + 1) := fun i => p.getVert i.1
  have hfinj : Function.Injective f := by
    intro i j hij
    have hi : i.1 < p.support.length := by rw [SimpleGraph.Walk.length_support, hplen]; exact i.2
    have hj : j.1 < p.support.length := by rw [SimpleGraph.Walk.length_support, hplen]; exact j.2
    have hgi : p.support[i.1]'hi = p.getVert i.1 :=
      (SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)).symm
    have hgj : p.support[j.1]'hj = p.getVert j.1 :=
      (SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)).symm
    have hnd := List.nodup_iff_injective_getElem.mp hp.support_nodup
    have hval : (⟨i.1, hi⟩ : Fin p.support.length) = ⟨j.1, hj⟩ :=
      hnd (hgi.trans (hij.trans hgj.symm))
    exact Fin.ext (by simpa using congrArg Fin.val hval)
  let e : Fin (m + 1) ≃ Fin (m + 1) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  have hmap_adj : ∀ {i j : Fin (m + 1)}, (pathSimpleGraph (m + 1)).Adj i j → T.Adj (e i) (e j) := by
    rintro i j (h | h)
    · have hi : i.1 < p.length := by omega
      have h1 := p.adj_getVert_succ hi
      change T.Adj (p.getVert i.1) (p.getVert j.1)
      rw [← h]
      exact h1
    · have hj : j.1 < p.length := by omega
      have h1 := p.adj_getVert_succ hj
      change T.Adj (p.getVert i.1) (p.getVert j.1)
      rw [← h]
      exact h1.symm
  have hedge_sub : (pathSimpleGraph (m + 1)).edgeFinset.image (Sym2.map e) ⊆ T.edgeFinset := by
    intro ed hed
    rcases Finset.mem_image.mp hed with ⟨ed0, hed0, rfl⟩
    induction ed0 using Sym2.ind with
    | _ i j =>
      rw [SimpleGraph.mem_edgeFinset] at hed0 ⊢
      exact hmap_adj hed0
  have hcard_eq : ((pathSimpleGraph (m + 1)).edgeFinset.image (Sym2.map e)).card =
      T.edgeFinset.card := by
    have hTc := hT.card_edgeFinset
    rw [Fintype.card_fin] at hTc
    rw [Finset.card_image_of_injective _ (Sym2.map.injective e.injective),
      pathSimpleGraph_edgeFinset_card]
    omega
  have hedge_eq : (pathSimpleGraph (m + 1)).edgeFinset.image (Sym2.map e) = T.edgeFinset :=
    Finset.eq_of_subset_of_card_le hedge_sub hcard_eq.ge
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro i j
  constructor
  · intro hadj
    have hmem : s(e i, e j) ∈ (pathSimpleGraph (m + 1)).edgeFinset.image (Sym2.map e) := by
      rw [hedge_eq, SimpleGraph.mem_edgeFinset]
      exact hadj
    rcases Finset.mem_image.mp hmem with ⟨ed0, hed0, hed_eq⟩
    have hsym : Sym2.map e s(i, j) = Sym2.map e ed0 := hed_eq.symm
    have h0 : s(i, j) = ed0 := Sym2.map.injective e.injective hsym
    rw [← h0, SimpleGraph.mem_edgeFinset] at hed0
    exact hed0
  · exact hmap_adj

private lemma hasTDecomposition_of_iso {m : ℕ} {T₁ T₂ : SimpleGraph (Fin (m + 1))}
    (iso : T₁ ≃g T₂) {V : Type} {G : SimpleGraph V}
    (h : HasTDecomposition T₁ G) : HasTDecomposition T₂ G := by
  obtain ⟨k, φ, hinj, hcov⟩ := h
  refine ⟨k, fun i => (φ i).comp iso.symm.toHom, ?_, ?_⟩
  · intro i
    exact (hinj i).comp iso.symm.injective
  · intro e he
    obtain ⟨⟨i₀, e₀⟩, ⟨he₀, hmap₀⟩, huniq₀⟩ := hcov e he
    refine ⟨(i₀, Sym2.map iso e₀), ⟨?_, ?_⟩, ?_⟩
    · induction e₀ using Sym2.ind with
      | _ a b => exact iso.map_rel_iff.mpr he₀
    · dsimp only
      rw [Sym2.map_map]
      have hfun : (⇑((φ i₀).comp iso.symm.toHom) ∘ ⇑iso) = ⇑(φ i₀) := by
        funext x
        change φ i₀ (iso.symm (iso x)) = φ i₀ x
        rw [iso.symm_apply_apply]
      rw [hfun]
      exact hmap₀
    · rintro ⟨i', e'⟩ ⟨he', hmap'⟩
      have he1 : Sym2.map iso.symm e' ∈ T₁.edgeSet := by
        induction e' using Sym2.ind with
        | _ a b => exact iso.symm.map_rel_iff.mpr he'
      have hmap1 : Sym2.map ⇑(φ i') (Sym2.map iso.symm e') = e := by
        rw [Sym2.map_map]
        exact hmap'
      have heq := huniq₀ (i', Sym2.map iso.symm e') ⟨he1, hmap1⟩
      have hi : i' = i₀ := congrArg Prod.fst heq
      have he_eq : Sym2.map iso.symm e' = e₀ := congrArg Prod.snd heq
      refine Prod.ext hi ?_
      have := congrArg (Sym2.map iso) he_eq
      rw [Sym2.map_map] at this
      have hid : (⇑iso ∘ ⇑iso.symm) = id := by
        funext x
        exact iso.apply_symm_apply x
      rw [hid, Sym2.map_id, id_eq] at this
      exact this

/-! ### Section 2: König/Hall 1-factorization of regular bipartite relations -/

private lemma regular_bipartite_card_eq {A B : Type} [Fintype A] [Fintype B]
    (R : A → B → Prop) [DecidableRel R] {d : ℕ} (hd : 0 < d)
    (hA : ∀ a : A, (Finset.univ.filter fun b : B => R a b).card = d)
    (hB : ∀ b : B, (Finset.univ.filter fun a : A => R a b).card = d) :
    Fintype.card A = Fintype.card B := by
  have hsumA : ∑ a : A, (Finset.univ.filter fun b : B => R a b).card = Fintype.card A * d := by
    calc ∑ a : A, (Finset.univ.filter fun b : B => R a b).card
        = ∑ _a : A, d := Finset.sum_congr rfl (fun a _ => hA a)
      _ = Fintype.card A * d := by simp
  have hsumB : ∑ b : B, (Finset.univ.filter fun a : A => R a b).card = Fintype.card B * d := by
    calc ∑ b : B, (Finset.univ.filter fun a : A => R a b).card
        = ∑ _b : B, d := Finset.sum_congr rfl (fun b _ => hB b)
      _ = Fintype.card B * d := by simp
  have hswap : ∑ a : A, (Finset.univ.filter fun b : B => R a b).card =
      ∑ b : B, (Finset.univ.filter fun a : A => R a b).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hmul : Fintype.card A * d = Fintype.card B * d := by rw [← hsumA, hswap, hsumB]
  exact Nat.eq_of_mul_eq_mul_right hd hmul

private lemma exists_perfect_matching {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (R : A → B → Prop) [DecidableRel R] {d : ℕ} (hd : 0 < d)
    (hA : ∀ a : A, (Finset.univ.filter fun b : B => R a b).card = d)
    (hB : ∀ b : B, (Finset.univ.filter fun a : A => R a b).card = d) :
    ∃ f : A ≃ B, ∀ a : A, R a (f a) := by
  let t : A → Finset B := fun a => Finset.univ.filter fun b : B => R a b
  have hHall : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
    intro s
    let U : Finset B := s.biUnion t
    have hlow : s.card * d = ∑ a ∈ s, (U.filter fun b => R a b).card := by
      have heq : ∀ a ∈ s, (U.filter fun b => R a b).card = d := by
        intro a ha
        have hsub : U.filter (fun b => R a b) = t a := by
          ext b
          simp only [Finset.mem_filter, t, Finset.mem_univ, true_and]
          constructor
          · exact And.right
          · intro hRab
            refine ⟨Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩, hRab⟩
            simp [t, hRab]
        rw [hsub]
        exact hA a
      calc s.card * d
          = ∑ _a ∈ s, d := by simp
        _ = ∑ a ∈ s, (U.filter fun b => R a b).card :=
            Finset.sum_congr rfl (fun a ha => (heq a ha).symm)
    have hup : ∑ a ∈ s, (U.filter fun b => R a b).card ≤ U.card * d := by
      have hswap : ∑ a ∈ s, (U.filter fun b => R a b).card =
          ∑ b ∈ U, (s.filter fun a => R a b).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      calc ∑ b ∈ U, (s.filter fun a => R a b).card
          ≤ ∑ b ∈ U, (Finset.univ.filter fun a : A => R a b).card := by
            refine Finset.sum_le_sum fun b _ => Finset.card_le_card ?_
            intro a ha
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩
        _ = ∑ _b ∈ U, d := Finset.sum_congr rfl (fun b _ => hB b)
        _ = U.card * d := by simp
    exact Nat.le_of_mul_le_mul_right (hlow.le.trans hup) hd
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  have hcard : Fintype.card A = Fintype.card B := regular_bipartite_card_eq R hd hA hB
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩
  refine ⟨Equiv.ofBijective f hfbij, fun a => ?_⟩
  exact (Finset.mem_filter.mp (hfmem a)).2

private lemma one_factorization {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] :
    ∀ (d : ℕ) (R : A → B → Prop) [DecidableRel R],
      (∀ a : A, (Finset.univ.filter fun b : B => R a b).card = d) →
      (∀ b : B, (Finset.univ.filter fun a : A => R a b).card = d) →
      ∃ σ : Fin d → (A ≃ B),
        (∀ i a, R a (σ i a)) ∧
        (∀ i j a, σ i a = σ j a → i = j) ∧
        (∀ a b, R a b → ∃ i, σ i a = b) := by
  intro d
  induction d with
  | zero =>
    intro R _ hA _
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    intro a b hRab
    have hmem : b ∈ Finset.univ.filter (fun b' : B => R a b') := by simp [hRab]
    have hpos : 0 < (Finset.univ.filter fun b' : B => R a b').card := Finset.card_pos.mpr ⟨b, hmem⟩
    have hz := hA a
    omega
  | succ d ih =>
    intro R _ hA hB
    obtain ⟨f, hfR⟩ := exists_perfect_matching R (Nat.succ_pos d) hA hB
    let R' : A → B → Prop := fun a b => R a b ∧ b ≠ f a
    have hA' : ∀ a : A, (Finset.univ.filter fun b : B => R' a b).card = d := by
      intro a
      have hset : (Finset.univ.filter fun b : B => R' a b) =
          (Finset.univ.filter fun b : B => R a b).erase (f a) := by
        ext b
        simp [R', and_comm]
      rw [hset, Finset.card_erase_of_mem (by simp [hfR a]), hA a]
      omega
    have hB' : ∀ b : B, (Finset.univ.filter fun a : A => R' a b).card = d := by
      intro b
      have hset : (Finset.univ.filter fun a : A => R' a b) =
          (Finset.univ.filter fun a : A => R a b).erase (f.symm b) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, R']
        constructor
        · rintro ⟨hRab, hne⟩
          refine ⟨fun heq => hne ?_, hRab⟩
          rw [heq, Equiv.apply_symm_apply]
        · rintro ⟨hne, hRab⟩
          refine ⟨hRab, fun heq => hne ?_⟩
          have := congrArg f.symm heq
          simpa using this.symm
      have hmem : f.symm b ∈ Finset.univ.filter (fun a : A => R a b) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa using hfR (f.symm b)
      rw [hset, Finset.card_erase_of_mem hmem, hB b]
      omega
    obtain ⟨σ', hσ'R, hσ'inj, hσ'cov⟩ := ih R' hA' hB'
    refine ⟨Fin.cons f σ', ?_, ?_, ?_⟩
    · intro i a
      cases i using Fin.cases with
      | zero => simpa using hfR a
      | succ j => simpa using (hσ'R j a).1
    · intro i j a hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j' =>
          simp only [Fin.cons_zero, Fin.cons_succ] at hij
          exact absurd hij.symm (hσ'R j' a).2
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ] at hij
          exact absurd hij (hσ'R i' a).2
        | succ j' =>
          simp only [Fin.cons_succ] at hij
          exact congrArg Fin.succ (hσ'inj i' j' a hij)
    · intro a b hRab
      by_cases hbeq : b = f a
      · exact ⟨0, by simp [hbeq]⟩
      · obtain ⟨j, hj⟩ := hσ'cov a b ⟨hRab, hbeq⟩
        exact ⟨j.succ, by simpa using hj⟩

/-! ### Section 3: Orbit switching lemma for fixed-point-free permutations -/

private lemma perm_exists_period {X : Type} [Fintype X] (π : Equiv.Perm X) (x : X) :
    ∃ k : ℕ, 0 < k ∧ (π ^ k) x = x ∧ ∀ i j : ℕ, i < k → j < k → (π ^ i) x = (π ^ j) x → i = j := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ (π ^ n) x = x := by
    have hnot : ¬ Function.Injective (fun n : ℕ => (π ^ n) x) := by
      intro hinj
      exact not_injective_infinite_finite (fun n : ℕ => (π ^ n) x) hinj
    unfold Function.Injective at hnot
    push Not at hnot
    obtain ⟨i, j, heq, hne⟩ := hnot
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨j - i, by omega, ?_⟩
      apply (π ^ i).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, heq]
    · refine ⟨i - j, by omega, ?_⟩
      apply (π ^ j).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le, heq.symm]
  let k := Nat.find hex
  have hk_spec : 0 < k ∧ (π ^ k) x = x := Nat.find_spec hex
  refine ⟨k, hk_spec.1, hk_spec.2, ?_⟩
  intro i j hi hj heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hfix : (π ^ (j - i)) x = x := by
      apply (π ^ i).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, heq]
    have hlt_k : j - i < k := by omega
    exact Nat.find_min hex hlt_k ⟨by omega, hfix⟩
  · have hfix : (π ^ (i - j)) x = x := by
      apply (π ^ j).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le, heq.symm]
    have hlt_k : i - j < k := by omega
    exact Nat.find_min hex hlt_k ⟨by omega, hfix⟩

private lemma perm_orbit_switch {X : Type} [Fintype X] (π : Equiv.Perm X)
    (hfpf : ∀ x, π x ≠ x)
    (R : X → Fin 2 → Fin 2 → Prop)
    (hcol : ∀ x b, ∃ a, R x a b)
    (h2 : ∀ x, π (π x) = x → ∃ a0 b0, R x a0 b0 ∧ R (π x) b0 a0)
    (h3 : ∀ x, π (π x) ≠ x → (∃ a0, ∀ b, R x a0 b) ∨ (∃ a0, ∀ b, R (π x) a0 b)) :
    ∃ s : X → Fin 2, ∀ x, R x (s x) (s (π x)) := by
  classical
  let orbSetoid : Setoid X :=
    { r := fun x y => ∃ n : ℕ, (π ^ n) x = y
      iseqv :=
        { refl := fun x => ⟨0, by simp⟩
          symm := by
            intro x y ⟨n, hn⟩
            obtain ⟨k, hkpos, hpk, _⟩ := perm_exists_period π x
            refine ⟨k - n % k, ?_⟩
            have hmod : (π ^ (n % k)) x = (π ^ n) x := by
              have hyk : ∀ r, (π ^ (r * k)) x = x := by
                intro r
                induction r with
                | zero => simp
                | succ r ih => rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hpk, ih]
              have hnk : n = n / k * k + n % k := by rw [mul_comm, Nat.div_add_mod]
              calc (π ^ (n % k)) x
                  = (π ^ (n % k)) ((π ^ (n / k * k)) x) := by rw [hyk]
                _ = (π ^ (n / k * k + n % k)) x := by rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm]
                _ = (π ^ n) x := by rw [← hnk]
            rw [← hn, ← hmod, ← Equiv.Perm.mul_apply, ← pow_add]
            have : k - n % k + n % k = k := by have := Nat.mod_lt n hkpos; omega
            rw [this, hpk]
          trans := by
            rintro x y z ⟨n, rfl⟩ ⟨m, rfl⟩
            exact ⟨m + n, by rw [pow_add, Equiv.Perm.mul_apply]⟩ } }
  let orbRep : X → X := fun x => Quotient.out (Quotient.mk orbSetoid x)
  have hrep_rel : ∀ x, ∃ n : ℕ, (π ^ n) (orbRep x) = x := fun x =>
    Quotient.exact (Quotient.out_eq (Quotient.mk orbSetoid x))
  have hrep_pi : ∀ x, orbRep (π x) = orbRep x := by
    intro x
    change Quotient.out (Quotient.mk orbSetoid (π x)) = Quotient.out (Quotient.mk orbSetoid x)
    congr 1
    apply Quotient.sound
    exact orbSetoid.iseqv.symm ⟨1, by simp⟩
  have horb_good : ∀ r : X, ∃ f : X → Fin 2,
      ∀ x, (∃ n : ℕ, (π ^ n) r = x) → R x (f x) (f (π x)) := by
    intro r
    by_cases h2c : π (π r) = r
    · obtain ⟨a0, b0, hab, hba⟩ := h2 r h2c
      refine ⟨fun x => if x = r then a0 else b0, ?_⟩
      rintro x ⟨n, rfl⟩
      have hpow : (π ^ n) r = if Even n then r else π r := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih]
          by_cases he : Even n
          · rw [if_pos he, if_neg (by rw [Nat.even_add_one]; exact not_not.mpr he)]
          · rw [if_neg he, if_pos (by rw [Nat.even_add_one]; exact he), h2c]
      rw [hpow]
      by_cases he : Even n
      · simp only [if_pos he, if_neg (hfpf r)]
        exact hab
      · simp only [if_neg he, h2c, if_neg (hfpf r)]
        exact hba
    · have hbase : ∃ (y : X) (a0 : Fin 2), (∃ n : ℕ, (π ^ n) r = y) ∧ ∀ b, R y a0 b := by
        rcases h3 r h2c with ⟨a0, ha0⟩ | ⟨a0, ha0⟩
        · exact ⟨r, a0, ⟨0, by simp⟩, ha0⟩
        · exact ⟨π r, a0, ⟨1, by simp⟩, ha0⟩
      obtain ⟨y, a0, hy_orb, ha0⟩ := hbase
      obtain ⟨k, hkpos, hpk, hpinj⟩ := perm_exists_period π y
      let g : ℕ → Fin 2 := Nat.rec a0 (fun t gt => Classical.choose (hcol ((π ^ (k - 1 - t)) y) gt))
      have hg_step : ∀ t, R ((π ^ (k - 1 - t)) y) (g (t + 1)) (g t) := fun t =>
        Classical.choose_spec (hcol ((π ^ (k - 1 - t)) y) (g t))
      let f' : X → Fin 2 := fun x =>
        if h : ∃ j : ℕ, j < k ∧ (π ^ j) y = x then
          let j := Classical.choose h
          if j = 0 then a0 else g (k - j)
        else a0
      have hf'_eq : ∀ j : ℕ, j < k → f' ((π ^ j) y) = if j = 0 then a0 else g (k - j) := by
        intro j hj
        have hex : ∃ j' : ℕ, j' < k ∧ (π ^ j') y = (π ^ j) y := ⟨j, hj, rfl⟩
        change (if h : ∃ j' : ℕ, j' < k ∧ (π ^ j') y = (π ^ j) y then
          let j' := Classical.choose h
          if j' = 0 then a0 else g (k - j') else a0) = _
        rw [dif_pos hex]
        have hspec := Classical.choose_spec hex
        have hjeq : Classical.choose hex = j := hpinj _ _ hspec.1 hj hspec.2
        dsimp only
        rw [hjeq]
      refine ⟨f', ?_⟩
      intro x hx_orb
      have hyx : ∃ m : ℕ, (π ^ m) y = x :=
        orbSetoid.iseqv.trans (orbSetoid.iseqv.symm hy_orb) hx_orb
      obtain ⟨m, rfl⟩ := hyx
      have hmod : (π ^ (m % k)) y = (π ^ m) y := by
        have hyk : ∀ q, (π ^ (q * k)) y = y := by
          intro q
          induction q with
          | zero => simp
          | succ q ih => rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hpk, ih]
        have hmk : m = m / k * k + m % k := by rw [mul_comm, Nat.div_add_mod]
        calc (π ^ (m % k)) y
            = (π ^ (m % k)) ((π ^ (m / k * k)) y) := by rw [hyk]
          _ = (π ^ (m / k * k + m % k)) y := by rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm]
          _ = (π ^ m) y := by rw [← hmk]
      rw [← hmod]
      set j := m % k
      have hj : j < k := Nat.mod_lt m hkpos
      by_cases hj0 : j = 0
      · rw [hj0, pow_zero, Equiv.Perm.one_apply]
        have hf0 : f' y = a0 := by
          have := hf'_eq 0 hkpos
          simpa using this
        rw [hf0]
        exact ha0 _
      · have hfj : f' ((π ^ j) y) = g (k - j) := by
          rw [hf'_eq j hj, if_neg hj0]
        have hpi_j : π ((π ^ j) y) = (π ^ (j + 1)) y := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        rw [hfj, hpi_j]
        by_cases hjlast : j + 1 = k
        · rw [hjlast, hpk]
          have hf0 : f' y = a0 := by
            have := hf'_eq 0 hkpos
            simpa using this
          rw [hf0]
          have hsub1 : k - j = 1 := by omega
          rw [hsub1]
          have hstep := hg_step 0
          have hidx : k - 1 - 0 = j := by omega
          rw [hidx] at hstep
          exact hstep
        · have hj1 : j + 1 < k := by omega
          have hfj1 : f' ((π ^ (j + 1)) y) = g (k - (j + 1)) := by
            rw [hf'_eq (j + 1) hj1, if_neg (by omega)]
          rw [hfj1]
          have hstep := hg_step (k - (j + 1))
          have hidx1 : k - 1 - (k - (j + 1)) = j := by omega
          have hidx2 : k - (j + 1) + 1 = k - j := by omega
          rw [hidx1, hidx2] at hstep
          exact hstep
  let chosenF : X → X → Fin 2 := fun r => Classical.choose (horb_good r)
  have hchosenF : ∀ r x, (∃ n : ℕ, (π ^ n) r = x) → R x (chosenF r x) (chosenF r (π x)) :=
    fun r => Classical.choose_spec (horb_good r)
  refine ⟨fun x => chosenF (orbRep x) x, fun x => ?_⟩
  dsimp only
  rw [hrep_pi x]
  exact hchosenF (orbRep x) x (hrep_rel x)

/-! ### Section 4: Decomposing 4 disjoint bipartite perfect matchings into P_4 -/

private def fin5Case {α : Type} (v0 v1 v2 v3 v4 : α) : Fin 5 → α
  | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4

private lemma bipartite_four_matchings_p4 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (col : G.Coloring (Fin 2))
    (m0 m1 m2 m3 : {v : V // col v = 0} ≃ {v : V // col v = 1})
    (h0_adj : ∀ a, G.Adj a.1 (m0 a).1)
    (h1_adj : ∀ a, G.Adj a.1 (m1 a).1)
    (h2_adj : ∀ a, G.Adj a.1 (m2 a).1)
    (h3_adj : ∀ a, G.Adj a.1 (m3 a).1)
    (h01 : ∀ a, m0 a ≠ m1 a)
    (h02 : ∀ a, m0 a ≠ m2 a)
    (h03 : ∀ a, m0 a ≠ m3 a)
    (h12 : ∀ a, m1 a ≠ m2 a)
    (h13 : ∀ a, m1 a ≠ m3 a)
    (h23 : ∀ a, m2 a ≠ m3 a) :
    let B := {v : V // col v = 1}
    ∃ ψ : B → (pathSimpleGraph 5 →g G),
      (∀ b, Function.Injective ⇑(ψ b)) ∧
      (∀ e : Sym2 V,
        (∃ a, e = s(a.1, (m0 a).1) ∨ e = s(a.1, (m1 a).1) ∨
              e = s(a.1, (m2 a).1) ∨ e = s(a.1, (m3 a).1)) →
        ∃! q : B × Sym2 (Fin 5), q.2 ∈ (pathSimpleGraph 5).edgeSet ∧ Sym2.map ⇑(ψ q.1) q.2 = e) ∧
      (∀ b eP, eP ∈ (pathSimpleGraph 5).edgeSet →
        ∃ a, Sym2.map ⇑(ψ b) eP = s(a.1, (m0 a).1) ∨
             Sym2.map ⇑(ψ b) eP = s(a.1, (m1 a).1) ∨
             Sym2.map ⇑(ψ b) eP = s(a.1, (m2 a).1) ∨
             Sym2.map ⇑(ψ b) eP = s(a.1, (m3 a).1)) := by
  classical
  let A := {v : V // col v = 0}
  let B := {v : V // col v = 1}
  let π : Equiv.Perm B := m0.symm.trans m1
  have hpi_fpf : ∀ b : B, π b ≠ b := by
    intro b hb
    have h1 : m1 (m0.symm b) = m0 (m0.symm b) := by
      simpa [π] using hb
    exact h01 (m0.symm b) h1.symm
  have h2_symm_ne_3 : ∀ b : B, m2.symm b ≠ m3.symm b := by
    intro b h
    have hm2 := congrArg m2 h
    rw [Equiv.apply_symm_apply] at hm2
    exact h23 (m3.symm b) (hm2.symm.trans (Equiv.apply_symm_apply m3 b).symm)
  have h2_symm_ne_0 : ∀ b : B, m2.symm b ≠ m0.symm b := by
    intro b h
    have hm2 := congrArg m2 h
    rw [Equiv.apply_symm_apply] at hm2
    exact h02 (m0.symm b) ((Equiv.apply_symm_apply m0 b).trans hm2)
  have h3_symm_ne_0 : ∀ b : B, m3.symm b ≠ m0.symm b := by
    intro b h
    have hm3 := congrArg m3 h
    rw [Equiv.apply_symm_apply] at hm3
    exact h03 (m0.symm b) ((Equiv.apply_symm_apply m0 b).trans hm3)
  have h2_symm_pi_ne_0 : ∀ b : B, m2.symm (π b) ≠ m0.symm b := by
    intro b h
    have h1 : m1 (m0.symm b) = π b := rfl
    have h2 : m2 (m0.symm b) = π b := by rw [← h, Equiv.apply_symm_apply]
    exact h12 (m0.symm b) (h1.trans h2.symm)
  have h3_symm_pi_ne_0 : ∀ b : B, m3.symm (π b) ≠ m0.symm b := by
    intro b h
    have h1 : m1 (m0.symm b) = π b := rfl
    have h2 : m3 (m0.symm b) = π b := by rw [← h, Equiv.apply_symm_apply]
    exact h13 (m0.symm b) (h1.trans h2.symm)
  let pick0 : B → Fin 2 → A := fun b s => if s = 0 then m2.symm b else m3.symm b
  let pick1 : B → Fin 2 → A := fun b s => if s = 0 then m3.symm b else m2.symm b
  let R : B → Fin 2 → Fin 2 → Prop := fun b s1 s2 => pick0 b s1 ≠ pick1 (π b) s2
  have hcol : ∀ b s2, ∃ s1, R b s1 s2 := by
    intro b s2
    by_cases h0 : R b 0 s2
    · exact ⟨0, h0⟩
    · refine ⟨1, ?_⟩
      simp only [R, pick0, not_not] at h0
      simp only [R, pick0, show (1 : Fin 2) ≠ 0 by decide, if_false]
      intro h1
      exact h2_symm_ne_3 b (h0.trans h1.symm)
  have h2 : ∀ b, π (π b) = b → ∃ a0 b0, R b a0 b0 ∧ R (π b) b0 a0 := by
    intro b _
    refine ⟨0, 1, ?_, ?_⟩
    · simp only [R, pick0, pick1, show (1 : Fin 2) ≠ 0 by decide, if_false]
      intro heq
      exact hpi_fpf b (m2.symm.injective heq).symm
    · simp only [R, pick0, pick1, show (1 : Fin 2) ≠ 0 by decide, if_false]
      intro heq
      exact hpi_fpf (π b) (m3.symm.injective heq).symm
  have h3 : ∀ b, π (π b) ≠ b → (∃ a0, ∀ s2, R b a0 s2) ∨ (∃ a0, ∀ s2, R (π b) a0 s2) := by
    intro b hne2
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hnot1, hnot2⟩
    obtain ⟨t1, ht1⟩ := hnot1 0
    obtain ⟨t2, ht2⟩ := hnot2 1
    simp only [R, pick0, not_not] at ht1
    simp only [R, pick0, show (1 : Fin 2) ≠ 0 by decide, if_false, not_not] at ht2
    have h_eq1 : m2.symm b = m3.symm (π b) := by
      fin_cases t1
      · simp only [pick1] at ht1; exact ht1
      · simp only [pick1] at ht1
        exact absurd (m2.symm.injective ht1).symm (hpi_fpf b)
    have h_eq2 : m3.symm (π b) = m2.symm (π (π b)) := by
      fin_cases t2
      · simp only [pick1] at ht2
        exact absurd (m3.symm.injective ht2).symm (hpi_fpf (π b))
      · simp only [pick1] at ht2; exact ht2
    exact hne2 (m2.symm.injective (h_eq1.trans h_eq2)).symm
  obtain ⟨s, hs⟩ := perm_orbit_switch π hpi_fpf R hcol h2 h3
  let ψFun : B → Fin 5 → V := fun b =>
    fin5Case (pick0 b (s b)).1 b.1 (m0.symm b).1 (π b).1 (pick1 (π b) (s (π b))).1
  have hAB_ne : ∀ (a : A) (b : B), a.1 ≠ b.1 := by
    intro a b h
    have hc : col a.1 = col b.1 := congrArg col h
    rw [a.2, b.2] at hc
    exact absurd hc (by decide)
  have hpick0_adj : ∀ b t, G.Adj (pick0 b t).1 b.1 := by
    intro b t
    by_cases ht : t = 0
    · simp only [pick0, ht, if_pos rfl]
      simpa using h2_adj (m2.symm b)
    · simp only [pick0, ht, if_false]
      simpa using h3_adj (m3.symm b)
  have hpick1_adj : ∀ b t, G.Adj (pick1 b t).1 b.1 := by
    intro b t
    by_cases ht : t = 0
    · simp only [pick1, ht, if_pos rfl]
      simpa using h3_adj (m3.symm b)
    · simp only [pick1, ht, if_false]
      simpa using h2_adj (m2.symm b)
  have hstep_adj : ∀ b (i : ℕ) (hi : i < 4), G.Adj (ψFun b ⟨i, by omega⟩) (ψFun b ⟨i + 1, by omega⟩) := by
    intro b i hi
    match i with
    | 0 => exact hpick0_adj b (s b)
    | 1 => exact (by simpa using h0_adj (m0.symm b) : G.Adj (m0.symm b).1 b.1).symm
    | 2 => exact h1_adj (m0.symm b)
    | 3 => exact (hpick1_adj (π b) (s (π b))).symm
    | n + 4 => omega
  let ψ : B → (pathSimpleGraph 5 →g G) := fun b =>
    { toFun := ψFun b
      map_rel' := by
        rintro i j (h | h)
        · have hi : i.1 < 4 := by omega
          have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h.symm
          rw [hj]
          exact hstep_adj b i.1 hi
        · have hj : j.1 < 4 := by omega
          have hi : i = ⟨j.1 + 1, by omega⟩ := Fin.ext h.symm
          rw [hi]
          exact (hstep_adj b j.1 hj).symm }
  have hψ_inj : ∀ b, Function.Injective ⇑(ψ b) := by
    intro b i j hij
    change ψFun b i = ψFun b j at hij
    have h02_ne : pick0 b (s b) ≠ m0.symm b := by
      by_cases ht : s b = 0
      · simp only [pick0, ht, if_pos rfl]; exact h2_symm_ne_0 b
      · simp only [pick0, ht, if_false]; exact h3_symm_ne_0 b
    have h42_ne : pick1 (π b) (s (π b)) ≠ m0.symm b := by
      by_cases ht : s (π b) = 0
      · simp only [pick1, ht, if_pos rfl]; exact h3_symm_pi_ne_0 b
      · simp only [pick1, ht, if_false]; exact h2_symm_pi_ne_0 b
    have h04_ne : pick0 b (s b) ≠ pick1 (π b) (s (π b)) := hs b
    fin_cases i <;> fin_cases j <;> dsimp only [ψFun, fin5Case] at hij
    · rfl
    · exact absurd hij (hAB_ne _ _)
    · exact absurd (Subtype.ext hij) h02_ne
    · exact absurd hij (hAB_ne _ _)
    · exact absurd (Subtype.ext hij) h04_ne
    · exact absurd hij.symm (hAB_ne _ _)
    · rfl
    · exact absurd hij.symm (hAB_ne _ _)
    · exact absurd (Subtype.ext hij) (hpi_fpf b).symm
    · exact absurd hij.symm (hAB_ne _ _)
    · exact absurd (Subtype.ext hij.symm) h02_ne
    · exact absurd hij (hAB_ne _ _)
    · rfl
    · exact absurd hij (hAB_ne _ _)
    · exact absurd (Subtype.ext hij.symm) h42_ne
    · exact absurd hij.symm (hAB_ne _ _)
    · exact absurd (Subtype.ext hij) (hpi_fpf b)
    · exact absurd hij.symm (hAB_ne _ _)
    · rfl
    · exact absurd hij.symm (hAB_ne _ _)
    · exact absurd (Subtype.ext hij.symm) h04_ne
    · exact absurd hij (hAB_ne _ _)
    · exact absurd (Subtype.ext hij) h42_ne
    · exact absurd hij (hAB_ne _ _)
    · rfl
  have hAB_sym_eq : ∀ (a1 a2 : A) (b1 b2 : B),
      s(a1.1, b1.1) = s(a2.1, b2.1) → a1 = a2 ∧ b1 = b2 := by
    intro a1 a2 b1 b2 h
    rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨h1, h2⟩
    · exact ⟨Subtype.ext ha, Subtype.ext hb⟩
    · exact absurd h1 (hAB_ne a1 b2)
  have hedge_cases : ∀ eP : Sym2 (Fin 5), eP ∈ (pathSimpleGraph 5).edgeSet →
      eP = s(0, 1) ∨ eP = s(1, 2) ∨ eP = s(2, 3) ∨ eP = s(3, 4) := by
    intro eP heP
    induction eP using Sym2.ind with
    | _ i j =>
      have hadj : (pathSimpleGraph 5).Adj i j := heP
      fin_cases i <;> fin_cases j <;> simp [pathSimpleGraph] at hadj ⊢
  have hψ_edge_mem : ∀ b eP, eP ∈ (pathSimpleGraph 5).edgeSet →
      (eP = s(0, 1) ∧ Sym2.map ⇑(ψ b) eP = s((pick0 b (s b)).1, b.1)) ∨
      (eP = s(1, 2) ∧ Sym2.map ⇑(ψ b) eP = s((m0.symm b).1, b.1)) ∨
      (eP = s(2, 3) ∧ Sym2.map ⇑(ψ b) eP = s((m0.symm b).1, (π b).1)) ∨
      (eP = s(3, 4) ∧ Sym2.map ⇑(ψ b) eP = s((pick1 (π b) (s (π b))).1, (π b).1)) := by
    intro b eP heP
    rcases hedge_cases eP heP with rfl | rfl | rfl | rfl
    · left; exact ⟨rfl, rfl⟩
    · right; left; exact ⟨rfl, by rw [Sym2.map_mk, Sym2.eq_swap]; rfl⟩
    · right; right; left; exact ⟨rfl, rfl⟩
    · right; right; right; exact ⟨rfl, by rw [Sym2.map_mk, Sym2.eq_swap]; rfl⟩
  have hψ_edge_type : ∀ b eP, eP ∈ (pathSimpleGraph 5).edgeSet →
      ∃ a, Sym2.map ⇑(ψ b) eP = s(a.1, (m0 a).1) ∨
           Sym2.map ⇑(ψ b) eP = s(a.1, (m1 a).1) ∨
           Sym2.map ⇑(ψ b) eP = s(a.1, (m2 a).1) ∨
           Sym2.map ⇑(ψ b) eP = s(a.1, (m3 a).1) := by
    intro b eP heP
    rcases hψ_edge_mem b eP heP with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · by_cases ht : s b = 0
      · exact ⟨m2.symm b, Or.inr (Or.inr (Or.inl (by simpa [pick0, ht] using h)))⟩
      · exact ⟨m3.symm b, Or.inr (Or.inr (Or.inr (by simpa [pick0, ht] using h)))⟩
    · exact ⟨m0.symm b, Or.inl (by simpa using h)⟩
    · exact ⟨m0.symm b, Or.inr (Or.inl (by simpa [π] using h))⟩
    · by_cases ht : s (π b) = 0
      · exact ⟨m3.symm (π b), Or.inr (Or.inr (Or.inr (by simpa [pick1, ht] using h)))⟩
      · exact ⟨m2.symm (π b), Or.inr (Or.inr (Or.inl (by simpa [pick1, ht] using h)))⟩
  -- Helper: classify each edge in a unique way
  have hψ_unique : ∀ (a : A) (k : Fin 4),
      ∃! q : B × Sym2 (Fin 5), q.2 ∈ (pathSimpleGraph 5).edgeSet ∧
        Sym2.map ⇑(ψ q.1) q.2 = s(a.1, (match k with | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3) a |>.1) := by
    intro a k
    fin_cases k
    · -- m0 edge
      refine ⟨(m0 a, s(1, 2)), ⟨Or.inl rfl, by rw [Sym2.map_mk, Sym2.eq_swap]; change s((m0.symm (m0 a)).1, (m0 a).1) = s(a.1, (m0 a).1); simp⟩, ?_⟩
      rintro ⟨b', eP'⟩ ⟨heP', hmap'⟩
      rcases hψ_edge_mem b' eP' heP' with ⟨heq, hm⟩ | ⟨heq, hm⟩ | ⟨heq, hm⟩ | ⟨heq, hm⟩
      · exfalso
        have ⟨ha, hb⟩ := hAB_sym_eq _ _ _ _ (hm.symm.trans hmap')
        subst hb
        by_cases ht : s (m0 a) = 0
        · simp only [pick0, ht, if_pos rfl] at ha
          have h := congrArg m2 ha; rw [Equiv.apply_symm_apply] at h; exact h02 a h
        · simp only [pick0, ht, if_false] at ha
          have h := congrArg m3 ha; rw [Equiv.apply_symm_apply] at h; exact h03 a h
      · have ⟨ha, hb⟩ := hAB_sym_eq _ _ _ _ (hm.symm.trans hmap')
        exact Prod.ext hb heq
      · exfalso
        have ⟨ha, hb⟩ := hAB_sym_eq _ _ _ _ (hm.symm.trans hmap')
        have h : m1 a = m0 a := (congrArg m1 ha.symm).trans hb
        exact h01 a h.symm
      · exfalso
        have ⟨ha, hb⟩ := hAB_sym_eq _ _ _ _ (hm.symm.trans hmap')
        rw [hb] at ha
        by_cases ht : s (m0 a) = 0
        · simp only [pick1, ht, if_pos rfl] at ha
          have h := congrArg m3 ha; rw [Equiv.apply_symm_apply] at h; exact h03 a h
        · simp only [pick1, ht, if_false] at ha
          have h := congrArg m2 ha; rw [Equiv.apply_symm_apply] at h; exact h02 a h
    · -- m1 edge
      refine ⟨(m0 a, s(2, 3)), ⟨Or.inl rfl, by rw [Sym2.map_mk]; change s((m0.symm (m0 a)).1, (m1 (m0.symm (m0 a))).1) = s(a.1, (m1 a).1); simp⟩, ?_⟩
      rintro ⟨b', eP'⟩ ⟨heP', hmap'⟩
      rcases hψ_edge_mem b' eP' heP' with ⟨heq, hm⟩ | ⟨heq, hm⟩ | ⟨heq, hm⟩ | ⟨heq, hm⟩
      · exfalso
        have ⟨ha, hb⟩ := hAB_sym_eq _ _ _ _ (hm.symm.trans hmap')
        subst hb
        by_cases ht : s (m1 a) = 0
        · simp only [pick0, ht, if_pos rfl] at ha
          have h := congrArg m2 ha; rw [Equiv.apply_symm_apply] at h; exact h12 a h
        · simp only [pick0, ht, if_false] at ha
          have h := congrArg m3 ha; rw [Equiv.apply_symm_apply] at h; exact h13 a h
      · exfalso
        have ⟨ha, hb⟩ := hAB_sym_eq _ _ _ _ (hm.symm.trans hmap')
        have h := congrArg m0 ha; rw [Equiv.apply_symm_apply, hb] at h; exact h01 a h.symm
      · have ⟨ha, hb⟩ := hAB_sym_eq _ _ _ _ (hm.symm.trans hmap')
        have hb' : b' = m0 a := by rw [← ha, Equiv.apply_symm_apply]
        exact Prod.ext hb' heq
      · exfalso
        have ⟨ha, hb⟩ := hAB_sym_eq _ _ _ _ (hm.symm.trans hmap')
        rw [hb] at ha
        by_cases ht : s (m1 a) = 0
        · simp only [pick1, ht, if_pos rfl] at ha
          have h := congrArg m3 ha; rw [Equiv.apply_symm_apply] at h; exact h13 a h
        · simp only [pick1, ht, if_false] at ha
          have h := congrArg m2 ha; rw [Equiv.apply_symm_apply] at h; exact h12 a h
    · -- m2 edge
      by_cases hs2 : s (m2 a) = 0
      · refine ⟨(m2 a, s(0, 1)), ⟨Or.inl rfl, by rw [Sym2.map_mk]; change s((pick0 (m2 a) (s (m2 a))).1, (m2 a).1) = s(a.1, (m2 a).1); simp [pick0, hs2]⟩, ?_⟩
        rintro ⟨b', eP'⟩ ⟨heP', hmap'⟩
        rcases hψ_edge_mem b' eP' heP' with ⟨heq, hm⟩ | ⟨heq, hm⟩ | ⟨heq, hm⟩ | ⟨heq, hm⟩
        · have ⟨_, hb⟩ := hAB_sym_eq _ _ _ _ (hm.symm.trans hmap')
          exact Prod.ext hb heq
        · exfalso
          have ⟨ha, hb⟩ := hAB_sym_eq _ _ _ _ (hm.symm.trans hmap')
          have h := congrArg m0 ha; rw [Equiv.apply_symm_apply, hb] at h; exact h02 a h.symm
        · exfalso
          have ⟨ha, hb⟩ := hAB_sym_eq _ _ _ _ (hm.symm.trans hmap')
          exact h12 a ((congrArg m1 ha.symm).trans hb)
        · exfalso
          have ⟨ha, hb⟩ := hAB_sym_eq _ _ _ _ (hm.symm.trans hmap')
          rw [hb] at ha
          simp only [pick1, hs2, if_pos rfl] at ha
          have h := congrArg m3 ha; rw [Equiv.apply_symm_apply] at h; exact h23 a h
      · refine ⟨(π.symm (m2 a), s(3, 4)),
          ⟨Or.inl rfl, by rw [Sym2.map_mk, Sym2.eq_swap]; change s((pick1 (π (π.symm (m2 a))) (s (π (π.symm (m2 a))))).1, (π (π.symm (m2 a))).1) = s(a.1, (m2 a).1); simp [pick1, hs2]⟩, ?_⟩
        rintro ⟨b', eP'⟩ ⟨heP', hmap'⟩
        rcases hψ_edge_mem b' eP' heP' with ⟨heq, hm⟩ | ⟨heq, hm⟩ | ⟨heq, hm⟩ | ⟨heq, hm⟩
        · exfalso
          have ⟨ha, hb⟩ := hAB_sym_eq _ _ _ _ (hm.symm.trans hmap')
          subst hb
          simp only [pick0, hs2, if_false] at ha
          have h := congrArg m3 ha; rw [Equiv.apply_symm_apply] at h; exact h23 a h
        · exfalso
          have ⟨ha, hb⟩ := hAB_sym_eq _ _ _ _ (hm.symm.trans hmap')
          have h := congrArg m0 ha; rw [Equiv.apply_symm_apply, hb] at h; exact h02 a h.symm
        · exfalso
          have ⟨ha, hb⟩ := hAB_sym_eq _ _ _ _ (hm.symm.trans hmap')
          exact h12 a ((congrArg m1 ha.symm).trans hb)
        · have ⟨_, hb⟩ := hAB_sym_eq _ _ _ _ (hm.symm.trans hmap')
          have hb' : b' = π.symm (m2 a) := by rw [← hb, Equiv.symm_apply_apply]
          exact Prod.ext hb' heq
    · -- m3 edge
      by_cases hs3 : s (m3 a) = 0
      · refine ⟨(π.symm (m3 a), s(3, 4)),
          ⟨Or.inl rfl, by rw [Sym2.map_mk, Sym2.eq_swap]; change s((pick1 (π (π.symm (m3 a))) (s (π (π.symm (m3 a))))).1, (π (π.symm (m3 a))).1) = s(a.1, (m3 a).1); simp [pick1, hs3]⟩, ?_⟩
        rintro ⟨b', eP'⟩ ⟨heP', hmap'⟩
        rcases hψ_edge_mem b' eP' heP' with ⟨heq, hm⟩ | ⟨heq, hm⟩ | ⟨heq, hm⟩ | ⟨heq, hm⟩
        · exfalso
          have ⟨ha, hb⟩ := hAB_sym_eq _ _ _ _ (hm.symm.trans hmap')
          subst hb
          simp only [pick0, hs3, if_pos rfl] at ha
          have h := congrArg m2 ha; rw [Equiv.apply_symm_apply] at h; exact h23 a h.symm
        · exfalso
          have ⟨ha, hb⟩ := hAB_sym_eq _ _ _ _ (hm.symm.trans hmap')
          have h := congrArg m0 ha; rw [Equiv.apply_symm_apply, hb] at h; exact h03 a h.symm
        · exfalso
          have ⟨ha, hb⟩ := hAB_sym_eq _ _ _ _ (hm.symm.trans hmap')
          exact h13 a ((congrArg m1 ha.symm).trans hb)
        · have ⟨_, hb⟩ := hAB_sym_eq _ _ _ _ (hm.symm.trans hmap')
          have hb' : b' = π.symm (m3 a) := by rw [← hb, Equiv.symm_apply_apply]
          exact Prod.ext hb' heq
      · refine ⟨(m3 a, s(0, 1)), ⟨Or.inl rfl, by rw [Sym2.map_mk]; change s((pick0 (m3 a) (s (m3 a))).1, (m3 a).1) = s(a.1, (m3 a).1); simp [pick0, hs3]⟩, ?_⟩
        rintro ⟨b', eP'⟩ ⟨heP', hmap'⟩
        rcases hψ_edge_mem b' eP' heP' with ⟨heq, hm⟩ | ⟨heq, hm⟩ | ⟨heq, hm⟩ | ⟨heq, hm⟩
        · have ⟨_, hb⟩ := hAB_sym_eq _ _ _ _ (hm.symm.trans hmap')
          exact Prod.ext hb heq
        · exfalso
          have ⟨ha, hb⟩ := hAB_sym_eq _ _ _ _ (hm.symm.trans hmap')
          have h := congrArg m0 ha; rw [Equiv.apply_symm_apply, hb] at h; exact h03 a h.symm
        · exfalso
          have ⟨ha, hb⟩ := hAB_sym_eq _ _ _ _ (hm.symm.trans hmap')
          exact h13 a ((congrArg m1 ha.symm).trans hb)
        · exfalso
          have ⟨ha, hb⟩ := hAB_sym_eq _ _ _ _ (hm.symm.trans hmap')
          rw [hb] at ha
          simp only [pick1, hs3, if_false] at ha
          have h := congrArg m2 ha; rw [Equiv.apply_symm_apply] at h; exact h23 a h.symm
  refine ⟨ψ, hψ_inj, ?_, hψ_edge_type⟩
  rintro e ⟨a, rfl | rfl | rfl | rfl⟩
  · exact hψ_unique a 0
  · exact hψ_unique a 1
  · exact hψ_unique a 2
  · exact hψ_unique a 3

/-! ### Section 5: Main theorem -/

private lemma fin2_eq_one_of_ne_zero {a : Fin 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a <;> simp_all

private lemma fin2_eq_zero_of_ne_one {a : Fin 2} (h : a ≠ 1) : a = 0 := by
  fin_cases a <;> simp_all

end OMA.P_graham_haggkvist_conjecture_R1_H1_R1_H1

theorem OMA.solution : OMA.R_graham_haggkvist_conjecture_R1_H1_R1.H1 := by
  intro T hT hdiam V _ G _hconn hbip hreg _h4cyc
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rcases hbip with ⟨col⟩
  obtain ⟨iso⟩ := OMA.P_graham_haggkvist_conjecture_R1_H1_R1_H1.tree_iso_pathSimpleGraph T hT hdiam
  apply OMA.P_graham_haggkvist_conjecture_R1_H1_R1_H1.hasTDecomposition_of_iso iso
  let A := {v : V // col v = 0}
  let B := {v : V // col v = 1}
  let R : A → B → Prop := fun a b => G.Adj a.1 b.1
  have hA : ∀ a : A, (Finset.univ.filter fun b : B => R a b).card = 8 := by
    intro a
    have himg : Subtype.val '' ((Finset.univ.filter fun b : B => R a b) : Set B) =
        G.neighborSet a.1 := by
      ext w
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborSet, Subtype.exists]
      constructor
      · rintro ⟨w', _, haw, rfl⟩; exact haw
      · intro haw
        have hw1 : col w = 1 := by
          have hne : col a.1 ≠ col w := col.valid haw
          rw [a.2] at hne
          exact OMA.P_graham_haggkvist_conjecture_R1_H1_R1_H1.fin2_eq_one_of_ne_zero (Ne.symm hne)
        exact ⟨w, hw1, haw, rfl⟩
    have hcard : (Finset.univ.filter fun b : B => R a b).card = (G.neighborSet a.1).ncard := by
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    rw [hcard, hreg a.1]
  have hB : ∀ b : B, (Finset.univ.filter fun a : A => R a b).card = 8 := by
    intro b
    have himg : Subtype.val '' ((Finset.univ.filter fun a : A => R a b) : Set A) =
        G.neighborSet b.1 := by
      ext w
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborSet, Subtype.exists]
      constructor
      · rintro ⟨w', _, hwb, rfl⟩; exact hwb.symm
      · intro hbw
        have hw0 : col w = 0 := by
          have hne : col b.1 ≠ col w := col.valid hbw
          rw [b.2] at hne
          exact OMA.P_graham_haggkvist_conjecture_R1_H1_R1_H1.fin2_eq_zero_of_ne_one (Ne.symm hne)
        exact ⟨w, hw0, hbw.symm, rfl⟩
    have hcard : (Finset.univ.filter fun a : A => R a b).card = (G.neighborSet b.1).ncard := by
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    rw [hcard, hreg b.1]
  obtain ⟨τ, hτR, hτinj, hτcov⟩ :=
    OMA.P_graham_haggkvist_conjecture_R1_H1_R1_H1.one_factorization 8 R hA hB
  have hne_tau : ∀ (i j : Fin 8), i ≠ j → ∀ a : A, τ i a ≠ τ j a :=
    fun i j hij a heq => hij (hτinj i j a heq)
  obtain ⟨ψ0, hψ0_inj, hψ0_cov, hψ0_type⟩ :=
    OMA.P_graham_haggkvist_conjecture_R1_H1_R1_H1.bipartite_four_matchings_p4 col
      (τ 0) (τ 1) (τ 2) (τ 3)
      (hτR 0) (hτR 1) (hτR 2) (hτR 3)
      (hne_tau 0 1 (by decide)) (hne_tau 0 2 (by decide)) (hne_tau 0 3 (by decide))
      (hne_tau 1 2 (by decide)) (hne_tau 1 3 (by decide)) (hne_tau 2 3 (by decide))
  obtain ⟨ψ1, hψ1_inj, hψ1_cov, hψ1_type⟩ :=
    OMA.P_graham_haggkvist_conjecture_R1_H1_R1_H1.bipartite_four_matchings_p4 col
      (τ 4) (τ 5) (τ 6) (τ 7)
      (hτR 4) (hτR 5) (hτR 6) (hτR 7)
      (hne_tau 4 5 (by decide)) (hne_tau 4 6 (by decide)) (hne_tau 4 7 (by decide))
      (hne_tau 5 6 (by decide)) (hne_tau 5 7 (by decide)) (hne_tau 6 7 (by decide))
  let ψAll : Fin 2 × B → (OMA.P_graham_haggkvist_conjecture_R1_H1_R1_H1.pathSimpleGraph 5 →g G) :=
    fun p => if p.1 = 0 then ψ0 p.2 else ψ1 p.2
  have hdisj : ∀ (i j : Fin 8) (a1 a2 : A),
      s(a1.1, (τ i a1).1) = s(a2.1, (τ j a2).1) → i = j := by
    intro i j a1 a2 h
    rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨h1, _⟩
    · have ha' : a1 = a2 := Subtype.ext ha
      subst ha'
      exact hτinj i j a1 (Subtype.ext hb)
    · exfalso
      have hc : col a1.1 = col (τ j a2).1 := congrArg col h1
      rw [a1.2, (τ j a2).2] at hc
      exact absurd hc (by decide)
  have hblock_disj : ∀ (b0 b1 : B) (e0 e1 : Sym2 (Fin 5)),
      e0 ∈ (OMA.P_graham_haggkvist_conjecture_R1_H1_R1_H1.pathSimpleGraph 5).edgeSet →
      e1 ∈ (OMA.P_graham_haggkvist_conjecture_R1_H1_R1_H1.pathSimpleGraph 5).edgeSet →
      Sym2.map ⇑(ψ0 b0) e0 ≠ Sym2.map ⇑(ψ1 b1) e1 := by
    intro b0 b1 e0 e1 he0 he1 heq
    obtain ⟨a0, h0⟩ := hψ0_type b0 e0 he0
    obtain ⟨a1, h1⟩ := hψ1_type b1 e1 he1
    rcases h0 with h0 | h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 | h1
    all_goals
      have hi := hdisj _ _ a0 a1 (h0.symm.trans (heq.trans h1))
      exact absurd hi (by decide)
  let eIdx : Fin 2 × B ≃ Fin (Fintype.card (Fin 2 × B)) := Fintype.equivFin (Fin 2 × B)
  refine ⟨Fintype.card (Fin 2 × B), fun i => ψAll (eIdx.symm i), ?_, ?_⟩
  · intro i
    dsimp [ψAll]
    split_ifs
    · exact hψ0_inj _
    · exact hψ1_inj _
  · intro e he
    have huniq_raw : ∃! q : (Fin 2 × B) × Sym2 (Fin 5),
        q.2 ∈ (OMA.P_graham_haggkvist_conjecture_R1_H1_R1_H1.pathSimpleGraph 5).edgeSet ∧
        Sym2.map ⇑(ψAll q.1) q.2 = e := by
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := he
        have hex_tau : ∃ (k : Fin 8) (a : A), s(u, v) = s(a.1, (τ k a).1) := by
          by_cases hu0 : col u = 0
          · have hv1 : col v = 1 := by
              have hne : col u ≠ col v := col.valid huv
              rw [hu0] at hne
              exact OMA.P_graham_haggkvist_conjecture_R1_H1_R1_H1.fin2_eq_one_of_ne_zero (Ne.symm hne)
            obtain ⟨k, hk⟩ := hτcov ⟨u, hu0⟩ ⟨v, hv1⟩ huv
            exact ⟨k, ⟨u, hu0⟩, by rw [hk]⟩
          · have hu1 : col u = 1 := OMA.P_graham_haggkvist_conjecture_R1_H1_R1_H1.fin2_eq_one_of_ne_zero hu0
            have hv0 : col v = 0 := by
              have hne : col u ≠ col v := col.valid huv
              rw [hu1] at hne
              exact OMA.P_graham_haggkvist_conjecture_R1_H1_R1_H1.fin2_eq_zero_of_ne_one (Ne.symm hne)
            obtain ⟨k, hk⟩ := hτcov ⟨v, hv0⟩ ⟨u, hu1⟩ huv.symm
            exact ⟨k, ⟨v, hv0⟩, by rw [hk, Sym2.eq_swap]⟩
        obtain ⟨k, a, hsuv⟩ := hex_tau
        by_cases hk4 : k.1 < 4
        · have hmem0 : ∃ a', s(u, v) = s(a'.1, (τ 0 a').1) ∨ s(u, v) = s(a'.1, (τ 1 a').1) ∨
              s(u, v) = s(a'.1, (τ 2 a').1) ∨ s(u, v) = s(a'.1, (τ 3 a').1) := by
            refine ⟨a, ?_⟩
            have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
              fin_cases k <;> simp at hk4 ⊢
            rcases hk_cases with rfl | rfl | rfl | rfl
            · exact Or.inl hsuv
            · exact Or.inr (Or.inl hsuv)
            · exact Or.inr (Or.inr (Or.inl hsuv))
            · exact Or.inr (Or.inr (Or.inr hsuv))
          obtain ⟨⟨b0, e0⟩, ⟨he0, hm0⟩, huniq0⟩ := hψ0_cov s(u, v) hmem0
          refine ⟨((0, b0), e0), ⟨he0, by simpa only [ψAll, if_pos rfl] using hm0⟩, ?_⟩
          rintro ⟨⟨tag, b'⟩, e'⟩ ⟨he', hm'⟩
          have htag : tag = 0 ∨ tag = 1 := by fin_cases tag <;> simp
          rcases htag with rfl | rfl
          · have h1 := huniq0 (b', e') ⟨he', by simpa only [ψAll, if_pos rfl] using hm'⟩
            exact congrArg (fun p : B × Sym2 (Fin 5) => (((0 : Fin 2), p.1), p.2)) h1
          · exfalso
            have hm1' : Sym2.map ⇑(ψ1 b') e' = s(u, v) := by
              simpa only [ψAll, show (1 : Fin 2) ≠ 0 by decide, if_false] using hm'
            exact hblock_disj b0 b' e0 e' he0 he' (hm0.trans hm1'.symm)
        · have hmem1 : ∃ a', s(u, v) = s(a'.1, (τ 4 a').1) ∨ s(u, v) = s(a'.1, (τ 5 a').1) ∨
              s(u, v) = s(a'.1, (τ 6 a').1) ∨ s(u, v) = s(a'.1, (τ 7 a').1) := by
            refine ⟨a, ?_⟩
            have hk_cases : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
              fin_cases k <;> simp at hk4 ⊢
            rcases hk_cases with rfl | rfl | rfl | rfl
            · exact Or.inl hsuv
            · exact Or.inr (Or.inl hsuv)
            · exact Or.inr (Or.inr (Or.inl hsuv))
            · exact Or.inr (Or.inr (Or.inr hsuv))
          obtain ⟨⟨b1, e1⟩, ⟨he1, hm1⟩, huniq1⟩ := hψ1_cov s(u, v) hmem1
          refine ⟨((1, b1), e1), ⟨he1, by simpa only [ψAll, show (1 : Fin 2) ≠ 0 by decide, if_false] using hm1⟩, ?_⟩
          rintro ⟨⟨tag, b'⟩, e'⟩ ⟨he', hm'⟩
          have htag : tag = 0 ∨ tag = 1 := by fin_cases tag <;> simp
          rcases htag with rfl | rfl
          · exfalso
            have hm0' : Sym2.map ⇑(ψ0 b') e' = s(u, v) := by
              simpa only [ψAll, if_pos rfl] using hm'
            exact hblock_disj b' b1 e' e1 he' he1 (hm0'.trans hm1.symm)
          · have h1 := huniq1 (b', e') ⟨he', by simpa only [ψAll, show (1 : Fin 2) ≠ 0 by decide, if_false] using hm'⟩
            exact congrArg (fun p : B × Sym2 (Fin 5) => (((1 : Fin 2), p.1), p.2)) h1
    obtain ⟨⟨p0, e0⟩, ⟨he0, hm0⟩, huniq0⟩ := huniq_raw
    refine ⟨(eIdx p0, e0), ⟨he0, by simpa [Equiv.symm_apply_apply] using hm0⟩, ?_⟩
    rintro ⟨i, e'⟩ ⟨he', hm'⟩
    have h := huniq0 (eIdx.symm i, e') ⟨he', hm'⟩
    have h1 : eIdx.symm i = p0 := congrArg Prod.fst h
    have h2 : e' = e0 := congrArg Prod.snd h
    apply Prod.ext
    · dsimp only; rw [← eIdx.apply_symm_apply i, h1]
    · exact h2
