import OMAReductions.R_arxiv_2609_08012_R1
import Mathlib

/-!
Hypergraph Tight-Tree Sidorenko Bound (`OMA.R_arxiv_2609_08012_R1.H2`):
complete `t = 2` hypergraph cherry proof, degenerate threshold `n < t + r - 1` / `d = t - 1`, and `t = 3` vs `4 ≤ t` split.

-- Credit: @AkiRA-COM-FP, @DevinWatson

Proves `OMA.R_arxiv_2609_08012_R1.H2` unconditionally for:
1. all `2`-edge `r`-uniform tight trees (`t = 2`, hypergraph cherries) across all `3 ≤ r ≤ n` and `1 ≤ d`
   via `(r - 1)`-shadow fiber counting, double counting `∑ deg(A) = r * host.card`, and Cauchy–Schwarz,
2. the boundary density `d = t - 1` (`fallingFactorial (t - 1) t = 0`), and
3. all small host orders `n < t + r - 1` (via `host.card ≤ n.choose r` forcing `d ≤ n - r + 1 ≤ t - 1`),
and splits remaining `3 ≤ t`, `t + r - 1 ≤ n`, `(t - 1 : ℝ) < d` instances into `3`-edge tight trees (`H1`,
`t = 3`) and general tight trees (`H2`, `4 ≤ t`).
-/

namespace OMA.R_arxiv_2609_08012_R1_H2_R1

open OMA.S_arxiv_2609_08012

-- Credit: @AkiRA-COM-FP, @DevinWatson
lemma boundary_case (n r t : ℕ) (ht : 2 ≤ t) (d : ℝ) (hd_eq : d = ((t - 1 : ℕ) : ℝ))
    (host : Finset (Finset (Fin n)))
    (tree : Finset (Finset (Fin (t + r - 1)))) :
    ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) * fallingFactorial d t ≤
      (labelledCopies tree host : ℝ) := by
  have hmem : t - 1 ∈ Finset.range t := Finset.mem_range.mpr (by omega)
  have hff_zero : fallingFactorial d t = 0 := by
    unfold fallingFactorial
    exact Finset.prod_eq_zero hmem (by rw [hd_eq, sub_self])
  rw [hff_zero, mul_zero]
  exact Nat.cast_nonneg _

lemma small_host_case (n r t : ℕ) (hr : 3 ≤ r) (hrn : r ≤ n) (ht : 2 ≤ t)
    (hn_small : n < t + r - 1)
    (d : ℝ) (hd_lo : ((t - 1 : ℕ) : ℝ) ≤ d)
    (host : Finset (Finset (Fin n))) (hhost : IsUniform r host)
    (hcard : d / (r : ℝ) * (n.choose (r - 1) : ℝ) ≤ (host.card : ℝ))
    (tree : Finset (Finset (Fin (t + r - 1)))) :
    ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) * fallingFactorial d t ≤
      (labelledCopies tree host : ℝ) := by
  have hsub_all : host ⊆ (Finset.univ : Finset (Fin n)).powersetCard r :=
    fun e he => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hhost e he⟩
  have hhost_le : host.card ≤ n.choose r := by
    simpa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card hsub_all
  have hchoose_id : n.choose r * r = n.choose (r - 1) * (n - (r - 1)) := by
    have hr1 : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr1]
    exact Nat.choose_succ_right_eq n (r - 1)
  have hsub_le : n - (r - 1) ≤ t - 1 := by omega
  have hnat_bound : host.card * r ≤ n.choose (r - 1) * (t - 1) := by
    calc
      host.card * r ≤ n.choose r * r := Nat.mul_le_mul_right r hhost_le
      _ = n.choose (r - 1) * (n - (r - 1)) := hchoose_id
      _ ≤ n.choose (r - 1) * (t - 1) := Nat.mul_le_mul_left _ hsub_le
  have hreal_bound : (host.card : ℝ) * (r : ℝ) ≤
      (n.choose (r - 1) : ℝ) * ((t - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat_bound
  have hr_pos : (0 : ℝ) < r := by positivity
  have hmul_r := mul_le_mul_of_nonneg_right hcard hr_pos.le
  have hlhs_r : d / (r : ℝ) * (n.choose (r - 1) : ℝ) * (r : ℝ) =
      d * (n.choose (r - 1) : ℝ) := by
    field_simp [hr_pos.ne']
  have hd_mul : d * (n.choose (r - 1) : ℝ) ≤
      ((t - 1 : ℕ) : ℝ) * (n.choose (r - 1) : ℝ) := by
    linarith
  have hchoose_pos : (0 : ℝ) < (n.choose (r - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : r - 1 ≤ n)
  have hd_up : d ≤ ((t - 1 : ℕ) : ℝ) := le_of_mul_le_mul_right hd_mul hchoose_pos
  have hd_eq : d = ((t - 1 : ℕ) : ℝ) := le_antisymm hd_up hd_lo
  exact boundary_case n r t ht d hd_eq host tree

lemma card_emb_image_eq_factorial (n k : ℕ) (e : Finset (Fin n)) (he : e.card = k) :
    (Finset.univ.filter (fun f : Fin k ↪ Fin n => Finset.univ.map f = e)).card = k.factorial := by
  have heq : {f : Fin k ↪ Fin n // Finset.univ.map f = e} ≃ (Fin k ≃ e) :=
    { toFun := fun ⟨f, hf⟩ =>
        Equiv.ofBijective
          (fun i => ⟨f i, by rw [← hf]; exact Finset.mem_map_of_mem f (Finset.mem_univ i)⟩)
          (by
            constructor
            · intro i j hij
              exact f.injective (congrArg Subtype.val hij)
            · rintro ⟨x, hx⟩
              rw [← hf, Finset.mem_map] at hx
              obtain ⟨i, _, hi⟩ := hx
              exact ⟨i, Subtype.ext hi⟩)
      invFun := fun g =>
        ⟨⟨fun i => (g i).1, fun i j hij => g.injective (Subtype.ext hij)⟩,
          by
            ext x
            simp only [Finset.mem_map, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩; exact (g i).2
            · intro hx; exact ⟨g.symm ⟨x, hx⟩, congrArg Subtype.val (g.apply_symm_apply ⟨x, hx⟩)⟩⟩
      left_inv := fun ⟨f, _⟩ => by ext i; rfl
      right_inv := fun g => by ext i; rfl }
  have hcard : Fintype.card {f : Fin k ↪ Fin n // Finset.univ.map f = e} =
      (Finset.univ.filter (fun f : Fin k ↪ Fin n => Finset.univ.map f = e)).card := by
    rw [Fintype.card_subtype]
  rw [← hcard, Fintype.card_congr heq]
  have he_equiv : (Fin k ≃ e) ≃ Equiv.Perm (Fin k) :=
    Equiv.equivCongr (Equiv.refl _) (Fintype.equivFinOfCardEq (by simp [he])).symm |>.symm
  rw [Fintype.card_congr he_equiv, Fintype.card_perm, Fintype.card_fin]

lemma t2_tree_shape (r : ℕ) (hr : 3 ≤ r)
    (tree : Finset (Finset (Fin (2 + r - 1)))) (htree : IsTightTree r 2 tree) :
    ∃ (w z : Fin (2 + r - 1)) (S₀ : Finset (Fin (2 + r - 1))),
      w ≠ z ∧ w ∉ S₀ ∧ z ∉ S₀ ∧ S₀.card = r - 1 ∧
      tree = {insert w S₀, insert z S₀} := by
  obtain ⟨hunif, _, order, hmap, htight⟩ := htree
  let i₀ : Fin 2 := ⟨0, by decide⟩
  let i₁ : Fin 2 := ⟨1, by decide⟩
  have huniv2 : (Finset.univ : Finset (Fin 2)) = {i₀, i₁} := by
    ext x
    fin_cases x <;> rfl
  have htree_pair : tree = {order i₀, order i₁} := by
    rw [← hmap, huniv2]
    simp
  have h0_mem : order i₀ ∈ tree := by rw [htree_pair]; simp
  have h1_mem : order i₁ ∈ tree := by rw [htree_pair]; simp
  have h0_card : (order i₀).card = r := hunif _ h0_mem
  have h1_card : (order i₁).card = r := hunif _ h1_mem
  obtain ⟨z, hz_in₁, p, hp_lt, hz_not_prev, herase_sub⟩ := htight i₁ (by decide)
  have hp_eq : p = i₀ := by
    fin_cases p <;> simp [i₀, i₁] at hp_lt ⊢
  subst p
  have hz_not₀ : z ∉ order i₀ := hz_not_prev i₀ hp_lt
  let S₀ : Finset (Fin (2 + r - 1)) := (order i₁).erase z
  have hS₀_card : S₀.card = r - 1 := by
    rw [Finset.card_erase_of_mem hz_in₁, h1_card]
  have h1_eq : order i₁ = insert z S₀ := (Finset.insert_erase hz_in₁).symm
  have hz_not_S₀ : z ∉ S₀ := Finset.notMem_erase z (order i₁)
  have hdiff_card : (order i₀ \ S₀).card = 1 := by
    rw [Finset.card_sdiff_of_subset herase_sub, h0_card, hS₀_card]
    omega
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdiff_card
  have hw_mem_diff : w ∈ order i₀ \ S₀ := hw_eq ▸ Finset.mem_singleton_self w
  have hw_in₀ : w ∈ order i₀ := (Finset.mem_sdiff.mp hw_mem_diff).1
  have hw_not_S₀ : w ∉ S₀ := (Finset.mem_sdiff.mp hw_mem_diff).2
  have hwz : w ≠ z := fun h => hz_not₀ (h ▸ hw_in₀)
  have h0_eq : order i₀ = insert w S₀ := by
    rw [← Finset.sdiff_union_of_subset herase_sub, hw_eq, Finset.singleton_union]
  refine ⟨w, z, S₀, hwz, hw_not_S₀, hz_not_S₀, hS₀_card, ?_⟩
  rw [htree_pair, h0_eq, h1_eq]

lemma labelledCopies_t2 (n r : ℕ) (hr : 3 ≤ r)
    (host : Finset (Finset (Fin n))) (hhost : IsUniform r host)
    (tree : Finset (Finset (Fin (2 + r - 1)))) (htree : IsTightTree r 2 tree) :
    labelledCopies tree host =
      (r - 1).factorial *
        ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard (r - 1),
          (host.filter (fun e => A ⊆ e)).card * ((host.filter (fun e => A ⊆ e)).card - 1) := by
  obtain ⟨w, z, S₀, hwz, hw_not_S₀, hz_not_S₀, hS₀_card, htree_eq⟩ := t2_tree_shape r hr tree htree
  let k : ℕ := r - 1
  have hlen : k + 2 = 2 + r - 1 := by dsimp only [k]; omega
  have hS₀_k : S₀.card = k := hS₀_card
  let eS : Fin k ≃ S₀ := ((Fintype.equivFin S₀).trans (finCongr (Fintype.card_coe S₀ |>.trans hS₀_k))).symm
  let φ : Fin (k + 2) → Fin (2 + r - 1) := fun i =>
    if i.val = 0 then w
    else if i.val = 1 then z
    else (eS ⟨i.val - 2, by omega⟩).1
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    dsimp only [φ] at hab
    by_cases ha0 : a.val = 0
    · rw [if_pos ha0] at hab
      by_cases hb0 : b.val = 0
      · exact Fin.ext (by omega)
      · rw [if_neg hb0] at hab
        by_cases hb1 : b.val = 1
        · rw [if_pos hb1] at hab
          exact absurd hab hwz
        · rw [if_neg hb1] at hab
          exact absurd (hab ▸ (eS ⟨b.val - 2, by omega⟩).2) hw_not_S₀
    · rw [if_neg ha0] at hab
      by_cases ha1 : a.val = 1
      · rw [if_pos ha1] at hab
        by_cases hb0 : b.val = 0
        · rw [if_pos hb0] at hab
          exact absurd hab.symm hwz
        · rw [if_neg hb0] at hab
          by_cases hb1 : b.val = 1
          · exact Fin.ext (by omega)
          · rw [if_neg hb1] at hab
            exact absurd (hab ▸ (eS ⟨b.val - 2, by omega⟩).2) hz_not_S₀
      · rw [if_neg ha1] at hab
        by_cases hb0 : b.val = 0
        · rw [if_pos hb0] at hab
          exact absurd (hab.symm ▸ (eS ⟨a.val - 2, by omega⟩).2) hw_not_S₀
        · rw [if_neg hb0] at hab
          by_cases hb1 : b.val = 1
          · rw [if_pos hb1] at hab
            exact absurd (hab.symm ▸ (eS ⟨a.val - 2, by omega⟩).2) hz_not_S₀
          · rw [if_neg hb1] at hab
            have heS_eq := eS.injective (Subtype.ext hab)
            have hval_eq := congrArg (Fin.val : Fin k → ℕ) heS_eq
            dsimp only at hval_eq
            exact Fin.ext (by omega)
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by simp [hlen]⟩
  let eT : Fin (k + 2) ≃ Fin (2 + r - 1) := Equiv.ofBijective φ hφ_bij
  let tailFn : Fin k → Fin (k + 2) := fun j => ⟨j.val + 2, by omega⟩
  have htail_inj : Function.Injective tailFn := by
    intro a b h
    have hv := congrArg (Fin.val : Fin (k + 2) → ℕ) h
    dsimp only [tailFn] at hv
    exact Fin.ext (by omega)
  let tailEmb : Fin k ↪ Fin (k + 2) := ⟨tailFn, htail_inj⟩
  let j₀ : Fin (k + 2) := ⟨0, by omega⟩
  let j₁ : Fin (k + 2) := ⟨1, by omega⟩
  have heT_0 : eT j₀ = w := rfl
  have heT_1 : eT j₁ = z := rfl
  have heT_symm_w : eT.symm w = j₀ := eT.symm_apply_eq.mpr heT_0.symm
  have heT_symm_z : eT.symm z = j₁ := eT.symm_apply_eq.mpr heT_1.symm
  have heT_tail : ∀ j : Fin k, eT (tailEmb j) = (eS j).1 := by
    intro j
    change φ ⟨j.val + 2, _⟩ = (eS j).1
    dsimp only [φ]
    have hne0 : j.val + 2 ≠ 0 := by omega
    have hne1 : j.val + 2 ≠ 1 := by omega
    rw [if_neg hne0, if_neg hne1]
    congr 2
  have hmap_S₀ : (Finset.univ : Finset (Fin k)).map (tailEmb.trans eT.toEmbedding) = S₀ := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      rw [heT_tail j]
      exact (eS j).2
    · intro hx
      refine ⟨eS.symm ⟨x, hx⟩, ?_⟩
      rw [heT_tail]
      exact congrArg Subtype.val (eS.apply_symm_apply ⟨x, hx⟩)
  have hmap_f_S₀ : ∀ f : Fin (2 + r - 1) ↪ Fin n,
      S₀.map f = (Finset.univ : Finset (Fin k)).map (tailEmb.trans (eT.toEmbedding.trans f)) := by
    intro f
    rw [← hmap_S₀, Finset.map_map]
    rfl
  let Good : (Fin (k + 2) ↪ Fin n) → Prop := fun g =>
    insert (g j₀) (Finset.univ.map (tailEmb.trans g)) ∈ host ∧
      insert (g j₁) (Finset.univ.map (tailEmb.trans g)) ∈ host
  have heq_copies : {f : Fin (2 + r - 1) ↪ Fin n // ∀ e ∈ tree, e.map f ∈ host} ≃
      {g : Fin (k + 2) ↪ Fin n // Good g} :=
    { toFun := fun ⟨f, hf⟩ =>
        ⟨eT.toEmbedding.trans f, by
          have hm0 : insert w S₀ ∈ tree := by rw [htree_eq]; simp
          have hm1 : insert z S₀ ∈ tree := by rw [htree_eq]; simp
          have hf0 := hf _ hm0
          have hf1 := hf _ hm1
          rw [Finset.map_insert, hmap_f_S₀ f] at hf0 hf1
          exact ⟨hf0, hf1⟩⟩
      invFun := fun ⟨g, hg⟩ =>
        ⟨eT.symm.toEmbedding.trans g, by
          have hcan : eT.toEmbedding.trans (eT.symm.toEmbedding.trans g) = g := by
            apply Function.Embedding.ext
            intro i
            simp
          intro e he
          rw [htree_eq] at he
          rcases Finset.mem_insert.mp he with rfl | he'
          · rw [Finset.map_insert, hmap_f_S₀ _, hcan]
            simpa [heT_symm_w] using hg.1
          · rw [Finset.mem_singleton.mp he', Finset.map_insert, hmap_f_S₀ _, hcan]
            simpa [heT_symm_z] using hg.2⟩
      left_inv := fun ⟨f, _⟩ => by
        apply Subtype.ext
        apply Function.Embedding.ext
        intro x
        simp
      right_inv := fun ⟨g, _⟩ => by
        apply Subtype.ext
        apply Function.Embedding.ext
        intro i
        simp }
  let N : Finset (Fin n) → Finset (Fin n) :=
    fun A => Finset.univ.filter (fun u => u ∉ A ∧ insert u A ∈ host)
  let SigmaFin : Finset (Σ _ : Fin k ↪ Fin n, Fin n × Fin n) :=
    Finset.univ.sigma (fun g' => (N (Finset.univ.map g')).offDiag)
  let invFn : (Fin k ↪ Fin n) → Fin n → Fin n → Fin (k + 2) → Fin n :=
    fun g' u v i =>
      if i.val = 0 then u else if i.val = 1 then v else g' ⟨i.val - 2, by omega⟩
  have hinvFn_inj : ∀ (g' : Fin k ↪ Fin n) (u v : Fin n),
      u ∉ Finset.univ.map g' → v ∉ Finset.univ.map g' → u ≠ v →
      Function.Injective (invFn g' u v) := by
    intro g' u v hu_not hv_not huv_ne a b hab
    dsimp only [invFn] at hab
    by_cases ha0 : a.val = 0
    · rw [if_pos ha0] at hab
      by_cases hb0 : b.val = 0
      · exact Fin.ext (by omega)
      · rw [if_neg hb0] at hab
        by_cases hb1 : b.val = 1
        · rw [if_pos hb1] at hab
          exact absurd hab huv_ne
        · rw [if_neg hb1] at hab
          exact absurd (hab ▸ Finset.mem_map_of_mem g' (Finset.mem_univ _)) hu_not
    · rw [if_neg ha0] at hab
      by_cases ha1 : a.val = 1
      · rw [if_pos ha1] at hab
        by_cases hb0 : b.val = 0
        · rw [if_pos hb0] at hab
          exact absurd hab.symm huv_ne
        · rw [if_neg hb0] at hab
          by_cases hb1 : b.val = 1
          · exact Fin.ext (by omega)
          · rw [if_neg hb1] at hab
            exact absurd (hab ▸ Finset.mem_map_of_mem g' (Finset.mem_univ _)) hv_not
      · rw [if_neg ha1] at hab
        by_cases hb0 : b.val = 0
        · rw [if_pos hb0] at hab
          exact absurd (hab.symm ▸ Finset.mem_map_of_mem g' (Finset.mem_univ _)) hu_not
        · rw [if_neg hb0] at hab
          by_cases hb1 : b.val = 1
          · rw [if_pos hb1] at hab
            exact absurd (hab.symm ▸ Finset.mem_map_of_mem g' (Finset.mem_univ _)) hv_not
          · rw [if_neg hb1] at hab
            have hg'_eq := g'.injective hab
            have hv := congrArg (Fin.val : Fin k → ℕ) hg'_eq
            dsimp only at hv
            exact Fin.ext (by omega)
  have htail_inv : ∀ (g' : Fin k ↪ Fin n) (u v : Fin n)
      (hinj : Function.Injective (invFn g' u v)),
      tailEmb.trans ⟨invFn g' u v, hinj⟩ = g' := by
    intro g' u v _
    apply Function.Embedding.ext
    intro j
    change invFn g' u v (tailFn j) = g' j
    dsimp only [invFn, tailFn]
    have hne0 : j.val + 2 ≠ 0 := by omega
    have hne1 : j.val + 2 ≠ 1 := by omega
    rw [if_neg hne0, if_neg hne1]
    exact congrArg g' (Fin.ext (by dsimp only; omega))
  have hinvFn_good : ∀ (g' : Fin k ↪ Fin n) (u v : Fin n)
      (hinj : Function.Injective (invFn g' u v)),
      insert u (Finset.univ.map g') ∈ host →
      insert v (Finset.univ.map g') ∈ host →
      Good ⟨invFn g' u v, hinj⟩ := by
    intro g' u v hinj hu_in hv_in
    dsimp only [Good]
    rw [htail_inv g' u v hinj]
    have h0 : (⟨invFn g' u v, hinj⟩ : Fin (k + 2) ↪ Fin n) j₀ = u := rfl
    have h1 : (⟨invFn g' u v, hinj⟩ : Fin (k + 2) ↪ Fin n) j₁ = v := rfl
    rw [h0, h1]
    exact ⟨hu_in, hv_in⟩
  have heq_sigma : {g : Fin (k + 2) ↪ Fin n // Good g} ≃ SigmaFin :=
    { toFun := fun ⟨g, hg⟩ =>
        ⟨⟨tailEmb.trans g, (g j₀, g j₁)⟩, by
          have hu_not : g j₀ ∉ Finset.univ.map (tailEmb.trans g) := by
            intro hmem
            rcases Finset.mem_map.mp hmem with ⟨j, _, hj⟩
            have hinj : tailEmb j = j₀ := g.injective hj
            have hv : j.val + 2 = 0 := congrArg (Fin.val : Fin (k + 2) → ℕ) hinj
            omega
          have hv_not : g j₁ ∉ Finset.univ.map (tailEmb.trans g) := by
            intro hmem
            rcases Finset.mem_map.mp hmem with ⟨j, _, hj⟩
            have hinj : tailEmb j = j₁ := g.injective hj
            have hv : j.val + 2 = 1 := congrArg (Fin.val : Fin (k + 2) → ℕ) hinj
            omega
          have huv_ne : g j₀ ≠ g j₁ := fun h => by
            have hinj : j₀ = j₁ := g.injective h
            have hv : (0 : ℕ) = 1 := congrArg (Fin.val : Fin (k + 2) → ℕ) hinj
            omega
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_offDiag.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_not, hg.1⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_not, hg.2⟩,
               huv_ne⟩⟩⟩
      invFun := fun ⟨⟨g', (u, v)⟩, hp⟩ =>
        ⟨⟨invFn g' u v, by
            have hp' := Finset.mem_offDiag.mp (Finset.mem_sigma.mp hp).2
            exact hinvFn_inj g' u v (Finset.mem_filter.mp hp'.1).2.1
              (Finset.mem_filter.mp hp'.2.1).2.1 hp'.2.2⟩,
         by
            have hp' := Finset.mem_offDiag.mp (Finset.mem_sigma.mp hp).2
            exact hinvFn_good g' u v _ (Finset.mem_filter.mp hp'.1).2.2
              (Finset.mem_filter.mp hp'.2.1).2.2⟩
      left_inv := fun ⟨g, _⟩ => by
        apply Subtype.ext
        apply Function.Embedding.ext
        intro i
        change invFn (tailEmb.trans g) (g j₀) (g j₁) i = g i
        dsimp only [invFn]
        by_cases hi0 : i.val = 0
        · rw [if_pos hi0]
          exact congrArg g (Fin.ext hi0.symm)
        · rw [if_neg hi0]
          by_cases hi1 : i.val = 1
          · rw [if_pos hi1]
            exact congrArg g (Fin.ext hi1.symm)
          · rw [if_neg hi1]
            change g (tailFn ⟨i.val - 2, _⟩) = g i
            exact congrArg g (Fin.ext (by dsimp only [tailFn]; omega))
      right_inv := fun ⟨⟨g', (u, v)⟩, _⟩ => by
        apply Subtype.ext
        change (⟨tailEmb.trans ⟨invFn g' u v, _⟩, (u, v)⟩ : Σ _ : Fin k ↪ Fin n, Fin n × Fin n) =
          ⟨g', (u, v)⟩
        rw [htail_inv] }
  unfold labelledCopies
  rw [Nat.card_congr heq_copies, Nat.card_congr heq_sigma, Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_sigma]
  have hoff : ∀ s : Finset (Fin n), s.offDiag.card = s.card * (s.card - 1) :=
    fun s => by rw [Finset.offDiag_card, Nat.mul_sub_one]
  simp_rw [hoff]
  let Uk : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hmaps_to : ∀ g' ∈ (Finset.univ : Finset (Fin k ↪ Fin n)), Finset.univ.map g' ∈ Uk := by
    intro g' _
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_to]
  have hfib : ∀ A ∈ Uk,
      (∑ g' ∈ Finset.univ.filter (fun g' : Fin k ↪ Fin n => Finset.univ.map g' = A),
        (N (Finset.univ.map g')).card * ((N (Finset.univ.map g')).card - 1)) =
      k.factorial *
        ((host.filter (fun e => A ⊆ e)).card * ((host.filter (fun e => A ⊆ e)).card - 1)) := by
    intro A hA
    have hA_card : A.card = k := (Finset.mem_powersetCard.mp hA).2
    have hcongr_A : ∀ g' ∈ Finset.univ.filter (fun g' : Fin k ↪ Fin n => Finset.univ.map g' = A),
        (N (Finset.univ.map g')).card * ((N (Finset.univ.map g')).card - 1) =
          (N A).card * ((N A).card - 1) := by
      intro g' hg'
      rw [(Finset.mem_filter.mp hg').2]
    rw [Finset.sum_congr rfl hcongr_A, Finset.sum_const,
      card_emb_image_eq_factorial n k A hA_card, smul_eq_mul]
    have hNA_eq : (N A).card = (host.filter (fun e => A ⊆ e)).card := by
      have himg_eq : (N A).image (fun u => insert u A) = host.filter (fun e => A ⊆ e) := by
        ext e
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, N]
        constructor
        · rintro ⟨u, ⟨_, hins⟩, rfl⟩
          exact ⟨hins, Finset.subset_insert u A⟩
        · rintro ⟨he_host, hAe⟩
          have he_card : e.card = r := hhost e he_host
          have hdiff : (e \ A).card = 1 := by
            rw [Finset.card_sdiff_of_subset hAe, he_card, hA_card]
            dsimp only [k]
            omega
          obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hdiff
          have hu_mem : u ∈ e \ A := hu_eq ▸ Finset.mem_singleton_self u
          have hu_not_A : u ∉ A := (Finset.mem_sdiff.mp hu_mem).2
          have hins_eq : insert u A = e := by
            rw [← Finset.singleton_union, ← hu_eq, Finset.sdiff_union_of_subset hAe]
          exact ⟨u, ⟨hu_not_A, hins_eq.symm ▸ he_host⟩, hins_eq⟩
      have hinj_ins : Set.InjOn (fun u : Fin n => insert u A) (N A) := by
        intro u₁ hu₁ u₂ hu₂ hins_eq
        dsimp only at hins_eq
        have hu₁_not : u₁ ∉ A := (Finset.mem_filter.mp hu₁).2.1
        have hu₁_in : u₁ ∈ insert u₂ A := hins_eq ▸ Finset.mem_insert_self u₁ A
        rcases Finset.mem_insert.mp hu₁_in with h12 | hA1
        · exact h12
        · exact absurd hA1 hu₁_not
      rw [← himg_eq, Finset.card_image_of_injOn hinj_ins]
    rw [hNA_eq]
  rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]

lemma t2_case (n r : ℕ) (hr : 3 ≤ r) (d : ℝ) (hd : (1 : ℝ) ≤ d)
    (host : Finset (Finset (Fin n))) (hhost : IsUniform r host)
    (hcard : d / (r : ℝ) * (n.choose (r - 1) : ℝ) ≤ (host.card : ℝ))
    (tree : Finset (Finset (Fin (2 + r - 1)))) (htree : IsTightTree r 2 tree) :
    ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) * fallingFactorial d 2 ≤
      (labelledCopies tree host : ℝ) := by
  rw [labelledCopies_t2 n r hr host hhost tree htree]
  have hff2 : fallingFactorial d 2 = d * (d - 1) := by
    unfold fallingFactorial
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  rw [hff2]
  let Uk : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard (r - 1)
  have hUk_card : Uk.card = n.choose (r - 1) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let deg : Finset (Fin n) → ℕ := fun A => (host.filter (fun e => A ⊆ e)).card
  have hdouble : (∑ A ∈ Uk, deg A) = r * host.card := by
    calc
      (∑ A ∈ Uk, deg A)
        = ∑ A ∈ Uk, (host.filter (fun e => A ⊆ e)).card := rfl
      _ = ∑ e ∈ host, (Uk.filter (fun A => A ⊆ e)).card := by
            simp_rw [Finset.card_filter]
            exact Finset.sum_comm
      _ = ∑ _e ∈ host, r := by
            refine Finset.sum_congr rfl fun e he => ?_
            have he_eq : Uk.filter (fun A => A ⊆ e) = e.powersetCard (r - 1) := by
              ext A
              simp only [Uk, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
                true_and]
              exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
            rw [he_eq, Finset.card_powersetCard, hhost e he]
            have hr1 : r = (r - 1) + 1 := by omega
            have hch := Nat.choose_succ_self_right (r - 1)
            rw [← hr1] at hch
            exact hch
      _ = r * host.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hr_pos : (0 : ℝ) < r := by positivity
  have hS_ge : d * (Uk.card : ℝ) ≤ ∑ A ∈ Uk, (deg A : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hcard hr_pos.le
    have hlhs : (r : ℝ) * (d / (r : ℝ) * (n.choose (r - 1) : ℝ)) =
        d * (n.choose (r - 1) : ℝ) := by
      field_simp [hr_pos.ne']
    have hrhs : (r : ℝ) * (host.card : ℝ) = ∑ A ∈ Uk, (deg A : ℝ) := by
      have hcast : ((r * host.card : ℕ) : ℝ) = ((∑ A ∈ Uk, deg A : ℕ) : ℝ) :=
        congrArg Nat.cast hdouble.symm
      push_cast at hcast
      exact hcast
    rw [hUk_card]
    linarith
  have hterm_ge : ∀ A ∈ Uk,
      d * (d - 1) + (2 * d - 1) * ((deg A : ℝ) - d) ≤
        ((deg A * (deg A - 1) : ℕ) : ℝ) := by
    intro A _
    have hnat_sq : ((deg A * (deg A - 1) : ℕ) : ℝ) = (deg A : ℝ) ^ 2 - (deg A : ℝ) := by
      cases hm : deg A with
      | zero => simp
      | succ q =>
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
    rw [hnat_sq]
    have hsq : 0 ≤ ((deg A : ℝ) - d) ^ 2 := sq_nonneg _
    linarith [show (deg A : ℝ) ^ 2 - (deg A : ℝ) -
      (d * (d - 1) + (2 * d - 1) * ((deg A : ℝ) - d)) = ((deg A : ℝ) - d) ^ 2 by ring]
  have hsum_le := Finset.sum_le_sum hterm_ge
  have hsum_lhs : (∑ A ∈ Uk, (d * (d - 1) + (2 * d - 1) * ((deg A : ℝ) - d))) =
      (Uk.card : ℝ) * (d * (d - 1)) +
        (2 * d - 1) * ((∑ A ∈ Uk, (deg A : ℝ)) - d * (Uk.card : ℝ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hextra_nn : 0 ≤ (2 * d - 1) * ((∑ A ∈ Uk, (deg A : ℝ)) - d * (Uk.card : ℝ)) :=
    mul_nonneg (by linarith) (by linarith)
  have hcore : (n.choose (r - 1) : ℝ) * (d * (d - 1)) ≤
      ∑ A ∈ Uk, ((deg A * (deg A - 1) : ℕ) : ℝ) := by
    rw [← hUk_card]
    linarith
  have hmul_fact := mul_le_mul_of_nonneg_left hcore
    (Nat.cast_nonneg (r - 1).factorial : (0 : ℝ) ≤ ((r - 1).factorial : ℝ))
  push_cast at hmul_fact ⊢
  dsimp only [Uk, deg] at hmul_fact
  linarith

/-- Sidorenko-type labelled-copy lower bound for `3`-edge `r`-uniform tight trees (`3 ≤ r`, `r + 2 ≤ n`, `2 < d`). -/
def H1 : Prop :=
  ∀ (n r : ℕ), 3 ≤ r → r + 2 ≤ n →
    ∀ (d : ℝ), (2 : ℝ) < d →
    ∀ (host : Finset (Finset (Fin n))), IsUniform r host →
      d / (r : ℝ) * (n.choose (r - 1) : ℝ) ≤ (host.card : ℝ) →
    ∀ (tree : Finset (Finset (Fin (3 + r - 1)))), IsTightTree r 3 tree →
      ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) * fallingFactorial d 3 ≤
        (labelledCopies tree host : ℝ)

/-- Sidorenko-type labelled-copy lower bound for `r`-uniform tight trees with `4 ≤ t` edges (`3 ≤ r`, `t + r - 1 ≤ n`, `t - 1 < d`). -/
def H2 : Prop :=
  ∀ (n r t : ℕ), 3 ≤ r → 4 ≤ t → t + r - 1 ≤ n →
    ∀ (d : ℝ), ((t - 1 : ℕ) : ℝ) < d →
    ∀ (host : Finset (Finset (Fin n))), IsUniform r host →
      d / (r : ℝ) * (n.choose (r - 1) : ℝ) ≤ (host.card : ℝ) →
    ∀ (tree : Finset (Finset (Fin (t + r - 1)))), IsTightTree r t tree →
      ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) * fallingFactorial d t ≤
        (labelledCopies tree host : ℝ)

theorem main : H1 → H2 → OMA.R_arxiv_2609_08012_R1.H2 := by
  intro h1 h2 n r t hr hrn ht d hd host hhost hcard tree htree
  by_cases ht2 : t = 2
  · subst ht2
    exact t2_case n r hr d (by simpa using hd) host hhost hcard tree htree
  · have ht3 : 3 ≤ t := by omega
    by_cases hn_small : n < t + r - 1
    · exact small_host_case n r t hr hrn ht hn_small d hd host hhost hcard tree
    · have hn_ge : t + r - 1 ≤ n := by omega
      rcases eq_or_lt_of_le hd with hd_eq | hd_gt
      · exact boundary_case n r t ht d hd_eq.symm host tree
      · by_cases ht_eq3 : t = 3
        · subst ht_eq3
          exact h1 n r hr (by omega) d (by norm_num at hd_gt; exact hd_gt) host hhost hcard tree htree
        · exact h2 n r t hr (by omega) hn_ge d hd_gt host hhost hcard tree htree

end OMA.R_arxiv_2609_08012_R1_H2_R1
