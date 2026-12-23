import OMAStatements.S_mo_143611
import Mathlib

/-! MathOverflow 143611: expected layer sizes in random d-dimensional orders.
Conditional uniformity of the order below a point (relabelling action of the permutations of the
down-set), inclusion-exclusion with a max-count, Beta integrals over the cube, a harmonic identity
for d = 2, a label injection bounding chain-height counts, and a Cesaro argument. -/

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OMA.P143611
open OMA.S_mo_143611 Finset
open scoped Classical

variable {d N : ℕ}

def IsCh (p : Orders d N) (T : Finset (Fin N)) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Precedes p i j ∨ Precedes p j i

lemma card_le_cl (p : Orders d N) {S T : Finset (Fin N)} (hT : T ⊆ S) (hc : IsCh p T) :
    T.card ≤ chainLength p S := by
  unfold chainLength
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hT, hc⟩)

lemma exists_cl (p : Orders d N) (S : Finset (Fin N)) :
    ∃ T ⊆ S, IsCh p T ∧ T.card = chainLength p S := by
  unfold chainLength
  have key : ∀ F : Finset (Finset (Fin N)), (∀ T ∈ F, T ⊆ S ∧ IsCh p T) → ∅ ∈ F →
      ∃ T ⊆ S, IsCh p T ∧ T.card = F.sup Finset.card := by
    intro F hF h0
    obtain ⟨T, hT, h⟩ := Finset.exists_mem_eq_sup F ⟨∅, h0⟩ Finset.card
    exact ⟨T, (hF T hT).1, (hF T hT).2, h.symm⟩
  apply key
  · intro T hT; rw [Finset.mem_filter, Finset.mem_powerset] at hT; exact hT
  · simp

lemma cl_mono (p : Orders d N) {S S' : Finset (Fin N)} (h : S ⊆ S') :
    chainLength p S ≤ chainLength p S' := by
  obtain ⟨T, hT, hc, hcard⟩ := exists_cl p S
  rw [← hcard]; exact card_le_cl p (hT.trans h) hc

lemma isCh_map {m : ℕ} (p : Orders d N) (q : Orders d m) (e : Fin m ↪ Fin N)
    (h : ∀ a x y, p a (e x) < p a (e y) ↔ q a x < q a y) (T : Finset (Fin m)) :
    IsCh p (T.map e) ↔ IsCh q T := by
  have hP : ∀ x y, Precedes p (e x) (e y) ↔ Precedes q x y := by
    intro x y; simp only [Precedes, h, e.injective.ne_iff]
  simp only [IsCh, Finset.forall_mem_map, e.injective.ne_iff, hP]

lemma cl_map {m : ℕ} (p : Orders d N) (q : Orders d m) (e : Fin m ↪ Fin N)
    (h : ∀ a x y, p a (e x) < p a (e y) ↔ q a x < q a y) :
    chainLength p (univ.map e) = chainLength q univ := by
  apply le_antisymm
  · obtain ⟨T, hTS, hc, hcard⟩ := exists_cl p (univ.map e)
    obtain ⟨U, -, rfl⟩ := Finset.subset_map_iff.1 hTS
    rw [← hcard, card_map]
    exact card_le_cl q (subset_univ U) ((isCh_map p q e h U).1 hc)
  · obtain ⟨T, -, hc, hcard⟩ := exists_cl q univ
    rw [← hcard, ← card_map e]
    exact card_le_cl p (map_subset_map.2 (subset_univ T)) ((isCh_map p q e h T).2 hc)

noncomputable def Dn (p : Orders d N) (i : Fin N) : Finset (Fin N) := univ.filter (fun j => Precedes p j i)

lemma mem_Dn (p : Orders d N) (i j : Fin N) : j ∈ Dn p i ↔ Precedes p j i := by
  simp [Dn]

lemma depth_eq (p : Orders d N) (i : Fin N) : depth p i = chainLength p (Dn p i) + 1 := by
  unfold depth
  congr 2

lemma exists_g (σ : Equiv.Perm (Fin N)) (S : Finset (Fin N)) :
    ∃ g : Fin S.card ≃ {x // x ∈ S}, StrictMono (fun x => σ (g x : Fin N)) := by
  have hT : (S.map σ.toEmbedding).card = S.card := card_map _
  let o := (S.map σ.toEmbedding).orderIsoOfFin hT
  have hmem : ∀ x, σ.symm (o x) ∈ S := fun x => Finset.mem_map_equiv.1 (o x).2
  let f : Fin S.card → {x // x ∈ S} := fun x => ⟨σ.symm (o x), hmem x⟩
  have finj : Function.Injective f := by
    intro x y hxy
    simp only [f, Subtype.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at hxy
    exact o.injective (Subtype.ext hxy)
  have fbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨finj, by simp⟩
  refine ⟨Equiv.ofBijective f fbij, ?_⟩
  intro x y hxy
  simp only [Equiv.ofBijective_apply, f, Equiv.apply_symm_apply]
  exact o.strictMono hxy

noncomputable def act {S : Finset (Fin N)} (p : Orders d N) (τ : Fin d → Equiv.Perm {x // x ∈ S}) :
    Orders d N := fun a => p a * Equiv.Perm.ofSubtype (τ a)

lemma act_act {S : Finset (Fin N)} (p : Orders d N) (τ σ : Fin d → Equiv.Perm {x // x ∈ S}) :
    act (act p τ) σ = act p (τ * σ) := by
  funext a; simp [act, mul_assoc]

lemma act_one {S : Finset (Fin N)} (p : Orders d N) : act p (1 : Fin d → Equiv.Perm {x // x ∈ S}) = p := by
  funext a; simp [act]

lemma Dn_act {S : Finset (Fin N)} {i : Fin N} (hi : i ∉ S) (p : Orders d N)
    (τ : Fin d → Equiv.Perm {x // x ∈ S}) (hp : Dn p i = S) : Dn (act p τ) i = S := by
  have hD : ∀ j, Precedes p j i ↔ j ∈ S := fun j => by rw [← mem_Dn, hp]
  ext j
  rw [mem_Dn]
  have hii : ∀ a, Equiv.Perm.ofSubtype (τ a) i = i := fun a =>
    Equiv.Perm.ofSubtype_apply_of_not_mem _ hi
  by_cases hj : j ∈ S
  · simp only [hj, iff_true, Precedes, act, Equiv.Perm.mul_apply, hii]
    refine ⟨fun h => hi (h ▸ hj), fun a => ?_⟩
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ hj]
    exact ((hD _).2 (τ a ⟨j, hj⟩).2).2 a
  · simp only [hj, iff_false, Precedes, act, Equiv.Perm.mul_apply, hii,
      Equiv.Perm.ofSubtype_apply_of_not_mem _ hj]
    exact fun h => hj ((hD j).1 h)

lemma count_tau (p : Orders d N) (S : Finset (Fin N)) (h : ℕ) :
    #(univ.filter (fun τ : Fin d → Equiv.Perm {x // x ∈ S} => chainLength (act p τ) S = h)) =
      #(univ.filter (fun q : Orders d S.card => chainLength q univ = h)) := by
  have := fun a => exists_g (p a) S
  choose g hg using this
  let e : Fin S.card ≃ {x // x ∈ S} := S.equivFin.symm
  let E : Fin S.card ↪ Fin N := ⟨fun x => (e x : Fin N), fun x y hxy => e.injective (Subtype.ext hxy)⟩
  have hE : univ.map E = S := by
    ext y; constructor
    · intro hy; obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hy; exact (e x).2
    · intro hy; exact Finset.mem_map.2 ⟨e.symm ⟨y, hy⟩, mem_univ _, by show ((e (e.symm ⟨y, hy⟩) : Fin N)) = y; simp⟩
  let Φ : Orders d S.card → (Fin d → Equiv.Perm {x // x ∈ S}) :=
    fun q a => e.symm.trans ((q a).trans (g a))
  let Ψ : (Fin d → Equiv.Perm {x // x ∈ S}) → Orders d S.card :=
    fun τ a => e.trans ((τ a).trans (g a).symm)
  have hcl : ∀ q, chainLength (act p (Φ q)) S = chainLength q univ := by
    intro q
    have h' : ∀ a x y, act p (Φ q) a (E x) < act p (Φ q) a (E y) ↔ q a x < q a y := ?_
    · have := cl_map (act p (Φ q)) q E h'; rwa [hE] at this
    intro a x y
    have : ∀ z, act p (Φ q) a (E z) = p a (g a (q a z)) := by
      intro z
      show p a (Equiv.Perm.ofSubtype (Φ q a) (e z : Fin N)) = p a (g a (q a z))
      rw [Equiv.Perm.ofSubtype_apply_of_mem _ (e z).2]
      simp [Φ]
    rw [this, this]
    exact (hg a).lt_iff_lt
  symm
  apply Finset.card_nbij' Φ Ψ
  · intro q hq; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢; rw [hcl]; exact hq
  · intro τ hτ
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hτ ⊢
    rw [← hcl]
    convert hτ using 3
    funext a; ext z; simp [Φ, Ψ]
  · intro q _; funext a; ext z; simp [Φ, Ψ]
  · intro τ _; funext a; ext z; simp [Φ, Ψ]

theorem unif (i : Fin N) (S : Finset (Fin N)) (hi : i ∉ S) (h : ℕ) :
    #(univ.filter (fun p : Orders d N => Dn p i = S ∧ chainLength p S = h)) * (S.card.factorial) ^ d =
      #(univ.filter (fun p : Orders d N => Dn p i = S)) *
        #(univ.filter (fun q : Orders d S.card => chainLength q univ = h)) := by
  set Q := #(univ.filter (fun q : Orders d S.card => chainLength q univ = h))
  have hG : Fintype.card (Fin d → Equiv.Perm {x // x ∈ S}) = S.card.factorial ^ d := by
    simp [Fintype.card_perm]
  have step2 : ∀ τ : Fin d → Equiv.Perm {x // x ∈ S},
      #(univ.filter (fun p : Orders d N => Dn p i = S ∧ chainLength (act p τ) S = h)) =
      #(univ.filter (fun p : Orders d N => Dn p i = S ∧ chainLength p S = h)) := by
    intro τ
    apply Finset.card_nbij' (fun p => act p τ) (fun p => act p τ⁻¹)
    · intro p hp; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      exact ⟨Dn_act hi p τ hp.1, hp.2⟩
    · intro p hp; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      refine ⟨Dn_act hi p τ⁻¹ hp.1, ?_⟩
      rw [act_act, inv_mul_cancel, act_one]; exact hp.2
    · intro p _; simp only [act_act, mul_inv_cancel, act_one]
    · intro p _; simp only [act_act, inv_mul_cancel, act_one]
  have key := Finset.sum_comm (s := (univ : Finset (Fin d → Equiv.Perm {x // x ∈ S})))
    (t := (univ : Finset (Orders d N)))
    (f := fun τ p => if Dn p i = S ∧ chainLength (act p τ) S = h then 1 else 0)
  simp only [← Finset.card_filter, step2, sum_const, card_univ, hG, smul_eq_mul] at key
  rw [mul_comm, key]
  have : ∀ p : Orders d N, #(univ.filter (fun τ : Fin d → Equiv.Perm {x // x ∈ S} =>
      Dn p i = S ∧ chainLength (act p τ) S = h)) = if Dn p i = S then Q else 0 := by
    intro p
    by_cases hp : Dn p i = S
    · simp only [hp, true_and, if_true]; exact count_tau p S h
    · simp [hp]
  simp only [this]
  rw [← Finset.sum_filter, sum_const, smul_eq_mul]

end OMA.P143611
namespace OMA.P143611
open OMA.S_mo_143611 Finset
open scoped Classical

variable {d N : ℕ}

lemma Dn_sub (p : Orders d N) (i : Fin N) : Dn p i ⊆ univ.erase i := by
  intro j hj; rw [mem_Dn] at hj; exact mem_erase.2 ⟨hj.1, mem_univ _⟩

lemma count_max (i : Fin N) (W : Finset (Fin N)) (hi : i ∉ W) :
    #(univ.filter (fun σ : Equiv.Perm (Fin N) => ∀ j ∈ W, σ j < σ i)) * (W.card + 1) =
      N.factorial := by
  set U := insert i W with hU
  have hUc : U.card = W.card + 1 := card_insert_of_notMem hi
  let A : Fin N → Finset (Equiv.Perm (Fin N)) := fun x =>
    univ.filter (fun σ => ∀ j ∈ U, j ≠ x → σ j < σ x)
  have hAi : univ.filter (fun σ : Equiv.Perm (Fin N) => ∀ j ∈ W, σ j < σ i) = A i := by
    ext σ; simp only [A, mem_filter, mem_univ, true_and, hU, mem_insert]
    constructor
    · rintro h j (rfl | hj) hne; · exact absurd rfl hne
      exact h j hj
    · intro h j hj; exact h j (Or.inr hj) (fun h' => hi (h' ▸ hj))
  have hcard : ∀ x ∈ U, #(A x) = #(A i) := by
    intro x hx
    apply Finset.card_nbij' (fun σ => σ * Equiv.swap x i) (fun σ => σ * Equiv.swap x i)
    · intro σ hσ
      simp only [A, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
      intro j hj hne
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      by_cases hjx : j = x
      · subst hjx; rw [Equiv.swap_apply_left]; exact hσ i (mem_insert_self _ _) (Ne.symm hne)
      · rw [Equiv.swap_apply_of_ne_of_ne hjx hne]; exact hσ j hj hjx
    · intro σ hσ
      simp only [A, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
      intro j hj hne
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      by_cases hji : j = i
      · subst hji; rw [Equiv.swap_apply_right]; exact hσ x hx (Ne.symm hne)
      · rw [Equiv.swap_apply_of_ne_of_ne hne hji]; exact hσ j hj hji
    · intro σ _; simp [mul_assoc]
    · intro σ _; simp [mul_assoc]
  have hne : ∀ σ : Equiv.Perm (Fin N), (U.image σ).Nonempty := fun σ =>
    (insert_nonempty i W).image σ
  let f : Equiv.Perm (Fin N) → Fin N := fun σ => σ.symm ((U.image σ).max' (hne σ))
  have hmaps : Set.MapsTo f (univ : Finset (Equiv.Perm (Fin N))) U := by
    intro σ _
    obtain ⟨y, hy, hy'⟩ := mem_image.1 ((U.image σ).max'_mem (hne σ))
    simp only [f, ← hy', Equiv.symm_apply_apply]; exact hy
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  have hfib2 : ∀ x ∈ U, univ.filter (fun σ => f σ = x) = A x := by
    intro x hx
    ext σ
    simp only [A, mem_filter, mem_univ, true_and, f]
    constructor
    · intro h j hj hne'
      have h1 : σ x = (U.image σ).max' (hne σ) := by rw [← h]; simp
      rw [h1]
      refine lt_of_le_of_ne ((U.image σ).le_max' _ (mem_image_of_mem σ hj)) ?_
      rw [← h1]; exact fun h' => hne' (σ.injective h')
    · intro h
      have : (U.image σ).max' (hne σ) = σ x := by
        apply le_antisymm
        · apply Finset.max'_le
          intro y hy
          obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
          by_cases hjx : j = x
          · rw [hjx]
          · exact (h j hj hjx).le
        · exact (U.image σ).le_max' _ (mem_image_of_mem σ hx)
      rw [this]; simp
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at hfib
  rw [hfib, Finset.sum_congr rfl (fun x hx => congrArg Finset.card (hfib2 x hx))]
  rw [Finset.sum_congr rfl hcard, sum_const, hUc, smul_eq_mul, hAi, mul_comm]

lemma card_orders (d m : ℕ) : Fintype.card (Orders d m) = (m.factorial) ^ d := by
  simp [Orders, Fintype.card_perm]

lemma cnt_sup (i : Fin N) (W : Finset (Fin N)) (hi : i ∉ W) :
    (#(univ.filter (fun p : Orders d N => W ⊆ Dn p i)) : ℝ) =
      (N.factorial : ℝ) ^ d / ((W.card : ℝ) + 1) ^ d := by
  set A := univ.filter (fun σ : Equiv.Perm (Fin N) => ∀ j ∈ W, σ j < σ i)
  have h1 : univ.filter (fun p : Orders d N => W ⊆ Dn p i) = Fintype.piFinset (fun _ => A) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, A]
    constructor
    · intro h a j hj
      have := h hj; rw [mem_Dn] at this; exact this.2 a
    · intro h j hj
      rw [mem_Dn]; exact ⟨fun h' => hi (h' ▸ hj), fun a => h a j hj⟩
  rw [h1, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  have h2 := count_max i W hi
  have h3 : (#A : ℝ) = N.factorial / ((W.card : ℝ) + 1) := by
    rw [eq_div_iff (by positivity)]; exact_mod_cast h2
  push_cast; rw [h3, div_pow]

lemma incl_excl (p : Orders d N) (i : Fin N) (S : Finset (Fin N)) (hS : S ⊆ univ.erase i) :
    (if Dn p i = S then (1 : ℝ) else 0) =
      ∑ t ∈ (univ.erase i \ S).powerset,
        (-1 : ℝ) ^ t.card * (if S ∪ t ⊆ Dn p i then 1 else 0) := by
  set D := Dn p i
  have hD : D ⊆ univ.erase i := Dn_sub p i
  by_cases hSD : S ⊆ D
  · have h1 : ∀ t ∈ (univ.erase i \ S).powerset,
        (-1 : ℝ) ^ t.card * (if S ∪ t ⊆ D then 1 else 0) =
          if t ∈ (D \ S).powerset then (-1 : ℝ) ^ t.card else 0 := by
      intro t ht
      rw [mem_powerset] at ht
      have : S ∪ t ⊆ D ↔ t ∈ (D \ S).powerset := by
        rw [mem_powerset, union_subset_iff]
        constructor
        · rintro ⟨-, h⟩ x hx
          exact mem_sdiff.2 ⟨h hx, (mem_sdiff.1 (ht hx)).2⟩
        · intro h; exact ⟨hSD, h.trans sdiff_subset⟩
      by_cases h : S ∪ t ⊆ D
      · rw [if_pos h, if_pos (this.1 h), mul_one]
      · rw [if_neg h, if_neg (fun h' => h (this.2 h')), mul_zero]
    rw [sum_congr rfl h1, ← sum_filter]
    have h2 : (univ.erase i \ S).powerset.filter (fun t => t ∈ (D \ S).powerset) = (D \ S).powerset := by
      ext t; simp only [mem_filter, and_iff_right_iff_imp, mem_powerset]
      intro h; exact h.trans (sdiff_subset_sdiff hD le_rfl)
    rw [h2]
    have h3 := Finset.sum_powerset_neg_one_pow_card (x := D \ S)
    have h3' : ∑ m ∈ (D \ S).powerset, (-1 : ℝ) ^ m.card = if D \ S = ∅ then 1 else 0 := by
      exact_mod_cast h3
    rw [h3']
    have : D = S ↔ D \ S = ∅ := by
      rw [sdiff_eq_empty_iff_subset]
      exact ⟨fun h => h.le, fun h => le_antisymm h hSD⟩
    by_cases h : D = S
    · rw [if_pos h, if_pos (this.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]
  · rw [if_neg (fun h : D = S => hSD (by rw [h]))]
    symm; apply sum_eq_zero
    intro t _
    rw [if_neg (fun h => hSD (subset_union_left.trans h)), mul_zero]

noncomputable def AA (d r m : ℕ) : ℝ :=
  ∑ l ∈ range (r + 1), (r.choose l : ℝ) * (-1) ^ l / ((m : ℝ) + l + 1) ^ d

lemma cnt_eq (n : ℕ) (i : Fin (n + 1)) (S : Finset (Fin (n + 1))) (hS : S ⊆ univ.erase i) :
    (#(univ.filter (fun p : Orders d (n + 1) => Dn p i = S)) : ℝ) =
      ((n + 1).factorial : ℝ) ^ d * AA d (n - S.card) S.card := by
  have h0 : (#(univ.filter (fun p : Orders d (n + 1) => Dn p i = S)) : ℝ) =
      ∑ p : Orders d (n + 1), (if Dn p i = S then (1 : ℝ) else 0) := by
    rw [Finset.card_filter]; push_cast; rfl
  rw [h0, sum_congr rfl (fun p _ => incl_excl p i S hS), sum_comm]
  have h1 : ∀ t ∈ (univ.erase i \ S).powerset,
      ∑ p : Orders d (n + 1), (-1 : ℝ) ^ t.card * (if S ∪ t ⊆ Dn p i then 1 else 0) =
        ((n + 1).factorial : ℝ) ^ d * ((-1 : ℝ) ^ t.card / ((S.card : ℝ) + t.card + 1) ^ d) := by
    intro t ht
    rw [mem_powerset] at ht
    have hdis : Disjoint S t := by
      rw [disjoint_left]; intro x hx hxt; exact (mem_sdiff.1 (ht hxt)).2 hx
    have hiS : i ∉ S ∪ t := by
      intro h; rcases mem_union.1 h with h | h
      · exact (mem_erase.1 (hS h)).1 rfl
      · exact (mem_erase.1 (mem_sdiff.1 (ht h)).1).1 rfl
    rw [← mul_sum, Finset.sum_boole, cnt_sup i (S ∪ t) hiS, card_union_of_disjoint hdis]
    push_cast; ring
  rw [sum_congr rfl h1, ← mul_sum]
  congr 1
  have hc : (univ.erase i \ S).card = n - S.card := by
    rw [card_sdiff_of_subset hS, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    simp
  rw [Finset.sum_powerset_apply_card (f := fun l => (-1 : ℝ) ^ l / ((S.card : ℝ) + l + 1) ^ d), hc]
  unfold AA
  apply sum_congr rfl; intro l _
  rw [nsmul_eq_mul]; ring

lemma hm_eq (d m h : ℕ) : heightMass d m h =
    (#(univ.filter (fun q : Orders d m => chainLength q univ = h)) : ℝ) / (m.factorial : ℝ) ^ d := by
  unfold heightMass
  rw [card_orders]; push_cast; rfl

theorem L1 (d n k : ℕ) (hk : 0 < k) :
    layerMean d (n + 1) k =
      (n + 1 : ℝ) * ∑ m ∈ range (n + 1), (n.choose m : ℝ) * AA d (n - m) m * heightMass d m (k - 1) := by
  unfold layerMean
  rw [card_orders]
  have hsw : (∑ p : Orders d (n + 1), (#(univ.filter fun i => depth p i = k) : ℝ)) =
      ∑ i : Fin (n + 1), (#(univ.filter fun p : Orders d (n + 1) => depth p i = k) : ℝ) := by
    simp only [Finset.card_filter]; push_cast; exact sum_comm
  have hfib : ∀ i : Fin (n + 1), (#(univ.filter fun p : Orders d (n + 1) => depth p i = k) : ℝ) =
      ∑ S ∈ (univ.erase i).powerset,
        ((n + 1).factorial : ℝ) ^ d * (AA d (n - S.card) S.card * heightMass d S.card (k - 1)) := by
    intro i
    have hm : Set.MapsTo (fun p : Orders d (n + 1) => Dn p i)
        (univ.filter fun p : Orders d (n + 1) => depth p i = k) (univ.erase i).powerset := by
      intro p _; simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
      exact Dn_sub p i
    rw [Finset.card_eq_sum_card_fiberwise hm]
    push_cast
    apply sum_congr rfl
    intro S hS
    rw [mem_powerset] at hS
    have hiS : i ∉ S := fun h => (mem_erase.1 (hS h)).1 rfl
    have hf : (univ.filter fun p : Orders d (n + 1) => depth p i = k).filter (fun p => Dn p i = S) =
        univ.filter (fun p : Orders d (n + 1) => Dn p i = S ∧ chainLength p S = k - 1) := by
      rw [filter_filter]; apply filter_congr; intro p _
      rw [depth_eq]
      constructor
      · rintro ⟨h1, h2⟩; subst h2; exact ⟨rfl, by omega⟩
      · rintro ⟨h1, h2⟩; subst h1; exact ⟨by omega, rfl⟩
    rw [hf]
    have hu := unif (d := d) i S hiS (k - 1)
    have hfac : ((S.card.factorial : ℝ)) ^ d ≠ 0 := by positivity
    have hu' : (#(univ.filter (fun p : Orders d (n + 1) => Dn p i = S ∧ chainLength p S = k - 1)) : ℝ) =
        (#(univ.filter (fun p : Orders d (n + 1) => Dn p i = S)) : ℝ) *
          #(univ.filter (fun q : Orders d S.card => chainLength q univ = k - 1)) /
            (S.card.factorial : ℝ) ^ d := by
      rw [eq_div_iff hfac]; exact_mod_cast hu
    rw [hu', cnt_eq n i S hS, hm_eq]; ring
  rw [hsw, sum_congr rfl (fun i _ => hfib i)]
  have hc : ∀ i : Fin (n + 1), (univ.erase i).card = n := fun i => by simp
  simp only [← mul_sum]
  have : ∀ i : Fin (n + 1), ∑ S ∈ (univ.erase i).powerset,
      AA d (n - S.card) S.card * heightMass d S.card (k - 1) =
      ∑ m ∈ range (n + 1), (n.choose m : ℝ) * AA d (n - m) m * heightMass d m (k - 1) := by
    intro i
    rw [Finset.sum_powerset_apply_card (f := fun m => AA d (n - m) m * heightMass d m (k - 1)), hc]
    apply sum_congr rfl; intro m _; rw [nsmul_eq_mul]; ring
  simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ((n + 1).factorial : ℝ) ^ d ≠ 0 := by positivity
  field_simp
  push_cast; ring

end OMA.P143611
namespace OMA.P143611
open OMA.S_mo_143611 Finset
open scoped Classical

lemma int_pow (d r : ℕ) : ∫ x in unitCube d, (∏ a, x a) ^ r = 1 / ((r : ℝ) + 1) ^ d := by
  simp_rw [← Finset.prod_pow]
  rw [unitCube, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod (fun _ t => t ^ r)]
  have : ∫ t in Set.Icc (0 : ℝ) 1, t ^ r = 1 / ((r : ℝ) + 1) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    simp
  simp only [this, prod_const, card_univ, Fintype.card_fin, div_pow, one_pow]

lemma cube_compact (d : ℕ) : IsCompact (unitCube d) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

lemma intOn_pow (d s : ℕ) (c : ℝ) :
    MeasureTheory.IntegrableOn (fun x : Fin d → ℝ => c * (∏ a, x a) ^ s) (unitCube d) := by
  apply ContinuousOn.integrableOn_compact (cube_compact d)
  apply Continuous.continuousOn
  fun_prop

theorem part1_int (d n h : ℕ) :
    (∫ x in unitCube d,
        let q := ∏ a, x a
        ∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℝ) * q ^ m * (1 - q) ^ (n - m) * heightMass d m h) =
      ∑ m ∈ range (n + 1), (n.choose m : ℝ) * AA d (n - m) m * heightMass d m h := by
  have hpt : ∀ x : Fin d → ℝ, (let q := ∏ a, x a
        ∑ m ∈ Finset.range (n + 1),
          (n.choose m : ℝ) * q ^ m * (1 - q) ^ (n - m) * heightMass d m h) =
      ∑ m ∈ range (n + 1), ∑ l ∈ range (n - m + 1),
        ((n.choose m : ℝ) * ((n - m).choose l : ℝ) * (-1) ^ l * heightMass d m h) *
          (∏ a, x a) ^ (m + l) := by
    intro x
    simp only []
    apply sum_congr rfl; intro m _
    rw [show (1 : ℝ) - ∏ a, x a = -(∏ a, x a) + 1 by ring, add_pow, mul_sum, sum_mul]
    apply sum_congr rfl; intro l _
    rw [neg_pow, one_pow, pow_add]; ring
  simp_rw [hpt]
  rw [integral_finset_sum _ (fun m _ => ?_)]
  · apply sum_congr rfl; intro m _
    rw [integral_finset_sum _ (fun l _ => intOn_pow d (m + l) _)]
    simp_rw [integral_const_mul, int_pow]
    unfold AA
    rw [mul_sum, sum_mul]
    apply sum_congr rfl; intro l _
    push_cast; ring
  · exact MeasureTheory.integrable_finset_sum _ (fun l _ => intOn_pow d (m + l) _)

theorem part1 : ∀ d n k : ℕ, 0 < d → 0 < k →
      layerMean d (n + 1) k =
        (n + 1 : ℕ) * ∫ x in unitCube d,
          let q := ∏ a, x a
          ∑ m ∈ Finset.range (n + 1),
            (n.choose m : ℝ) * q ^ m * (1 - q) ^ (n - m) * heightMass d m (k - 1) := by
  intro d n k _ hk
  rw [part1_int, L1 d n k hk]; push_cast; ring

noncomputable def ft (d r m l : ℕ) : ℝ := (r.choose l : ℝ) * (-1) ^ l / ((m : ℝ) + l + 1) ^ d

lemma AA_ft (d r m : ℕ) : AA d r m = ∑ l ∈ range (r + 1), ft d r m l := rfl

lemma ft_succ (d r m l : ℕ) : ft d (r + 1) m (l + 1) = ft d r m (l + 1) - ft d r (m + 1) l := by
  unfold ft
  rw [Nat.choose_succ_succ']; push_cast; ring

lemma AA_succ (d r m : ℕ) : AA d (r + 1) m = AA d r m - AA d r (m + 1) := by
  rw [AA_ft, AA_ft, AA_ft, sum_range_succ', sum_congr rfl (fun l _ => ft_succ d r m l), sum_sub_distrib]
  have h1 : ∑ l ∈ range (r + 1 + 1), ft d r m l = ∑ l ∈ range (r + 1), ft d r m l := by
    rw [sum_range_succ]; simp [ft]
  have h2 := sum_range_succ' (fun l => ft d r m l) (r + 1)
  have h3 : ft d (r + 1) m 0 = ft d r m 0 := by simp [ft]
  rw [h3]; linarith

lemma AA2 (r m : ℕ) : ((m : ℝ) + r + 1) * ((m + r).choose m : ℝ) * AA 2 r m =
    ∑ j ∈ Ico m (m + r + 1), 1 / ((j : ℝ) + 1) := by
  induction r generalizing m with
  | zero =>
    simp [AA]
    field_simp
  | succ r ih =>
    rw [AA_succ]
    have h0 := ih m
    have h1 := ih (m + 1)
    have hs : ∑ j ∈ Ico m (m + (r + 1) + 1), 1 / ((j : ℝ) + 1) =
        ∑ j ∈ Ico m (m + r + 1), 1 / ((j : ℝ) + 1) + 1 / ((m : ℝ) + r + 2) := by
      rw [show m + (r + 1) + 1 = (m + r + 1) + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
      push_cast; ring
    have hs1 : ∑ j ∈ Ico (m + 1) (m + 1 + r + 1), 1 / ((j : ℝ) + 1) =
        ∑ j ∈ Ico m (m + r + 1), 1 / ((j : ℝ) + 1) - 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + r + 2) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (show m < m + r + 1 by omega),
        show m + 1 + r + 1 = (m + r + 1) + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
      push_cast; ring
    rw [hs]
    rw [hs1] at h1
    have hc : ((m + (r + 1)).choose m : ℝ) * ((r : ℝ) + 1) = ((m : ℝ) + r + 1) * ((m + r).choose m : ℝ) := by
      have := Nat.add_one_mul_choose_eq (m + r) r
      have e1 : (m + (r + 1)).choose m = (m + r + 1).choose (r + 1) := by
        rw [Nat.choose_symm_add]; rfl
      have e2 : (m + r).choose m = (m + r).choose r := Nat.choose_symm_add
      rw [e1, e2]; exact_mod_cast this.symm
    have hc' : ((m + 1 + r).choose (m + 1) : ℝ) * ((m : ℝ) + 1) = ((m : ℝ) + r + 1) * ((m + r).choose m : ℝ) := by
      have := Nat.add_one_mul_choose_eq (m + r) m
      rw [show m + 1 + r = m + r + 1 by ring]; exact_mod_cast this.symm
    have hu : ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1)) = 1 := by field_simp
    have hv : ((m : ℝ) + r + 2) * (1 / ((m : ℝ) + r + 2)) = 1 := by field_simp
    push_cast at h0 h1 hc hc' ⊢
    have hr : ((r : ℝ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hr
    linear_combination ((m : ℝ) + r + 2) * (AA 2 r m - AA 2 r (m + 1)) * hc + ((m : ℝ) + r + 2) * h0
      + ((m : ℝ) + r + 2) * AA 2 r (m + 1) * hc' - ((m : ℝ) + 1) * h1 + hu - hv

end OMA.P143611
namespace OMA.P143611
open OMA.S_mo_143611 Finset
open scoped Classical

theorem part2 : ∀ n k : ℕ, 0 < k →
      layerMean 2 n k =
        ∑ j ∈ Finset.range n,
          (∑ m ∈ Finset.range (j + 1), heightMass 2 m (k - 1)) / ((j : ℝ) + 1) := by
  intro n k hk
  cases n with
  | zero => simp [layerMean]
  | succ n =>
    rw [L1 2 n k hk, mul_sum]
    have key : ∀ m ∈ range (n + 1), ((n : ℝ) + 1) * ((n.choose m : ℝ) * AA 2 (n - m) m * heightMass 2 m (k - 1)) =
        heightMass 2 m (k - 1) * ∑ j ∈ Ico m (n + 1), 1 / ((j : ℝ) + 1) := by
      intro m hm
      have hmn : m ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hm)
      have := AA2 (n - m) m
      rw [Nat.add_sub_cancel' hmn] at this
      push_cast [Nat.cast_sub hmn] at this
      rw [← this]; ring
    push_cast
    rw [sum_congr rfl key]
    simp_rw [mul_sum]
    rw [range_eq_Ico, sum_Ico_Ico_comm]
    apply sum_congr rfl; intro j _
    rw [sum_div, range_eq_Ico]
    apply sum_congr rfl; intro m _
    ring

lemma isCh_insert {d N : ℕ} (p : Orders d N) (T : Finset (Fin N)) (x : Fin N) (hc : IsCh p T)
    (h : ∀ t ∈ T, Precedes p t x) : IsCh p (insert x T) := by
  intro a ha b hb hab
  rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
  · exact absurd (ha'.trans hb'.symm) hab
  · subst ha'; exact Or.inr (h b hb')
  · subst hb'; exact Or.inl (h a ha')
  · exact hc a ha' b hb' hab

lemma not_prec_self {d N : ℕ} (p : Orders d N) (i : Fin N) : ¬ Precedes p i i := fun h => h.1 rfl

lemma cl_Dn_lt {d N : ℕ} (p : Orders d N) (i : Fin N) :
    chainLength p (Dn p i) + 1 ≤ chainLength p univ := by
  obtain ⟨T, hT, hc, hcard⟩ := exists_cl p (Dn p i)
  have hiT : i ∉ T := fun h => not_prec_self p i ((mem_Dn p i i).1 (hT h))
  have := card_le_cl p (subset_univ (insert i T))
    (isCh_insert p T i hc (fun t ht => (mem_Dn p i t).1 (hT ht)))
  rw [card_insert_of_notMem hiT, hcard] at this; exact this

lemma prec_trans {N : ℕ} (p : Orders 2 N) {a b c : Fin N} (h1 : Precedes p a b) (h2 : Precedes p b c) :
    Precedes p a c :=
  ⟨fun h => by subst h; exact absurd (h1.2 0) (not_lt.2 (h2.2 0).le), fun x => (h1.2 x).trans (h2.2 x)⟩

lemma cl_Dn_mono {N : ℕ} (p : Orders 2 N) {i j : Fin N} (h : Precedes p j i) :
    chainLength p (Dn p j) < chainLength p (Dn p i) := by
  obtain ⟨T, hT, hc, hcard⟩ := exists_cl p (Dn p j)
  have hjT : j ∉ T := fun h' => not_prec_self p j ((mem_Dn p j j).1 (hT h'))
  have hsub : insert j T ⊆ Dn p i := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact (mem_Dn p i x).2 h
    · exact (mem_Dn p i x).2 (prec_trans p ((mem_Dn p j x).1 (hT hx)) h)
  have := card_le_cl p hsub (isCh_insert p T j hc (fun t ht => (mem_Dn p j t).1 (hT ht)))
  rw [card_insert_of_notMem hjT, hcard] at this; omega

noncomputable def lab {N : ℕ} (p : Orders 2 N) (i : Fin N) : ℕ := chainLength p (Dn p i)

lemma lab_incomp {N : ℕ} (p : Orders 2 N) {i j : Fin N} (hij : i ≠ j) (hl : lab p i = lab p j) :
    p 0 i < p 0 j → p 1 j < p 1 i := by
  intro h0
  have hn : ¬ Precedes p i j := fun h => by have := cl_Dn_mono p h; unfold lab at hl; omega
  rcases lt_or_gt_of_ne ((p 1).injective.ne hij) with h1 | h1
  · exact absurd ⟨hij, fun a => by fin_cases a; exacts [h0, h1]⟩ hn
  · exact h1

lemma count_lab {N : ℕ} (p : Orders 2 N) (i : Fin N) :
    #(univ.filter (fun v => lab p ((p 1).symm v) = lab p i ∧ v < p 1 i)) =
      #(univ.filter (fun j => lab p j = lab p i ∧ p 0 i < p 0 j)) := by
  apply Finset.card_nbij' (fun v => (p 1).symm v) (fun j => p 1 j)
  · intro v hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
    refine ⟨hv.1, ?_⟩
    have hne : (p 1).symm v ≠ i := by
      intro h; rw [← h, Equiv.apply_symm_apply] at hv; exact lt_irrefl _ hv.2
    rcases lt_or_gt_of_ne ((p 0).injective.ne hne) with h | h
    · have := lab_incomp p hne hv.1 h
      rw [Equiv.apply_symm_apply] at this; exact absurd hv.2 (not_lt.2 this.le)
    · exact h
  · intro j hj
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Equiv.symm_apply_apply] at hj ⊢
    have hne : i ≠ j := fun h => by rw [h] at hj; exact lt_irrefl _ hj.2
    exact ⟨hj.1, lab_incomp p hne hj.1.symm hj.2⟩
  · intro v _; simp
  · intro j _; simp

lemma eq_of_count {N : ℕ} (B : Fin N → ℕ) (z : ℕ) {b b' : Fin N} (hb : B b = z) (hb' : B b' = z)
    (h : #(univ.filter (fun v => B v = z ∧ v < b)) = #(univ.filter (fun v => B v = z ∧ v < b'))) :
    b = b' := by
  have key : ∀ c c', B c = z → c < c' →
      #(univ.filter (fun v => B v = z ∧ v < c)) < #(univ.filter (fun v => B v = z ∧ v < c')) := by
    intro c c' hc hlt
    apply card_lt_card
    rw [Finset.ssubset_iff_of_subset (by
      intro v hv; simp only [mem_filter, mem_univ, true_and] at hv ⊢; exact ⟨hv.1, hv.2.trans hlt⟩)]
    exact ⟨c, by simp [hc, hlt], by simp⟩
  rcases lt_trichotomy b b' with hlt | heq | hgt
  · exact absurd h (key b b' hb hlt).ne
  · exact heq
  · exact absurd h (key b' b hb' hgt).ne'

lemma count_bound (m h : ℕ) :
    #(univ.filter (fun q : Orders 2 m => chainLength q univ = h)) ≤ m.factorial * h ^ m * h ^ m := by
  let Φ : Orders 2 m → Equiv.Perm (Fin m) × (Fin m → ℕ) × (Fin m → ℕ) :=
    fun p => (p 0, fun i => lab p i, fun v => lab p ((p 1).symm v))
  let tgt : Finset (Equiv.Perm (Fin m) × (Fin m → ℕ) × (Fin m → ℕ)) :=
    univ ×ˢ (Fintype.piFinset fun _ => range h) ×ˢ (Fintype.piFinset fun _ => range h)
  have hmaps : Set.MapsTo Φ (univ.filter (fun q : Orders 2 m => chainLength q univ = h)) tgt := by
    intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    have hl : ∀ i, lab p i < h := fun i => by have := cl_Dn_lt p i; unfold lab; omega
    simp only [tgt, mem_coe, mem_product, mem_univ, true_and,
      Fintype.mem_piFinset, mem_range, Φ]
    exact ⟨fun i => hl i, fun v => hl _⟩
  have hinj : Set.InjOn Φ (univ.filter (fun q : Orders 2 m => chainLength q univ = h)) := by
    intro p _ p' _ hpp
    simp only [Φ, Prod.mk.injEq] at hpp
    obtain ⟨h0, hl, hlam⟩ := hpp
    have h1 : p 1 = p' 1 := by
      ext i
      have c1 := count_lab p i
      have c2 := count_lab p' i
      have hli : lab p i = lab p' i := congrFun hl i
      have hlam' : ∀ v, lab p ((p 1).symm v) = lab p' ((p' 1).symm v) := fun v => congrFun hlam v
      have e : (p 1 i) = (p' 1 i) := by
        have hl' : ∀ j, lab p j = lab p' j := fun j => congrFun hl j
        apply eq_of_count (fun v => lab p ((p 1).symm v)) (lab p i)
        · simp
        · simp only [hlam', hli, Equiv.symm_apply_apply]
        · rw [c1]
          simp only [hlam', hli]
          rw [c2, h0]
          congr 1; ext j; simp [hl']
      rw [e]
    funext a; fin_cases a
    · exact h0
    · exact h1
  have := Finset.card_le_card_of_injOn Φ hmaps hinj
  simp only [tgt] at this
  rw [card_product, card_product, card_univ, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin] at this
  simpa [mul_assoc] using this

lemma hm_nonneg (d m h : ℕ) : 0 ≤ heightMass d m h := by
  rw [hm_eq]; positivity

lemma hm_bound (m h : ℕ) : heightMass 2 m h ≤ ((h : ℝ) ^ 2) ^ m / m.factorial := by
  rw [hm_eq]
  have hb := count_bound m h
  have hf : (0 : ℝ) < m.factorial := by positivity
  rw [div_le_div_iff₀ (by positivity) hf]
  have : (#(univ.filter (fun q : Orders 2 m => chainLength q univ = h)) : ℝ) ≤
      m.factorial * (h : ℝ) ^ m * (h : ℝ) ^ m := by exact_mod_cast hb
  calc (#(univ.filter (fun q : Orders 2 m => chainLength q univ = h)) : ℝ) * m.factorial
      ≤ (m.factorial * (h : ℝ) ^ m * (h : ℝ) ^ m) * m.factorial := by gcongr
    _ = ((h : ℝ) ^ 2) ^ m * (m.factorial : ℝ) ^ 2 := by ring

lemma hm_summable (h : ℕ) : Summable (fun m : ℕ => heightMass 2 m h) :=
  Summable.of_nonneg_of_le (fun m => hm_nonneg 2 m h) (fun m => hm_bound m h)
    (Real.summable_pow_div_factorial _)

end OMA.P143611
namespace OMA.P143611
open OMA.S_mo_143611 Finset Filter
open scoped Classical Topology

lemma H_bounds (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ ∑ j ∈ range n, 1 / ((j : ℝ) + 1) ∧
    ∑ j ∈ range n, 1 / ((j : ℝ) + 1) ≤ 1 + Real.log n := by
  have e : (harmonic n : ℝ) = ∑ j ∈ range n, 1 / ((j : ℝ) + 1) := by
    simp [harmonic]
  have h1 := log_add_one_le_harmonic n
  have h2 := harmonic_le_one_add_log n
  rw [e] at h1 h2; push_cast at h1; exact ⟨h1, h2⟩

theorem part3 : ∀ k : ℕ, 0 < k →
      Summable (fun m : ℕ => heightMass 2 m (k - 1)) ∧
      Tendsto (fun n : ℕ => layerMean 2 n k / Real.log n) atTop (𝓝 (layerConstant k)) := by
  intro k hk
  refine ⟨hm_summable _, ?_⟩
  set L := layerConstant k with hLdef
  have hL : HasSum (fun m => heightMass 2 m (k - 1)) L := (hm_summable (k - 1)).hasSum
  set c : ℕ → ℝ := fun j => ∑ m ∈ range (j + 1), heightMass 2 m (k - 1) with hcdef
  have hc : Tendsto c atTop (𝓝 L) := hL.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  set H : ℕ → ℝ := fun n => ∑ j ∈ range n, 1 / ((j : ℝ) + 1) with hHdef
  set R : ℕ → ℝ := fun n => ∑ j ∈ range n, (c j - L) / ((j : ℝ) + 1) with hRdef
  have hX : ∀ n, layerMean 2 n k = L * H n + R n := by
    intro n
    rw [part2 n k hk]
    simp only [H, R, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro j _
    simp only [c]; ring
  have hR : R =o[atTop] H := by
    apply Asymptotics.IsLittleO.sum_range
    · rw [Asymptotics.isLittleO_iff]
      intro ε hε
      have := (Metric.tendsto_nhds.1 hc) ε hε
      filter_upwards [this] with j hj
      rw [Real.dist_eq] at hj
      have hpos : 0 < (j : ℝ) + 1 := by positivity
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hpos, abs_div, abs_one,
        abs_of_pos hpos, div_le_iff₀ hpos]
      rw [show ε * (1 / ((j : ℝ) + 1)) * ((j : ℝ) + 1) = ε by field_simp]
      exact hj.le
    · intro j; simp only [Pi.zero_apply]; positivity
    · exact Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hHlog : Tendsto (fun n => H n / Real.log n) atTop (𝓝 1) := by
    have hup : Tendsto (fun n : ℕ => 1 + (Real.log n)⁻¹) atTop (𝓝 1) := by
      have := (hlog.inv_tendsto_atTop).const_add 1
      simpa using this
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
      rw [le_div_iff₀ hl, one_mul]
      have := (H_bounds n).1
      have h2 : Real.log n ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_le_log (by positivity) (by linarith)
      simp only [H]; linarith
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
      rw [div_le_iff₀ hl, add_mul, inv_mul_cancel₀ hl.ne', one_mul]
      have := (H_bounds n).2
      simp only [H]; linarith
  have hRH : Tendsto (fun n => R n / H n) atTop (𝓝 0) := hR.tendsto_div_nhds_zero
  have hlim : Tendsto (fun n => L * (H n / Real.log n) + (R n / H n) * (H n / Real.log n)) atTop
      (𝓝 (L * 1 + 0 * 1)) := (hHlog.const_mul L).add (hRH.mul hHlog)
  rw [mul_one, zero_mul, add_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hH : 0 < H n := by
    have := (H_bounds n).1
    have h2 : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
    simp only [H] at this ⊢; linarith
  rw [hX n]
  field_simp

lemma cl_zero {d : ℕ} (q : Orders d 0) : chainLength q univ = 0 := by
  obtain ⟨T, -, -, hcard⟩ := exists_cl q univ
  have : T = ∅ := Subsingleton.elim _ _
  rw [← hcard, this, card_empty]

lemma cl_pos {d m : ℕ} (q : Orders d m) (hm : 0 < m) : 1 ≤ chainLength q univ := by
  have := card_le_cl q (subset_univ {(⟨0, hm⟩ : Fin m)}) (by
    intro i hi j hj hij
    rw [mem_singleton] at hi hj
    exact absurd (hi.trans hj.symm) hij)
  simpa using this

lemma cl_two {d m : ℕ} (q : Orders d m) {i j : Fin m} (h : Precedes q i j) : 2 ≤ chainLength q univ := by
  have := card_le_cl q (subset_univ {i, j}) (by
    intro a ha b hb hab
    rw [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd rfl hab)
  rwa [card_pair h.1] at this

lemma cl_le_one {d m : ℕ} (q : Orders d m) (hno : ∀ i j, ¬ Precedes q i j) : chainLength q univ ≤ 1 := by
  obtain ⟨T, -, hc, hcard⟩ := exists_cl q univ
  rw [← hcard, Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  rcases hc a ha b hb hab with h | h
  · exact hno a b h
  · exact hno b a h

lemma hm_zero (m : ℕ) : heightMass 2 m 0 = if m = 0 then 1 else 0 := by
  rw [hm_eq]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : univ.filter (fun q : Orders 2 0 => chainLength q univ = 0) = univ := by
      ext q; simp only [mem_filter, mem_univ, true_and, iff_true]; exact cl_zero q
    rw [this, card_univ, card_orders]; simp
  · have : univ.filter (fun q : Orders 2 m => chainLength q univ = 0) = ∅ := by
      ext q; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      have := cl_pos q hm; omega
    rw [this, if_neg hm.ne']; simp

lemma no_prec_rev {m : ℕ} (q : Orders 2 m) (hno : ∀ i j, ¬ Precedes q i j) :
    q 1 = Fin.revPerm * q 0 := by
  let g : Fin m → Fin m := fun x => Fin.rev (q 1 ((q 0).symm x))
  have hg : StrictMono g := by
    intro x y hxy
    have hij : (q 0).symm x ≠ (q 0).symm y := fun h => hxy.ne ((q 0).symm.injective h)
    have h0 : q 0 ((q 0).symm x) < q 0 ((q 0).symm y) := by simpa using hxy
    have hn : ¬ q 1 ((q 0).symm x) < q 1 ((q 0).symm y) := fun h1 =>
      hno _ _ ⟨hij, fun a => by fin_cases a; exacts [h0, h1]⟩
    have h1 : q 1 ((q 0).symm y) < q 1 ((q 0).symm x) :=
      lt_of_le_of_ne (not_lt.1 hn) ((q 1).injective.ne hij.symm)
    exact Fin.rev_lt_rev.2 h1
  have hgid : g = id := by
    have e1 := Finset.orderEmbOfFin_unique (s := (univ : Finset (Fin m))) (k := m) (by simp)
      (f := g) (fun x => mem_univ _) hg
    have e2 := Finset.orderEmbOfFin_unique (s := (univ : Finset (Fin m))) (k := m) (by simp)
      (f := id) (fun x => mem_univ _) strictMono_id
    rw [e1, e2]
  ext i
  have := congrFun hgid (q 0 i)
  simp only [g, Equiv.symm_apply_apply, id] at this
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply]
  rw [← this, Fin.rev_rev]

lemma count_one (m : ℕ) (hm : 0 < m) :
    #(univ.filter (fun q : Orders 2 m => chainLength q univ = 1)) = m.factorial := by
  have hf : univ.filter (fun q : Orders 2 m => chainLength q univ = 1) =
      univ.filter (fun q : Orders 2 m => ∀ i j, ¬ Precedes q i j) := by
    apply filter_congr; intro q _
    constructor
    · intro h i j hp; have := cl_two q hp; omega
    · intro h; have := cl_pos q hm; have := cl_le_one q h; omega
  rw [hf]
  have : #(univ : Finset (Equiv.Perm (Fin m))) = m.factorial := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← this]
  apply Finset.card_nbij' (fun q => q 0) (fun σ => ![σ, Fin.revPerm * σ])
  · intro q _; simp
  · intro σ _
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    rintro i j ⟨_, h⟩
    have h0 := h 0
    have h1 := h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Equiv.Perm.mul_apply,
      Fin.revPerm_apply, Fin.rev_lt_rev] at h0 h1
    exact lt_asymm h0 h1
  · intro q hq
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq
    funext a; fin_cases a
    · rfl
    · simp [no_prec_rev q hq]
  · intro σ _; simp

lemma hm_one (m : ℕ) : heightMass 2 m 1 = if m = 0 then 0 else (1 : ℝ) / m.factorial := by
  rw [hm_eq]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : univ.filter (fun q : Orders 2 0 => chainLength q univ = 1) = ∅ := by
      ext q; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; rw [cl_zero]; omega
    rw [this]; simp
  · rw [count_one m hm, if_neg hm.ne']
    have : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp

theorem lc1 : layerConstant 1 = 1 := by
  unfold layerConstant
  rw [tsum_eq_single 0]
  · simp [hm_zero]
  · intro m hm; simp [hm_zero, hm]

theorem lc2 : layerConstant 2 = Real.exp 1 - 1 := by
  unfold layerConstant
  have e : HasSum (fun n : ℕ => (1 : ℝ) ^ n / n.factorial) (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  have e2 : HasSum (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
  have hs : HasSum (fun m => heightMass 2 m (2 - 1)) (Real.exp 1 - 1) := by
    have hf : (fun m => heightMass 2 m (2 - 1)) =
        (fun n : ℕ => (1 : ℝ) ^ n / n.factorial - if n = 0 then (1 : ℝ) else 0) := by
      funext m
      rw [show 2 - 1 = 1 from rfl, hm_one]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · simp [hm.ne']
    rw [hf]; exact e.sub e2
  exact hs.tsum_eq

end OMA.P143611

theorem OMA.solution : type_of% @OMA.S_mo_143611.main :=
  ⟨OMA.P143611.part1, OMA.P143611.part2, OMA.P143611.part3, OMA.P143611.lc1, OMA.P143611.lc2⟩
