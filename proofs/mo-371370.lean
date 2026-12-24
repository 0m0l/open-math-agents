import OMAStatements.S_mo_371370
import Mathlib

namespace M371370

open Finset

theorem choose_sub_ge (M k : ℕ) : ∀ j : ℕ, k + j ≤ M →
    (M.choose k : ℝ) * ((((M - k - j : ℕ) : ℝ)) / (M : ℝ)) ^ j ≤ ((M - j).choose k : ℝ) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro h
    have h1 := ih (by omega)
    have hP := Nat.choose_mul_succ_eq (M - (j+1)) k
    have e1 : M - (j+1) + 1 = M - j := by omega
    rw [e1] at hP
    have hMj : (0:ℝ) < ((M - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - j)
    have hM : (0:ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hc : ((M - (j+1)).choose k : ℝ) * ((M - j : ℕ) : ℝ)
        = ((M - j).choose k : ℝ) * ((M - j - k : ℕ) : ℝ) := by exact_mod_cast hP
    set x : ℝ := (((M - k - (j+1) : ℕ) : ℝ)) / (M : ℝ) with hx
    have hx0 : 0 ≤ x := by positivity
    have hxy : x ≤ (((M - k - j : ℕ) : ℝ)) / (M : ℝ) := by
      apply div_le_div_of_nonneg_right _ hM.le
      exact_mod_cast (by omega : M - k - (j+1) ≤ M - k - j)
    have hxz : x * ((M - j : ℕ) : ℝ) ≤ ((M - j - k : ℕ) : ℝ) := by
      rw [hx, div_mul_eq_mul_div, div_le_iff₀ hM]
      have h2 : ((M - k - (j+1) : ℕ) : ℝ) ≤ ((M - j - k : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have h3 : ((M - j : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega)
      have h4 : (0:ℝ) ≤ ((M - k - (j+1) : ℕ) : ℝ) := by positivity
      have h5 : (0:ℝ) ≤ ((M - j : ℕ) : ℝ) := by positivity
      nlinarith
    have hstep : (M.choose k : ℝ) * x ^ j ≤ ((M - j).choose k : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxy j) (by positivity)) h1
    rw [pow_succ, ← mul_assoc]
    have h6 : (M.choose k : ℝ) * x ^ j * x ≤ ((M - j).choose k : ℝ) * x :=
      mul_le_mul_of_nonneg_right hstep hx0
    refine le_trans h6 ?_
    have hpos : (0:ℝ) ≤ ((M - j).choose k : ℝ) := by positivity
    refine le_of_mul_le_mul_right ?_ hMj
    rw [hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hxz hpos

theorem ratio (N s u a Nmax D : ℕ) (hu1 : 1 ≤ u) (huD : u ≤ D) (hs : a ≤ s) (ha1 : 1 ≤ a)
    (hgap : a + u + s ≤ N) (hN : N ≤ Nmax) :
    ((a:ℝ) / Nmax) ^ (D+1) * (N.choose s : ℝ) ≤ ((N - u).choose (s - 1) : ℝ) := by
  have key := choose_sub_ge (N - 1) (s - 1) (u - 1) (by omega)
  have e1 : N - 1 - (u - 1) = N - u := by omega
  rw [e1] at key
  have hsc := Nat.add_one_mul_choose_eq (N - 1) (s - 1)
  have e2 : N - 1 + 1 = N := by omega
  have e3 : s - 1 + 1 = s := by omega
  rw [e2, e3] at hsc
  have hscR : (N : ℝ) * ((N-1).choose (s-1) : ℝ) = (N.choose s : ℝ) * s := by exact_mod_cast hsc
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1pos : (0:ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hNmax : (0:ℝ) < Nmax := by exact_mod_cast (by omega : 0 < Nmax)
  set y : ℝ := (a:ℝ) / Nmax with hy
  set z : ℝ := ((N - 1 - (s - 1) - (u - 1) : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) with hz
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by
    rw [hy, div_le_one hNmax]; exact_mod_cast (by omega : a ≤ Nmax)
  have hyz : y ≤ z := by
    rw [hy, hz, div_le_div_iff₀ hNmax hN1pos]
    have h1 : (a:ℝ) ≤ ((N - 1 - (s - 1) - (u - 1) : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have h2 : ((N - 1 : ℕ) : ℝ) ≤ Nmax := by exact_mod_cast (by omega)
    have h3 : (0:ℝ) ≤ a := by positivity
    nlinarith
  have hys : y ≤ (s:ℝ) / N := by
    rw [hy, div_le_div_iff₀ hNmax hNpos]
    have h1 : (a:ℝ) ≤ s := by exact_mod_cast hs
    have h2 : (N:ℝ) ≤ Nmax := by exact_mod_cast hN
    have h3 : (0:ℝ) ≤ a := by positivity
    nlinarith
  have hpow : y ^ (D+1) ≤ y * z ^ (u - 1) := by
    rw [pow_succ']
    apply mul_le_mul_of_nonneg_left _ hy0
    calc y ^ D ≤ y ^ (u - 1) := pow_le_pow_of_le_one hy0 hy1 (by omega)
      _ ≤ z ^ (u - 1) := pow_le_pow_left₀ hy0 hyz _
  have hC : (0:ℝ) ≤ (N.choose s : ℝ) := by positivity
  have hz0 : 0 ≤ z := by positivity
  have hrw : ((N-1).choose (s-1) : ℝ) = (N.choose s : ℝ) * s / N := by
    rw [eq_div_iff hNpos.ne']
    linear_combination hscR
  calc y ^ (D+1) * (N.choose s : ℝ) ≤ y * z ^ (u-1) * (N.choose s : ℝ) :=
        mul_le_mul_of_nonneg_right hpow hC
    _ ≤ (s:ℝ) / N * z ^ (u-1) * (N.choose s : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hC
        exact mul_le_mul_of_nonneg_right hys (by positivity)
    _ = ((N-1).choose (s-1) : ℝ) * z ^ (u-1) := by
        rw [hrw]; field_simp
    _ ≤ _ := key

variable {α : Type*} [DecidableEq α]

def bad (U : α → Finset α) (B G : Finset α) (s : ℕ) : Finset (Finset α) :=
  (G.powersetCard s).filter (fun S => ∀ r ∈ B, S ∩ U r ≠ {r})

theorem union_inj {U0 G' A B A' B' : Finset α} (hd : Disjoint U0 G') (hA : A ⊆ U0) (hB : B ⊆ G')
    (hA' : A' ⊆ U0) (hB' : B' ⊆ G') (h : A ∪ B = A' ∪ B') : A = A' ∧ B = B' := by
  have hd' := fun x (h1 : x ∈ U0) (h2 : x ∈ G') => Finset.disjoint_left.1 hd h1 h2
  constructor
  · ext x
    have hx := Finset.ext_iff.1 h x
    simp only [Finset.mem_union] at hx
    have := @hA x; have := @hB x; have := @hA' x; have := @hB' x; have := hd' x
    tauto
  · ext x
    have hx := Finset.ext_iff.1 h x
    simp only [Finset.mem_union] at hx
    have := @hA x; have := @hB x; have := @hA' x; have := @hB' x; have := hd' x
    tauto

theorem sum_le (U0 G' : Finset α) (s : ℕ) (hd : Disjoint U0 G') (hs : U0.card ≤ s) :
    ∑ T ∈ U0.powerset, (G'.card.choose (s - T.card)) ≤ (U0 ∪ G').card.choose s := by
  have e : ∑ T ∈ U0.powerset, (G'.card.choose (s - T.card))
      = (U0.powerset.sigma (fun T => G'.powersetCard (s - T.card))).card := by
    rw [Finset.card_sigma]
    simp [Finset.card_powersetCard]
  rw [e, ← Finset.card_powersetCard]
  apply Finset.card_le_card_of_injOn (fun p => p.1 ∪ p.2)
  · intro p hp
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_powerset,
      Finset.mem_powersetCard] at hp
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨Finset.union_subset_union h1 h2, ?_⟩
    rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left h1
      (Finset.disjoint_of_subset_right h2 hd)), h3]
    have := Finset.card_le_card h1
    omega
  · intro p hp q hq h
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_powerset,
      Finset.mem_powersetCard] at hp hq
    have := union_inj hd hp.1 hp.2.1 hq.1 hq.2.1 h
    exact Sigma.ext this.1 (heq_of_eq this.2)

theorem bad_card (U : α → Finset α) (D a Nmax : ℕ) (p0 : ℝ) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    (hp : p0 = ((a:ℝ) / Nmax) ^ (D+1)) (ha : 1 ≤ a) :
    ∀ B : Finset α, (∀ r ∈ B, r ∈ U r ∧ (U r).card ≤ D) → (B : Set α).PairwiseDisjoint U →
    ∀ (G : Finset α) (s : ℕ), (∀ r ∈ B, U r ⊆ G) → a + B.card * D ≤ s →
      a + B.card * D + s ≤ G.card → G.card ≤ Nmax →
      ((bad U B G s).card : ℝ) ≤ (1 - p0) ^ B.card * (G.card.choose s : ℝ) := by
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro _ _ G s _ _ _ _
    simp [bad, Finset.card_powersetCard]
  | insert r B hrB ih =>
    intro hU hpd G s hsub h1 h2 h3
    rw [Finset.card_insert_of_notMem hrB] at h1 h2 ⊢
    have hm : (B.card + 1) * D = B.card * D + D := by ring
    rw [hm] at h1 h2
    have hUr := hU r (Finset.mem_insert_self r B)
    have hU0G : U r ⊆ G := hsub r (Finset.mem_insert_self r B)
    have hdisj : Disjoint (U r) (G \ U r) := Finset.disjoint_sdiff
    have hG' : (G \ U r).card = G.card - (U r).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 hU0G]
    have hUcard := Finset.card_le_card hU0G
    have hdB : ∀ r' ∈ B, Disjoint (U r) (U r') := by
      intro r' hr'
      apply hpd (Finset.mem_coe.2 (Finset.mem_insert_self r B))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hr'))
      rintro rfl; exact hrB hr'
    have hA : (bad U (insert r B) G s).card ≤
        ∑ T ∈ (U r).powerset.erase {r}, (bad U B (G \ U r) (s - T.card)).card := by
      rw [← Finset.card_sigma]
      apply Finset.card_le_card_of_injOn
        (fun S => (⟨S ∩ U r, S \ U r⟩ : Σ _ : Finset α, Finset α))
      · intro S hS
        simp only [bad, Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hS
        obtain ⟨⟨hSG, hScard⟩, hSbad⟩ := hS
        simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_erase,
          Finset.mem_powerset, bad, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨hSbad r (Finset.mem_insert_self r B), Finset.inter_subset_right⟩,
          ⟨Finset.sdiff_subset_sdiff hSG (Finset.Subset.refl _), ?_⟩, ?_⟩
        · have := Finset.card_sdiff_add_card_inter S (U r); omega
        · intro r' hr'
          have hd := hdB r' hr'
          have e : (S \ U r) ∩ U r' = S ∩ U r' := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_sdiff]
            constructor
            · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
            · rintro ⟨h1, h3⟩; exact ⟨⟨h1, fun h2 => Finset.disjoint_left.1 hd h2 h3⟩, h3⟩
          rw [e]; exact hSbad r' (Finset.mem_insert_of_mem hr')
      · intro S _ S' _ h
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        calc S = S \ U r ∪ S ∩ U r := (Finset.sdiff_union_inter _ _).symm
          _ = S' \ U r ∪ S' ∩ U r := by rw [h.1, h.2]
          _ = S' := Finset.sdiff_union_inter _ _
    have hB' : ∀ T ∈ (U r).powerset.erase {r}, ((bad U B (G \ U r) (s - T.card)).card : ℝ) ≤
        (1 - p0) ^ B.card * ((G \ U r).card.choose (s - T.card) : ℝ) := by
      intro T hT
      have hTU : T ⊆ U r := Finset.mem_powerset.1 (Finset.mem_of_mem_erase hT)
      have hTc : T.card ≤ D := (Finset.card_le_card hTU).trans hUr.2
      apply ih (fun r' hr' => hU r' (Finset.mem_insert_of_mem hr'))
        (hpd.subset (Finset.coe_subset.2 (Finset.subset_insert r B)))
      · intro r' hr' x hx
        rw [Finset.mem_sdiff]
        exact ⟨hsub r' (Finset.mem_insert_of_mem hr') hx,
          fun h => Finset.disjoint_left.1 (hdB r' hr') h hx⟩
      · omega
      · rw [hG']; omega
      · rw [hG']; omega
    have hsum : ∑ T ∈ (U r).powerset, (((G \ U r).card.choose (s - T.card) : ℕ) : ℝ)
        ≤ (G.card.choose s : ℝ) := by
      have := sum_le (U r) (G \ U r) s hdisj (by omega)
      rw [Finset.union_sdiff_of_subset hU0G] at this
      exact_mod_cast this
    have hmem : ({r} : Finset α) ∈ (U r).powerset :=
      Finset.mem_powerset.2 (Finset.singleton_subset_iff.2 hUr.1)
    have hsplit := Finset.add_sum_erase (U r).powerset
      (fun T => (((G \ U r).card.choose (s - T.card) : ℕ) : ℝ)) hmem
    simp only [Finset.card_singleton] at hsplit
    have hrat := ratio G.card s (U r).card a Nmax D (Finset.card_pos.2 ⟨r, hUr.1⟩) hUr.2
      (by omega) ha (by omega) h3
    rw [← hp, ← hG'] at hrat
    have hq : (0:ℝ) ≤ (1 - p0) ^ B.card := pow_nonneg (by linarith) _
    calc ((bad U (insert r B) G s).card : ℝ)
        ≤ ∑ T ∈ (U r).powerset.erase {r}, ((bad U B (G \ U r) (s - T.card)).card : ℝ) := by
          exact_mod_cast hA
      _ ≤ ∑ T ∈ (U r).powerset.erase {r},
          (1 - p0) ^ B.card * ((G \ U r).card.choose (s - T.card) : ℝ) :=
          Finset.sum_le_sum hB'
      _ = (1 - p0) ^ B.card * ∑ T ∈ (U r).powerset.erase {r},
          ((G \ U r).card.choose (s - T.card) : ℝ) := by rw [Finset.mul_sum]
      _ ≤ (1 - p0) ^ B.card * ((1 - p0) * (G.card.choose s : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hq
          linarith
      _ = (1 - p0) ^ (B.card + 1) * (G.card.choose s : ℝ) := by ring

variable {β : Type*} [DecidableEq β]

theorem greedy (f : α → Finset β) (K : ℕ) : ∀ (n : ℕ) (A : Finset α), A.card = n →
    (∀ x ∈ A, (f x).Nonempty) →
    (∀ x ∈ A, (A.filter (fun y => ¬ Disjoint (f x) (f y))).card ≤ K) →
    ∃ B ⊆ A, A.card ≤ B.card * K ∧ (B : Set α).PairwiseDisjoint f := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hA hne hconf
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  · set A' := A.filter (fun y => Disjoint (f x) (f y)) with hA'
    have hxA' : x ∉ A' := by
      intro h
      have := (Finset.mem_filter.1 h).2
      rw [disjoint_self, Finset.bot_eq_empty] at this
      exact (hne x hx).ne_empty this
    have hcard : A.card ≤ A'.card + K := by
      have : A'.card + (A.filter (fun y => ¬ Disjoint (f x) (f y))).card = A.card :=
        Finset.card_filter_add_card_filter_not (s := A) (fun y => Disjoint (f x) (f y))
      have h2 := hconf x hx
      omega
    have hlt : A'.card < n := by
      rw [← hA]
      apply Finset.card_lt_card
      exact Finset.filter_ssubset.2 ⟨x, hx, fun h => hxA' (Finset.mem_filter.2 ⟨hx, h⟩)⟩
    obtain ⟨B', hB'A', hB'card, hB'pd⟩ := ih A'.card hlt A' rfl
      (fun y hy => hne y (Finset.filter_subset _ _ hy))
      (fun y hy => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
        (hconf y (Finset.filter_subset _ _ hy)))
    refine ⟨insert x B', Finset.insert_subset hx (hB'A'.trans (Finset.filter_subset _ _)), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (fun h => hxA' (hB'A' h))]
      nlinarith
    · rw [Finset.coe_insert]
      apply hB'pd.insert
      intro y hy _
      exact (Finset.mem_filter.1 (hB'A' hy)).2

end M371370

namespace M371370G

open Finset OMA.S_mo_371370

variable {C n : ℕ}

def Uset (edge : Edges C n) (r : Fin (C * n)) : Finset (Fin (C * n)) :=
  Finset.univ.filter (fun r' => ∃ l, edge l r = true ∧ edge l r' = true)

theorem U_card_le {d : ℕ} (edge : Edges C n) (hb : Biregular d edge) (r : Fin (C * n)) :
    (Uset edge r).card ≤ d * (C * d) := by
  have hsub : Uset edge r ⊆ (Finset.univ.filter (fun l => edge l r = true)).biUnion
      (fun l => Finset.univ.filter (fun r' => edge l r' = true)) := by
    intro r' hr'
    simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and] at hr'
    obtain ⟨l, h1, h2⟩ := hr'
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨l, h1, h2⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_biUnion_le_card_mul _ _ (C * d) (fun l _ => (hb.1 l).le)).trans ?_
  rw [hb.2 r]

theorem mem_U_self {d : ℕ} (edge : Edges C n) (hb : Biregular d edge) (hd : 0 < d)
    (r : Fin (C * n)) : r ∈ Uset edge r := by
  have : (Finset.univ.filter (fun l => edge l r = true)).Nonempty := by
    rw [← Finset.card_pos, hb.2 r]; exact hd
  obtain ⟨l, hl⟩ := this
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
  simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨l, hl, hl⟩

theorem conflict_le {d : ℕ} (edge : Edges C n) (hb : Biregular d edge) (x : Fin (C * n)) :
    (Finset.univ.filter (fun y => ¬ Disjoint (Uset edge x) (Uset edge y))).card
      ≤ d * (C * d) * (d * (C * d)) := by
  have hsub : Finset.univ.filter (fun y => ¬ Disjoint (Uset edge x) (Uset edge y)) ⊆
      (Uset edge x).biUnion (fun z => Uset edge z) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_disjoint_iff] at hy
    obtain ⟨z, hz1, hz2⟩ := hy
    simp only [Finset.mem_biUnion]
    refine ⟨z, hz1, ?_⟩
    simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and] at hz2 ⊢
    obtain ⟨l, h1, h2⟩ := hz2
    exact ⟨l, h2, h1⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_biUnion_le_card_mul _ _ _ (fun z _ => U_card_le edge hb z)).trans ?_
  exact Nat.mul_le_mul_right _ (U_card_le edge hb x)

theorem star {d : ℕ} (edge : Edges C n) (hb : Biregular d edge) (hd : 0 < d)
    (S : Finset (Fin (C * n))) (r : Fin (C * n)) (h : S ∩ Uset edge r = {r}) :
    SharpExpansion d edge S := by
  have hrS : r ∈ S := (Finset.mem_inter.1 (h ▸ Finset.mem_singleton_self r : r ∈ S ∩ Uset edge r)).1
  have hiso : ∀ r' ∈ S, r' ∈ Uset edge r → r' = r := by
    intro r' h1 h2
    have : r' ∈ S ∩ Uset edge r := Finset.mem_inter.2 ⟨h1, h2⟩
    rw [h] at this
    exact Finset.mem_singleton.1 this
  intro k hk
  constructor
  · intro X hX hXne hXk
    have hN : X ⊆ (neighbors edge S X).biUnion
        (fun r => Finset.univ.filter (fun l => edge l r = true)) := by
      intro l hl
      have := hX hl
      simp only [covered, Finset.mem_filter, Finset.mem_univ, true_and] at this
      obtain ⟨r', hr'S, hr'⟩ := this
      simp only [neighbors, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨r', ⟨hr'S, l, hl, hr'⟩, hr'⟩
    have h1 : X.card ≤ (neighbors edge S X).card * d :=
      (Finset.card_le_card hN).trans
        (Finset.card_biUnion_le_card_mul _ _ _ (fun r _ => (hb.2 r).le))
    have h2 : 1 ≤ (neighbors edge S X).card := by
      obtain ⟨l, hl⟩ := hXne
      have := hX hl
      simp only [covered, Finset.mem_filter, Finset.mem_univ, true_and] at this
      obtain ⟨r', hr'S, hr'⟩ := this
      apply Finset.card_pos.2
      exact ⟨r', Finset.mem_filter.2 ⟨hr'S, l, hl, hr'⟩⟩
    rcases le_total k d with hkd | hkd
    · rw [min_eq_left hkd]; nlinarith
    · rw [min_eq_right hkd]; nlinarith
  · obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq
      (s := Finset.univ.filter (fun l => edge l r = true)) (n := min k d)
      (by rw [hb.2 r]; exact min_le_right _ _)
    have hXl : ∀ l ∈ X, edge l r = true := fun l hl => by
      have := hXsub hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    refine ⟨X, ?_, hXcard, ?_⟩
    · intro l hl
      simp only [covered, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨r, hrS, hXl l hl⟩
    · rw [Finset.card_eq_one]
      refine ⟨r, ?_⟩
      ext r'
      simp only [neighbors, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hr'S, l, hl, hlr'⟩
        apply hiso r' hr'S
        simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨l, hXl l hl, hlr'⟩
      · rintro rfl
        have hXne : X.Nonempty := by
          rw [← Finset.card_pos, hXcard]; exact lt_min hk hd
        obtain ⟨l, hl⟩ := hXne
        exact ⟨hrS, l, hl, hXl l hl⟩

end M371370G

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_371370.main := by
  intro C d hC hd ε hε
  set D := d * (C * d) with hDdef
  set K := D * D with hKdef
  set Q := 8 * D * K with hQdef
  have hD : 1 ≤ D := by
    have : 1 ≤ C * d := Nat.mul_pos hC (by omega)
    rw [hDdef]; nlinarith
  have hK : 1 ≤ K := by rw [hKdef]; nlinarith
  have hQ : 8 * D ≤ Q := by rw [hQdef]; nlinarith
  have hKQ : K ≤ Q := by rw [hQdef]; nlinarith
  have hQpos : Q ≠ 0 := by omega
  have hCR : (1:ℝ) ≤ C := by exact_mod_cast hC
  set p0 : ℝ := ((1:ℝ) / (64 * C)) ^ (D+1) with hp0def
  have hb0 : (0:ℝ) < (1:ℝ) / (64 * C) := by positivity
  have hb1 : (1:ℝ) / (64 * C) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hp0 : 0 < p0 := by positivity
  have hp1 : p0 < 1 := pow_lt_one₀ hb0.le hb1 (by omega)
  have htend : Tendsto (fun n : ℕ => (1 - p0) ^ (n / Q)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp
      (Nat.tendsto_div_const_atTop hQpos)
  have hev := htend.eventually (gt_mem_nhds hε)
  filter_upwards [hev, eventually_ge_atTop 64] with n hn hn64
  intro edge hb
  classical
  set M := n / Q with hMdef
  set a := n / 32 with hadef
  set s := n / 4 with hsdef
  have hMQ : M * Q ≤ n := Nat.div_mul_le_self n Q
  have hMD : 8 * (M * D) ≤ n := by
    have : M * (8 * D) ≤ M * Q := Nat.mul_le_mul_left _ hQ
    nlinarith
  have hMK : M * K ≤ n := by
    have : M * K ≤ M * Q := Nat.mul_le_mul_left _ hKQ
    omega
  have hCn : n ≤ C * n := Nat.le_mul_of_pos_left n hC
  have hcardU : (Finset.univ : Finset (Fin (C * n))).card = C * n := by simp
  obtain ⟨B0, -, hB0card, hB0pd⟩ := M371370.greedy (M371370G.Uset edge) K _ Finset.univ rfl
    (fun x _ => ⟨x, M371370G.mem_U_self edge hb (by omega) x⟩)
    (fun x _ => M371370G.conflict_le edge hb x)
  rw [hcardU] at hB0card
  have hMB0 : M ≤ B0.card := by
    have : M * K ≤ B0.card * K := by omega
    exact Nat.le_of_mul_le_mul_right this (by omega)
  obtain ⟨B, hBB0, hBcard⟩ := Finset.exists_subset_card_eq hMB0
  have ha1 : 1 ≤ a := by omega
  have ha64 : n ≤ 64 * a := by omega
  have hNpos : (0:ℝ) < ((C * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < C * n)
  set p0' : ℝ := ((a:ℝ) / ((C * n : ℕ) : ℝ)) ^ (D+1) with hp0'def
  have hpp : p0 ≤ p0' := by
    apply pow_le_pow_left₀ hb0.le
    rw [div_le_div_iff₀ (by positivity) hNpos]
    have h1 : (n:ℝ) ≤ 64 * a := by exact_mod_cast ha64
    push_cast
    nlinarith
  have hp0'1 : p0' ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    rw [div_le_one hNpos]
    exact_mod_cast (by omega : a ≤ C * n)
  have hbad := M371370.bad_card (M371370G.Uset edge) D a (C * n) p0' (by positivity) hp0'1 rfl ha1
    B (fun r _ => ⟨M371370G.mem_U_self edge hb (by omega) r, M371370G.U_card_le edge hb r⟩)
    (hB0pd.subset (Finset.coe_subset.2 hBB0)) Finset.univ s (fun _ _ => Finset.subset_univ _)
    (by rw [hBcard]; omega) (by rw [hBcard, hcardU]; omega) (by rw [hcardU])
  rw [hBcard, hcardU] at hbad
  -- the fraction
  have hT : (0:ℝ) < ((C * n).choose s : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (C * n))).powersetCard s)
    (fun S => OMA.S_mo_371370.SharpExpansion d edge S)
  rw [Finset.card_powersetCard, hcardU] at hsplit
  have hneg : ((Finset.univ : Finset (Fin (C * n))).powersetCard s).filter
      (fun S => ¬ OMA.S_mo_371370.SharpExpansion d edge S) ⊆
      M371370.bad (M371370G.Uset edge) B Finset.univ s := by
    intro S hS
    simp only [Finset.mem_filter] at hS
    simp only [M371370.bad, Finset.mem_filter]
    refine ⟨hS.1, fun r _ hr => hS.2 (M371370G.star edge hb (by omega) S r hr)⟩
  have hnegR : ((((Finset.univ : Finset (Fin (C * n))).powersetCard s).filter
      (fun S => ¬ OMA.S_mo_371370.SharpExpansion d edge S)).card : ℝ)
      ≤ (1 - p0') ^ M * ((C * n).choose s : ℝ) :=
    le_trans (by exact_mod_cast Finset.card_le_card hneg) hbad
  have hq : (1 - p0') ^ M ≤ (1 - p0) ^ M := pow_le_pow_left₀ (by linarith) (by linarith) _
  have hsplitR : ((((Finset.univ : Finset (Fin (C * n))).powersetCard s).filter
      (fun S => OMA.S_mo_371370.SharpExpansion d edge S)).card : ℝ) +
      ((((Finset.univ : Finset (Fin (C * n))).powersetCard s).filter
      (fun S => ¬ OMA.S_mo_371370.SharpExpansion d edge S)).card : ℝ)
      = ((C * n).choose s : ℝ) := by exact_mod_cast hsplit
  unfold OMA.S_mo_371370.successFraction
  rw [lt_div_iff₀ hT]
  have hn' : (1 - p0) ^ M < ε := hn
  nlinarith
