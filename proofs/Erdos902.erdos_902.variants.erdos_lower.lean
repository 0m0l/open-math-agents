import FormalConjectures.ErdosProblems.«902»

/-!
Lower bound 2^(n+1)-1 <= f n for Erdos 902.
Lower part: induction over finsets U of a tournament with the hereditary property
(every set of at most k vertices of U is dominated inside U); a vertex of U with in-degree
below half (double counting via sum_comm) has an in-neighbourhood with the property for k-1.
Nonemptiness: union bound over random tournaments encoded by c : Fin m x Fin m -> Bool,
with a -> b iff xor (c(a,b)) (c(b,a)) = (a < b), bad colourings injected into a product
type; the numeric inequality comes from tendsto_pow_const_mul_const_pow_of_abs_lt_one.
Reused from the incumbent proof: the overall strategy (in-neighbourhood induction from a vertex
of in-degree at most (m-1)/2, padding a small set to size n, counting in-degree sums, and the
union bound with an injective encoding of bad tournaments and the choose_le_pow estimate).
-/

open Finset

namespace OMA

theorem low {V : Type*} [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (hT : G.IsTournament)
    (k : ℕ) : ∀ U : Finset V, (∀ E ⊆ U, #E ≤ k → ∃ x ∈ U, x ∉ E ∧ ∀ e ∈ E, G.Adj x e) →
      2 ^ (k + 1) ≤ #U + 1 := by
  induction k with
  | zero =>
    intro U h
    obtain ⟨x, hx, -⟩ := h ∅ (empty_subset _) le_rfl
    have := card_pos.2 ⟨x, hx⟩
    omega
  | succ k ih =>
    intro U h
    obtain ⟨x, hx, -⟩ := h ∅ (empty_subset _) (Nat.zero_le _)
    have key : ∀ v ∈ U, #(U.filter (G.Adj · v)) + #(U.filter (G.Adj v ·)) + 1 = #U := by
      intro v hv
      rw [← card_erase_add_one hv, ← filter_ne', card_filter, card_filter, card_filter,
        ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : y = v
      · simp [hy, hT.1]
      · have := hT.2 y v hy
        by_cases G.Adj y v <;> simp_all
    obtain ⟨ξ, hξ, hs⟩ : ∃ ξ ∈ U, 2 * #(U.filter (G.Adj · ξ)) < #U := by
      by_contra! h
      have h1 := sum_le_sum h
      have h2 := sum_congr rfl key
      have h3 : ∑ v ∈ U, #(U.filter (G.Adj · v)) = ∑ v ∈ U, #(U.filter (G.Adj v ·)) := by
        simp only [card_filter]; exact sum_comm
      simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at h1 h2
      have := card_pos.2 ⟨x, hx⟩
      nlinarith
    have := ih (U.filter (G.Adj · ξ)) fun E hE hk => by
      obtain ⟨q, hq, hqE, hd⟩ := h (insert ξ E) (insert_subset hξ (hE.trans (filter_subset _ _)))
        ((card_insert_le _ _).trans (by omega))
      exact ⟨q, mem_filter.2 ⟨hq, hd ξ (mem_insert_self _ _)⟩, fun h => hqE (mem_insert_of_mem h),
        fun e he => hd e (mem_insert_of_mem he)⟩
    rw [pow_succ]
    omega

variable {m : ℕ}

def T (c : Fin m × Fin m → Bool) : Digraph (Fin m) :=
  ⟨fun a b => a ≠ b ∧ xor (c (a, b)) (c (b, a)) = decide (a < b)⟩

theorem T_tour (c : Fin m × Fin m → Bool) : (T c).IsTournament := by
  refine ⟨fun v h => h.1 rfl, fun u v h => ?_⟩
  rcases lt_or_gt_of_ne h with h' | h' <;> simp only [T, ne_eq, h, Ne.symm h, not_false_eq_true,
    true_and] <;> cases c (u, v) <;> cases c (v, u) <;> simp [h', le_of_lt h', not_le.2 h', lt_asymm h']

instance (c : Fin m × Fin m → Bool) : DecidableRel (T c).Adj := fun _ _ => by unfold T; infer_instance

abbrev Tgt (S : Finset (Fin m)) :=
  ({v // v ∉ S} → {g : {s // s ∈ S} → Bool // g ≠ fun _ => true}) × ({x // x ∉ Sᶜ ×ˢ S} → Bool)

def enc (S : Finset (Fin m)) (c : {c // ∀ x ∉ S, ∃ e ∈ S, ¬(T c).Adj x e}) : Tgt S :=
  (fun v => ⟨fun s => decide ((T c.1).Adj v.1 s.1), fun hh => by
      obtain ⟨e, he, hn⟩ := c.2 v v.2
      simpa [hn] using congrFun hh ⟨e, he⟩⟩, fun x => c.1 x)

theorem enc_inj (S : Finset (Fin m)) : Function.Injective (enc S) := by
  rintro ⟨c, hc⟩ ⟨d, hd⟩ h
  simp only [enc, Prod.mk.injEq, funext_iff, Subtype.forall, Subtype.mk.injEq] at h
  apply Subtype.ext
  funext ⟨v, s⟩
  by_cases hx : (v, s) ∈ Sᶜ ×ˢ S
  · simp only [mem_product, mem_compl] at hx
    have e1 := h.1 v hx.1 s hx.2
    have e2 := h.2 (s, v) (by simp [hx.2])
    have hvs : v ≠ s := fun e => hx.1 (e ▸ hx.2)
    revert e1 e2
    simp only [T, decide_eq_decide, ne_eq, hvs, not_false_eq_true, true_and]
    cases c (v, s) <;> cases d (v, s) <;> cases c (s, v) <;> cases d (s, v) <;> simp <;> rw [← not_le] <;> tauto
  · exact h.2 _ hx

theorem card_bad (S : Finset (Fin m)) :
    #(univ.filter fun c => ∀ x ∉ S, ∃ e ∈ S, ¬(T c).Adj x e) ≤
      (2 ^ #S - 1) ^ (m - #S) * 2 ^ (m * m - (m - #S) * #S) := by
  classical
  have := Fintype.card_le_of_injective _ (enc_inj S)
  rw [Fintype.card_subtype] at this
  convert this using 1
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe]
  simp [card_compl]

theorem host (n : ℕ) (hn : n ≤ m) (h : m.choose n * (2 ^ n - 1) ^ (m - n) < 2 ^ ((m - n) * n)) :
    ∃ G : Digraph (Fin m), G.IsTournament ∧ Erdos902.HasPropertyS G n := by
  classical
  by_contra! hc
  have h1 : (univ : Finset (Fin m × Fin m → Bool)) ⊆ (powersetCard n univ).biUnion
      fun S => univ.filter fun c => ∀ x ∉ S, ∃ e ∈ S, ¬(T c).Adj x e := by
    intro c _
    simpa [Erdos902.HasPropertyS] using hc _ (T_tour c)
  have h2 := (card_le_card h1).trans (card_biUnion_le_card_mul _ _ _ fun S hS =>
    (mem_powersetCard.1 hS).2 ▸ card_bad S)
  have := Nat.mul_lt_mul_of_pos_right h (pow_pos two_pos (m * m - (m - n) * n))
  rw [← pow_add, Nat.add_sub_cancel' (Nat.mul_le_mul (Nat.sub_le _ _) hn), mul_assoc] at this
  simp at h2
  linarith

theorem num (n : ℕ) : ∃ T, (T + n).choose n * (2 ^ n - 1) ^ T < 2 ^ (T * n) := by
  set r : ℝ := (2 ^ n - 1 : ℕ) / 2 ^ n with hr
  have h0 : 0 < r ^ n := by
    rcases n with _ | n
    · simp
    · exact pow_pos (div_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))))
        (by positivity)) _
  have h1 : |r| < 1 := by
    rw [abs_of_nonneg (by positivity), hr, div_lt_one (by positivity)]
    exact_mod_cast Nat.sub_lt (by positivity) one_pos
  obtain ⟨T, hT⟩ := (((tendsto_pow_const_mul_const_pow_of_abs_lt_one n h1).comp
    (Filter.tendsto_add_atTop_nat n)).eventually (gt_mem_nhds h0)).exists
  refine ⟨T, (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)).trans_lt ?_⟩
  simp only [Function.comp_apply, pow_add] at hT
  have : ((T + n : ℕ) : ℝ) ^ n * r ^ T < 1 := by nlinarith
  rw [hr, div_pow, mul_div_assoc', div_lt_one (by positivity), ← pow_mul, mul_comm n] at this
  exact_mod_cast this

end OMA

theorem OMA.solution : type_of% @Erdos902.erdos_902.variants.erdos_lower := by
  intro n
  classical
  obtain ⟨t, ht⟩ := OMA.num n
  unfold Erdos902.f
  refine le_csInf ⟨t + n, by omega, OMA.host n (by omega) (by simpa using ht)⟩ ?_
  rintro m ⟨hm, G, hT, hS⟩
  have := OMA.low G hT n univ fun E _ hE => by
    obtain ⟨F, hF, hc⟩ := exists_superset_card_eq hE (by simpa using hm)
    obtain ⟨x, hx, hd⟩ := hS F hc
    exact ⟨x, mem_univ _, fun h => hx (hF h), fun e he => hd e (hF he)⟩
  simp at this
  omega
