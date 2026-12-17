import FormalConjectures.ErdosProblems.«78»

/-!
# Erdős 78 (nonconstructive): `(2 ^ (1/4)) ^ k < R(k)` for `k ≥ 9`

Argument: Erdős's union bound. A colouring `c : Sym2 (Fin m) → Bool` gives the graph
`fromEdgeSet {e | c e}`; a `k`-clique (resp. independent `k`-set) `t` forces `c` to be constant
on the `k.choose 2` off-diagonal pairs of `t`, a `piFinset` of size `2 ^ (N - k.choose 2)`.
When `2 * m.choose k < 2 ^ k.choose 2` some colouring avoids all of them. This is applied to
`m = R(k)` itself (via `le_csInf`), so no restriction of graphs is needed. Nonemptiness of the
Ramsey set comes from the usual induction on `k, l`, phrased with `IsNClique` on finsets.

Reused from the incumbent proof (credited to @TheWaler): the overall plan (Ramsey set nonempty by
induction on `k` and `l` splitting neighbours/non-neighbours of a vertex; union bound over
`k`-subsets and the two colours using Boolean edge labellings; the bound `choose ≤ n ^ k`), the
choice `n = 2 ^ (k / 3)` with threshold `k ≥ 9`, and the exponent inequality
`k / 3 * k + 1 < k * (k - 1) / 2`. New here: Sym2 colourings with `piFinset` counting, the
clique formulation via `not_cliqueFree_iff_top_isContained`, and the constant `2 ^ (1/4)`
compared through `rpow`.
-/

open SimpleGraph Finset

lemma ramsey : ∀ k l, ∃ N, ∀ (V : Type) (G : SimpleGraph V) (s : Finset V), N ≤ #s →
    (∃ t ⊆ s, G.IsNClique k t) ∨ ∃ t ⊆ s, Gᶜ.IsNClique l t := by
  classical
  intro k
  induction k with
  | zero => exact fun _ => ⟨0, fun V G s _ => .inl ⟨∅, by simp⟩⟩
  | succ k ihk =>
    intro l
    induction l with
    | zero => exact ⟨0, fun V G s _ => .inr ⟨∅, by simp⟩⟩
    | succ l ihl =>
      obtain ⟨A, hA⟩ := ihk (l + 1)
      obtain ⟨B, hB⟩ := ihl
      refine ⟨A + B + 1, fun V G s hs => ?_⟩
      obtain ⟨v, hv⟩ : s.Nonempty := card_pos.1 (by omega)
      have := card_filter_add_card_filter_not (s := s.erase v) (G.Adj v)
      rw [card_erase_of_mem hv] at this
      have H : ∀ {p : V → Prop} [DecidablePred p] {t}, t ⊆ (s.erase v).filter p →
          t ⊆ s ∧ ∀ b ∈ t, b ≠ v ∧ p b := fun ht =>
        ⟨(ht.trans (filter_subset _ _)).trans (erase_subset _ _), fun b hb =>
          ⟨ne_of_mem_erase (mem_filter.1 (ht hb)).1, (mem_filter.1 (ht hb)).2⟩⟩
      by_cases h : A ≤ #((s.erase v).filter (G.Adj v))
      · obtain ⟨t, ht, h⟩ | ⟨t, ht, h⟩ := hA V G _ h
        · exact .inl ⟨insert v t, insert_subset hv (H ht).1, h.insert fun b hb => ((H ht).2 b hb).2⟩
        · exact .inr ⟨t, (H ht).1, h⟩
      · obtain ⟨t, ht, h⟩ | ⟨t, ht, h⟩ := hB V G ((s.erase v).filter (¬G.Adj v ·)) (by omega)
        · exact .inl ⟨t, (H ht).1, h⟩
        · exact .inr ⟨insert v t, insert_subset hv (H ht).1, h.insert fun b hb =>
            ⟨((H ht).2 b hb).1.symm, ((H ht).2 b hb).2⟩⟩

theorem OMA.solution : type_of% @Erdos78.erdos_78.variants.nonconstructive := by
  classical
  refine ⟨2 ^ (1 / 4 : ℝ), Real.one_lt_rpow (by norm_num) (by norm_num),
    Filter.eventually_atTop.2 ⟨9, fun k hk => ?_⟩⟩
  have h3 : (k : ℝ) ≤ 3 * (k / 3 : ℕ) + 2 := by exact_mod_cast (by omega : k ≤ 3 * (k / 3) + 2)
  have h9 : (9 : ℝ) ≤ k := by exact_mod_cast hk
  refine lt_of_lt_of_le (b := ((2 ^ (k / 3) : ℕ) : ℝ)) ?_ ?_
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Nat.cast_pow, ← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hp : ∀ m ≤ 2 ^ (k / 3), 2 * m.choose k < 2 ^ k.choose 2 := fun m hm =>
    calc 2 * m.choose k ≤ 2 * (2 ^ (k / 3)) ^ k :=
          Nat.mul_le_mul_left 2 ((m.choose_le_pow k).trans (Nat.pow_le_pow_left hm k))
      _ = 2 ^ (k / 3 * k + 1) := by ring
      _ < _ := Nat.pow_lt_pow_right (by norm_num) (by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [Nat.choose_two_right, Nat.add_sub_cancel]
        apply (Nat.le_div_iff_mul_le two_pos).2
        nlinarith [Nat.div_mul_le_self (j + 1) 3])
  obtain ⟨N, hN⟩ := ramsey k k
  refine Nat.cast_le.2 (le_csInf ⟨N, fun C => (hN _ C univ (by simp)).imp
    (fun ⟨t, _, h⟩ => (not_cliqueFree_iff_top_isContained k).1 fun H => H t h)
    (fun ⟨t, _, h⟩ => (not_cliqueFree_iff_top_isContained k).1 fun H => H t h)⟩
    fun m hm => not_lt.1 fun hm' => ?_)
  refine (exists_mem_notMem_of_card_lt_card (t := univ)
    (s := (univ.powersetCard k).biUnion fun t => univ.biUnion fun b : Bool =>
      Fintype.piFinset fun e : Sym2 (Fin m) =>
        if e ∈ t.offDiag.image Sym2.mk.uncurry then {b} else univ) ?_).elim fun c ⟨_, hc⟩ => ?_
  · refine (card_biUnion_le_card_mul _ _ (2 * 2 ^ ((m + 1).choose 2 - k.choose 2)) fun t ht =>
      (card_biUnion_le_card_mul _ _ (2 ^ ((m + 1).choose 2 - k.choose 2)) fun b _ => ?_).trans_eq (by simp)).trans_lt ?_
    · simp only [Fintype.card_piFinset, apply_ite card, card_singleton, card_univ, Fintype.card_bool,
        prod_ite, prod_const_one, one_mul, prod_const, filter_notMem_eq_sdiff, card_univ_sdiff,
        Sym2.card_image_offDiag, (mem_powersetCard.1 ht).2, Sym2.card, Fintype.card_fin, le_refl]
    rcases lt_or_ge m k with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.choose_le_choose 2 (h.trans m.le_succ))
    simp only [card_powersetCard, card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
      Sym2.card, hd, Nat.add_sub_cancel_left, pow_add]
    rw [← mul_assoc, mul_comm _ 2]
    exact Nat.mul_lt_mul_of_pos_right (hp m hm'.le) (by positivity)
  have key : ∀ t : Finset (Fin m), #t = k → ∀ b, (∀ u ∈ t, ∀ v ∈ t, u ≠ v → c s(u, v) = b) →
      False := fun t ht b H => hc (mem_biUnion.2 ⟨t, by simp [ht], mem_biUnion.2 ⟨b, mem_univ _,
    Fintype.mem_piFinset.2 fun e => by
      split_ifs with he
      · simp at he ⊢
        obtain ⟨u, v, ⟨hu, hv, huv⟩, rfl⟩ := he
        exact H u hu v hv huv
      · simp⟩⟩)
  rcases hm (fromEdgeSet {e | c e}) with h | h <;>
    obtain ⟨t, ht⟩ := not_forall_not.1 ((not_cliqueFree_iff_top_isContained k).2 h) <;>
    exact key t ht.2 _ fun u hu v hv huv => by simpa [huv] using ht.1 hu hv huv
