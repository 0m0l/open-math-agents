import FormalConjectures.ErdosProblems.«732»

/-!
Erdős 732 (ii), Alon-style lower bound. The incumbent's approach is reused: pick a prime q near
sqrt n by Bertrand's postulate, take lines of a finite plane over ZMod q, truncate each line to a
prescribed size at least 3, complete the resulting partial linear space with all uncovered pairs as
2-blocks, encode a code c by how many blocks of each size occur, and recover c from the counts of
sizes at least 3; finally compare exp(c sqrt n log n) with q-power counts via logarithms (incumbent's
analytic estimate, simplified). Ideas credited to the incumbent (adapted from plby/lean-proofs,
informal argument by Noga Alon), including the bridge to blockSizeProfiles. New here: affine lines
y = a x + b in place of the projective plane, codes indexed directly by slots (size, copy) embedded
into the lines, completion done directly as a Finset of Finsets, and a shorter analytic estimate.
-/

open Finset

theorem core (n p m : ℕ) (hp : p.Prime) (hm : m + 3 ≤ p) (hn : p * p ≤ n) :
    p ^ m ≤ #(Hypergraph.blockSizeProfiles n) := by
  classical
  have := Fact.mk hp
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ZMod p × ZMod p) (β := Fin n)
    (by simpa using hn)
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m × Fin p) (β := ZMod p × ZMod p)
    (by simp; nlinarith)
  choose T hT using fun j : Fin m => exists_subset_card_eq (s := (univ : Finset (ZMod p)))
    (n := j + 3) (by simp; omega)
  let B (s : Fin m × Fin p) := (T s.1).image fun x => e (x, (l s).1 * x + (l s).2)
  have hB s : #(B s) = s.1 + 3 := by
    rw [card_image_of_injective _ fun x y h => (Prod.mk.inj (e.injective h)).1, (hT _).2]
  have key s t (x y : Fin n) (h : x ≠ y) (hx : x ∈ B s) (hy : y ∈ B s) (hx' : x ∈ B t)
      (hy' : y ∈ B t) : s = t := by
    simp only [B, mem_image] at hx hy hx' hy'
    obtain ⟨x, -, rfl⟩ := hx
    obtain ⟨y, -, rfl⟩ := hy
    obtain ⟨x', -, hx'⟩ := hx'
    obtain ⟨y', -, hy'⟩ := hy'
    simp only [e.injective.eq_iff, Prod.mk.injEq] at hx' hy'
    obtain ⟨rfl, hx'⟩ := hx'
    obtain ⟨rfl, hy'⟩ := hy'
    have h0 := (mul_eq_zero.1 (by linear_combination hx' - hy' :
      ((l s).1 - (l t).1) * (y' - x') = 0)).resolve_right (sub_ne_zero.2 fun h' => h (by rw [h']))
    exact l.injective (Prod.ext (sub_eq_zero.1 h0) (by linear_combination -hx' - x' * h0))
  have hBi : Function.Injective B := fun s t h => by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (by rw [hB]; omega : 1 < #(B s))
    exact key s t x y hxy hx hy (h ▸ hx) (h ▸ hy)
  let F (c : Fin m → Fin p) := (univ.filter fun s : Fin m × Fin p => s.2 < c s.1).map ⟨B, hBi⟩
  let H (c : Fin m → Fin p) := F c ∪ (univ.powersetCard 2).filter fun S => ∀ f ∈ F c, ¬ S ⊆ f
  have hcount c j : (H c).blockSizeProfile.count (j.1 + 3) = c j := by
    rw [Finset.blockSizeProfile, ← Multiset.coe_count, Multiset.sort_eq, Multiset.count_map,
      ← filter_val, card_val, filter_union, (filter_eq_empty_iff (s := filter _ _)).2 fun S hS h => by simp at hS; omega,
      union_empty, filter_map, card_map, ← Fin.card_Iio (c j), ← one_mul #(Iio _), ← card_singleton j, ← card_product]
    congr 1
    ext ⟨a, b⟩
    simp [hB, -singleton_product, Fin.val_inj]
    aesop
  have hmem c : (H c).blockSizeProfile ∈ Hypergraph.blockSizeProfiles n := by
    refine mem_image_of_mem _ (mem_filter.2 ⟨mem_powerset.2 fun S _ => mem_powerset.2 (subset_univ _),
      fun S hS => ?_, fun S hS => ?_⟩)
    · rcases mem_union.1 hS with h | h
      · obtain ⟨s, -, rfl⟩ := mem_map.1 h
        simp [hB]
      · simp at h; omega
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hS
    by_cases hc : ∃ f ∈ F c, {x, y} ⊆ f
    · obtain ⟨f, hf, hsub⟩ := hc
      refine ⟨f, ⟨mem_union_left _ hf, hsub⟩, fun g ⟨hg, hsg⟩ => ?_⟩
      rcases mem_union.1 hg with hg | hg
      · obtain ⟨s, -, rfl⟩ := mem_map.1 hg
        obtain ⟨t, -, rfl⟩ := mem_map.1 hf
        simp only [insert_subset_iff, singleton_subset_iff] at hsub hsg
        exact congrArg B (key s t x y hxy hsg.1 hsg.2 hsub.1 hsub.2)
      · simp at hg
        exact absurd ((eq_of_subset_of_card_le hsg (by rw [hg.1, card_pair hxy])) ▸ hsub) (hg.2 f hf)
    · refine ⟨{x, y}, ⟨mem_union_right _ (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _,
        card_pair hxy⟩, fun f hf h => hc ⟨f, hf, h⟩⟩), subset_rfl⟩, fun g ⟨hg, hsg⟩ => ?_⟩
      rcases mem_union.1 hg with hg | hg
      · exact absurd ⟨g, hg, hsg⟩ hc
      · simp at hg
        exact (eq_of_subset_of_card_le hsg (by rw [hg.1, card_pair hxy])).symm
  calc p ^ m = #(univ : Finset (Fin m → Fin p)) := by simp
    _ ≤ _ := card_le_card_of_injOn (fun c => (H c).blockSizeProfile) (fun c _ => hmem c)
      fun c _ d _ h => funext fun j => Fin.ext (by rw [← hcount, ← hcount]; exact congrArg _ h)

theorem OMA.solution : type_of% @Erdos732.erdos_732.parts.ii := by
  refine ⟨1 / 12, by norm_num, Filter.eventually_atTop.2 ⟨144, fun n hn => ?_⟩⟩
  have h12 : 12 ≤ Nat.sqrt n := Nat.le_sqrt'.2 (by linarith)
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.sqrt n / 2) (by omega)
  have h3 := Nat.sqrt_le' n
  have h4 : Nat.sqrt n + 1 ≤ 2 * p + 2 := by omega
  have h7 : 7 ≤ p := by omega
  have h5 : n ≤ p ^ 3 := (Nat.lt_succ_sqrt' n).le.trans ((Nat.pow_le_pow_left h4 2).trans
    (by nlinarith [Nat.mul_le_mul_right (p ^ 2) h7, Nat.mul_le_mul h7 h7]))
  have h6 : p ≤ Nat.sqrt n := by omega
  refine ((Real.le_log_iff_exp_le (by have := hp.pos; positivity)).1 ?_).trans
    (Nat.cast_le.2 (core n p (p - 3) hp (by omega) (by nlinarith [Nat.mul_le_mul h6 h6])))
  have A : √(n : ℝ) ≤ 4 * ((p - 3 : ℕ) : ℝ) := Real.real_sqrt_lt_nat_sqrt_succ.le.trans
    (by exact_mod_cast (by omega : Nat.sqrt n + 1 ≤ 4 * (p - 3)))
  have B := Real.log_le_log (by positivity) (by exact_mod_cast h5 : (n : ℝ) ≤ (p : ℝ) ^ 3)
  rw [Real.log_pow, Nat.cast_ofNat] at B
  rw [Nat.cast_pow, Real.log_pow]
  nlinarith [mul_le_mul_of_nonneg_right A (Real.log_natCast_nonneg n),
    mul_le_mul_of_nonneg_left B (Nat.cast_nonneg (p - 3))]
