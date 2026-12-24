import FormalConjectures.ErdosProblems.«554»
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

open SimpleGraph Finset Filter Topology

namespace E554

private def AdjR (R a b : ℤ) : Prop := a - b = 1 ∨ b - a = 1 ∨ a - b = R - 1 ∨ b - a = R - 1

private lemma adjR_comm {R a b : ℤ} : AdjR R a b ↔ AdjR R b a := by unfold AdjR; omega

private lemma no_odd_walk {m : ℕ} [NeZero m] (hm : Odd m) (hm3 : 3 ≤ m) {R : ℤ} (hR : (m : ℤ) < R)
    (g : Fin m → ℤ) (hg : ∀ j : Fin m, AdjR R (g j) (g (j + 1))) : False := by
  classical
  have hpas (j : Fin m) : ∃ u v : ℤ, 0 ≤ u ∧ u ≤ 1 ∧ g (j + 1) - g j = 2 * u - 1 + R * v := by
    rcases hg j with h | h | h | h
    · exact ⟨0, 0, by decide, by decide, by omega⟩
    · exact ⟨1, 0, by decide, by decide, by omega⟩
    · exact ⟨1, -1, by decide, by decide, by simp; omega⟩
    · exact ⟨0, 1, by decide, by decide, by simp; omega⟩
  choose u v hu0 hu1 huv using hpas
  have hsum := sum_congr (s₁ := (univ : Finset (Fin m))) rfl fun j _ => huv j
  have hsh : ∑ x : Fin m, g (x + 1) = ∑ x, g x := Equiv.sum_comp (Equiv.addRight (1 : Fin m)) g
  rw [sum_sub_distrib, hsh, sub_self, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at hsum
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  have hlo : 0 ≤ ∑ j, u j := sum_nonneg fun j _ => hu0 j
  have hhi : ∑ j, u j ≤ (m : ℤ) := by simpa using sum_le_sum (s := univ) fun j _ => hu1 j
  have hv : ∑ j, v j = 0 := by
    by_contra h; rcases lt_or_gt_of_ne h with hn | hp
    · have := mul_le_mul_of_nonneg_left (show ∑ j, v j ≤ -1 by omega) (show 0 ≤ R by omega); linarith
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ ∑ j, v j by omega) (show 0 ≤ R by omega); linarith
  rw [hv, mul_zero, add_zero] at hsum; obtain ⟨k, hk⟩ := hm; omega

private def IsRRC {ι W : Type*} (R : ι → ℤ) (o : W) (lev : W → ι → ℤ) : Prop :=
  lev o = 0 ∧ (∀ w, w ≠ o → ∀ i, 1 ≤ lev w i ∧ lev w i + 1 ≤ R i) ∧ ∀ w w', w ≠ w' → ∃ i, AdjR (R i) (lev w i) (lev w' i)

private def baseLev (v : Fin 5) (i : Fin 2) : ℤ := if i = 0 then (v.1 : ℤ) else ((3 * v.1 % 5 : ℕ) : ℤ)
private def bit (b : Bool) : ℤ := if b then 1 else 0
private def roundR {ι : Type*} (R : ι → ℤ) : ι ⊕ ι → ℤ := Sum.elim (fun i => R i + 2) (fun i => 2 * R i - 1)
private def roundLev {ι W : Type*} (o : W) (lev : W → ι → ℤ) : Option ({w // w ≠ o} × (ι → Bool)) → ι ⊕ ι → ℤ
  | none => 0
  | some (w, σ) => Sum.elim (fun i => lev w.1 i + 2 * bit (σ i)) (fun i => 2 * lev w.1 i - bit (σ i))

private lemma exists_rrc (s : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (W : Type) (_ : Fintype W)
    (R : ι → ℤ) (o : W) (lev : W → ι → ℤ), IsRRC R o lev ∧ (∀ i, 5 + 2 * (s : ℤ) ≤ R i) ∧
      0 < Fintype.card ι ∧ 2 ^ Fintype.card ι < Fintype.card W := by
  induction s with
  | zero => exact ⟨Fin 2, inferInstance, Fin 5, inferInstance, fun _ => 5, 0, baseLev, by unfold IsRRC AdjR baseLev; decide, fun _ => by norm_num, by simp, by simp⟩
  | succ s ih =>
    obtain ⟨ι, _, W, _, R, o, lev, ⟨h0, hb, ha⟩, hR, hpos, hcard⟩ := ih
    classical
    refine ⟨ι ⊕ ι, inferInstance, Option ({w // w ≠ o} × (ι → Bool)), inferInstance, roundR R, none, roundLev o lev, ⟨rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rintro (_ | ⟨w, σ⟩) hne (i | i)
      · exact absurd rfl hne
      · exact absurd rfl hne
      · have := hb w.1 w.2 i; cases hσ : σ i <;> simp [roundLev, roundR, bit, hσ] <;> omega
      · have := hb w.1 w.2 i; cases hσ : σ i <;> simp [roundLev, roundR, bit, hσ] <;> omega
    · have key0 (w : {w // w ≠ o}) (σ : ι → Bool) : ∃ p, AdjR (roundR R p) 0 (roundLev o lev (some (w, σ)) p) := by
        obtain ⟨i, hi⟩ := ha o w.1 w.2.symm; rw [h0] at hi; have := hb w.1 w.2 i; simp only [Pi.zero_apply, AdjR] at hi
        have h1 : lev w.1 i = 1 ∨ lev w.1 i = R i - 1 := by omega
        cases hσ : σ i <;> rcases h1 with h1 | h1 <;>
          first | exact ⟨Sum.inl i, by simp [roundLev, roundR, bit, hσ, AdjR]; omega⟩
                | exact ⟨Sum.inr i, by simp [roundLev, roundR, bit, hσ, AdjR]; omega⟩
      rintro (_ | ⟨w, σ⟩) (_ | ⟨w', σ'⟩) hne
      · exact absurd rfl hne
      · exact key0 w' σ'
      · obtain ⟨p, hp⟩ := key0 w σ; exact ⟨p, adjR_comm.mp hp⟩
      · by_cases hw : w = w'
        · subst hw; obtain ⟨i, hi⟩ := Function.ne_iff.mp (show σ ≠ σ' from fun h => hne (by rw [h]))
          refine ⟨Sum.inr i, ?_⟩; cases hs : σ i <;> cases hs' : σ' i <;> simp_all [roundLev, roundR, bit, AdjR]
        · obtain ⟨i, hi⟩ := ha w.1 w'.1 fun h => hw (Subtype.ext h)
          have := hb w.1 w.2 i; have := hb w'.1 w'.2 i; simp only [AdjR] at hi
          have hd : lev w.1 i - lev w'.1 i = 1 ∨ lev w'.1 i - lev w.1 i = 1 := by omega
          rcases hd with hd | hd <;> cases hs : σ i <;> cases hs' : σ' i <;>
            first | exact ⟨Sum.inl i, by simp [roundLev, roundR, bit, hs, hs', AdjR]; omega⟩
                  | exact ⟨Sum.inr i, by simp [roundLev, roundR, bit, hs, hs', AdjR]; omega⟩
    · rintro (i | i) <;> simp only [roundR, Sum.elim_inl, Sum.elim_inr] <;> have := hR i <;> push_cast <;> omega
    · rw [Fintype.card_sum]; omega
    · simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_unique, Fintype.card_sum]
      calc 2 ^ (Fintype.card ι + Fintype.card ι) = 2 ^ Fintype.card ι * 2 ^ Fintype.card ι := pow_add ..
        _ ≤ (Fintype.card W - 1) * 2 ^ Fintype.card ι := Nat.mul_le_mul_right _ (by omega)
        _ < _ := Nat.lt_succ_self _

private lemma power_bad {ι W : Type*} [Nonempty ι] [Fintype W] [DecidableEq W] (R : ι → ℤ) (lev : W → ι → ℤ)
    (hadj : ∀ w w', w ≠ w' → ∃ i, AdjR (R i) (lev w i) (lev w' i)) {n : ℕ} (hn : 1 ≤ n)
    (hR : ∀ i, (2 * n + 1 : ℤ) < R i) (t : ℕ) :
    ∃ C : TopEdgeLabeling (Fin (2 * n) × (Fin t → W)) (Option (Fin t × ι)),
      ∀ c, ¬(cycleGraph (2 * n + 1)).IsContained (C.labelGraph c) := by
  classical
  let diffs (x y : Fin t → W) := univ.filter fun j => x j ≠ y j
  let bCol (x y : W) := Classical.epsilon fun i => AdjR (R i) (lev x i) (lev y i)
  let pCol (x y : Fin t → W) : Option (Fin t × ι) := if h : (diffs x y).Nonempty then some ((diffs x y).min' h, bCol (x ((diffs x y).min' h)) (y ((diffs x y).min' h))) else none
  have pcomm (x y : Fin t → W) : pCol y x = pCol x y := by
    have hd : diffs y x = diffs x y := by ext j; simp [diffs, ne_comm]
    dsimp only [pCol]; rw [hd]; split_ifs with h
    · congr 2; dsimp only [bCol]; congr 1; funext i; exact propext adjR_comm
    · rfl
  let C : TopEdgeLabeling (Fin (2 * n) × (Fin t → W)) (Option (Fin t × ι)) :=
    EdgeLabeling.mk (fun p q _ => pCol p.2 q.2) fun p q _ => pcomm p.2 q.2
  refine ⟨C, fun c ⟨f⟩ => ?_⟩
  have hcol {v w : Fin (2 * n + 1)} (hvw : (cycleGraph (2 * n + 1)).Adj v w) : pCol (f v).2 (f w).2 = c := by
    obtain ⟨_, hh⟩ := (TopEdgeLabeling.labelGraph_adj ..).mp (f.toHom.map_adj hvw); simpa [C, EdgeLabeling.get_mk] using hh
  rcases c with _ | ⟨j, i⟩
  · have hsame (v w : Fin (2 * n + 1)) : (f v).2 = (f w).2 := by
      obtain ⟨p⟩ := cycleGraph_preconnected v w
      induction p with
      | nil => rfl
      | cons hvw _ ih =>
        refine Eq.trans ?_ ih
        have h1 := hcol hvw; dsimp only [pCol] at h1; split_ifs at h1 with hd
        funext k; by_contra hk; exact hd ⟨k, by simp [diffs, hk]⟩
    have := Fintype.card_le_of_injective (fun v => (f v).1) fun v w heq => f.injective (Prod.ext heq (hsame v w))
    simp at this
  · refine no_odd_walk (m := 2 * n + 1) ⟨n, rfl⟩ (by omega) (by push_cast; exact hR i) (fun v => lev ((f v).2 j) i) fun v => ?_
    have hstep : (cycleGraph (2 * n + 1)).Adj v (v + 1) := by
      obtain ⟨n', hn'⟩ : ∃ n', 2 * n + 1 = n' + 2 := ⟨2 * n - 1, by omega⟩
      rw [cycleGraph_adj']; right; rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have h1 := hcol hstep; dsimp only [pCol] at h1; split_ifs at h1 with hd
    simp only [Option.some.injEq, Prod.mk.injEq] at h1; obtain ⟨hj, hi⟩ := h1
    have hne : (f v).2 ((diffs (f v).2 (f (v + 1)).2).min' hd) ≠ (f (v + 1)).2 ((diffs (f v).2 (f (v + 1)).2).min' hd) := by
      simpa [diffs] using min'_mem _ hd
    have := Classical.epsilon_spec (hadj _ _ hne)
    change AdjR (R (bCol _ _)) (lev _ (bCol _ _)) (lev _ (bCol _ _)) at this
    rwa [hi, hj] at this

private lemma cycle_ramsey_ne (t k : ℕ) :
    {N : ℕ | ∀ C : TopEdgeLabeling (Fin N) (Fin (k + 1)), ∃ i, (cycleGraph t).IsContained (C.labelGraph i)}.Nonempty := by
  classical
  have fmc (k : ℕ) : ∃ N, ∀ {m} (c : Finset (Fin m) → Fin (k + 1)) (V : Finset (Fin m)), N ≤ V.card →
      ∃ i, ∃ S ⊆ V, S.card = t ∧ ∀ e ⊆ S, e.card = 2 → c e = i := by
    induction k with
    | zero =>
      refine ⟨t, fun c V hV => let ⟨S, hSV, hS⟩ := exists_subset_card_eq hV; ⟨0, S, hSV, hS, fun e _ _ => Fin.ext (by have := (c e).isLt; omega)⟩⟩
    | succ k ih =>
      obtain ⟨N, hN⟩ := ih; refine ⟨(N + t).choose N, fun c V hV => ?_⟩
      rcases Combinatorics.Diagonal.hasRamseyProperty_choose N t (fun e => decide ((c e).1 = k + 1)) V hV with ⟨U, hUV, hU, hu⟩ | ⟨S, hSV, hS, hs⟩
      · obtain ⟨i, S, hSU, hS, hs⟩ := hN (fun e => if h : (c e).1 < k + 1 then ⟨(c e).1, h⟩ else 0) U hU.ge
        refine ⟨i.castSucc, S, hSU.trans hUV, hS, fun e he hc => Fin.ext ?_⟩
        have h1 : (c e).1 ≠ k + 1 := of_decide_eq_false (hu e (he.trans hSU) hc)
        have h2 : (c e).1 < k + 1 := by have := (c e).isLt; omega
        simpa only [dif_pos h2, Fin.val_castSucc] using congrArg Fin.val (hs e he hc)
      · exact ⟨Fin.last (k + 1), S, hSV, hS, fun e he hc => Fin.ext (of_decide_eq_true (hs e he hc))⟩
  obtain ⟨N, hN⟩ := fmc k; refine ⟨N, fun C => ?_⟩
  let ec (s : Finset (Fin N)) : Fin (k + 1) := if hs : s.Nonempty then if h : s.min' hs ≠ s.max' hs then C.get (s.min' hs) (s.max' hs) h else 0 else 0
  obtain ⟨i, S, _, hS, hs⟩ := hN ec univ (by simp)
  let f : Fin t ≃ S := Fintype.equivOfCardEq (by simpa using hS.symm)
  refine ⟨i, isContained_iff_exists_le_comap.mpr ⟨f.toEmbedding.trans (.subtype _), fun v w hvw => ?_⟩⟩
  rw [comap_adj, TopEdgeLabeling.labelGraph_adj]
  have hne : (f v).1 ≠ (f w).1 := fun h => hvw.ne (f.injective (Subtype.ext h))
  refine ⟨hne, ?_⟩
  have hep : ec {(f v).1, (f w).1} = C.get (f v).1 (f w).1 hne := by
    dsimp only [ec]; rw [dif_pos (insert_nonempty ..)]
    by_cases hle : (f v).1 ≤ (f w).1
    · simp [min_eq_left hle, max_eq_right hle, hne]
    · have hyx := le_of_not_ge hle
      simpa [min'_pair, max'_pair, min_eq_right hyx, max_eq_left hyx, hne.symm] using EdgeLabeling.get_comm (C := C) (f v).1 (f w).1 hne.symm
  show C.get (f v).1 (f w).1 hne = i
  rw [← hep]; exact hs _ (insert_subset (f v).2 (singleton_subset_iff.mpr (f w).2)) (card_pair hne)

end E554

open E554 in
theorem OMA.solution : type_of% @Erdos554.erdos_554.variants.day_johnson := by
  intro n hn; classical
  obtain ⟨ι, _, W, _, R, o, lev, hrrc, hR, hι, hW⟩ := exists_rrc n
  haveI : Nonempty ι := Fintype.card_pos_iff.mp hι
  let r := Fintype.card ι; let N0 := Fintype.card W
  have hN : (2 : ℝ) ^ r < (N0 : ℝ) := by exact_mod_cast hW
  have hlim : Tendsto (fun x : ℝ => x ^ r) (𝓝[>] 2) (𝓝 ((2 : ℝ) ^ r)) := ((continuous_id.pow r).tendsto 2).mono_left nhdsWithin_le_nhds
  obtain ⟨β, hβ, hβN⟩ := (Filter.Eventually.and (show ∀ᶠ x : ℝ in 𝓝[>] 2, 2 < x from self_mem_nhdsWithin) (hlim.eventually_lt_const hN)).exists
  refine ⟨β - 2, sub_pos.mpr hβ, ?_⟩
  let B := β ^ r; have hB : 0 < B := pow_pos (by linarith) r
  let α := (N0 : ℝ) / B; have hα : 1 < α := (one_lt_div hB).mpr hβN
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt B hα
  filter_upwards [eventually_ge_atTop (T * r + 1), eventually_ge_atTop 1] with k hk hk1
  let t := (k - 1) / r
  have hpow : (2 + (β - 2)) ^ (k - 1) ≤ (N0 : ℝ) ^ t := by
    rw [show 2 + (β - 2) = β by ring]
    have ht : T ≤ t := (Nat.le_div_iff_mul_le hι).mpr (by dsimp only [r] at hk; omega)
    calc β ^ (k - 1) ≤ β ^ (r * (t + 1)) := pow_le_pow_right₀ (by linarith) (Nat.lt_mul_div_succ (k - 1) hι).le
      _ = B ^ t * B := by rw [pow_mul, pow_succ]
      _ ≤ B ^ t * α ^ t := mul_le_mul_of_nonneg_left (hT.le.trans (pow_le_pow_right₀ hα.le ht)) (pow_nonneg hB.le _)
      _ = (N0 : ℝ) ^ t := by rw [← mul_pow]; dsimp only [α]; field_simp [hB.ne']
  obtain ⟨C, hC⟩ := power_bad R lev hrrc.2.2 hn (fun i => by have := hR i; omega) t
  have hK : Fintype.card (Option (Fin t × ι)) ≤ k := by rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; have := Nat.div_mul_le_self (k - 1) r; dsimp only [t, r] at this ⊢; omega
  have hV : Fintype.card (Fin (2 * n) × (Fin t → W)) = 2 * n * N0 ^ t := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]
  have hlt : 2 * n * N0 ^ t < multicolourGraphRamsey k (cycleGraph (2 * n + 1)) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    unfold multicolourGraphRamsey; by_contra! hle
    obtain ⟨e⟩ : Nonempty (Fin _ ↪ Fin (2 * n) × (Fin t → W)) := Function.Embedding.nonempty_of_card_le (by simpa [hV] using hle)
    obtain ⟨φ⟩ : Nonempty (Option (Fin t × ι) ↪ Fin (k' + 1)) := Function.Embedding.nonempty_of_card_le (by simpa using hK)
    obtain ⟨c, ⟨f⟩⟩ := Nat.sInf_mem (cycle_ramsey_ne (2 * n + 1) k') ((C.pullback e).compRight φ)
    have hget {v w : Fin (2 * n + 1)} (hvw : (cycleGraph (2 * n + 1)).Adj v w) :
        ∃ h : e (f v) ≠ e (f w), φ (C.get (e (f v)) (e (f w)) h) = c := by
      obtain ⟨h, hh⟩ := (TopEdgeLabeling.labelGraph_adj ..).mp (f.toHom.map_adj hvw)
      simp only [EdgeLabeling.compRight_get] at hh; exact ⟨e.injective.ne h, hh⟩
    obtain ⟨m', hm'⟩ : ∃ m', 2 * n + 1 = m' + 2 := ⟨2 * n - 1, by omega⟩
    have h01 : (cycleGraph (2 * n + 1)).Adj 0 1 := by rw [cycleGraph_adj']; right; rw [sub_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    obtain ⟨h0, hc0⟩ := hget h01
    refine hC (C.get (e (f 0)) (e (f 1)) h0) ⟨⟨⟨fun v => e (f v), fun {v w} hvw => ?_⟩, e.injective.comp f.injective⟩⟩
    obtain ⟨h, hh⟩ := hget hvw; rw [TopEdgeLabeling.labelGraph_adj]; exact ⟨h, φ.injective (hh.trans hc0.symm)⟩
  calc (2 * n : ℝ) * (2 + (β - 2)) ^ (k - 1) ≤ 2 * n * (N0 : ℝ) ^ t := by gcongr
    _ < (multicolourGraphRamsey k (cycleGraph (2 * n + 1)) : ℝ) := by exact_mod_cast hlt
