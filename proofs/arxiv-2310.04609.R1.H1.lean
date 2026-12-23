import OMAReductions.R_arxiv_2310_04609_R1
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Proof of `OMA.R_arxiv_2310_04609_R1.H1`: single-particle spectral-gap mixing

For any `d`-regular graph `G` on `Fin n` (`3 ≤ d`, `2 ≤ n`) with vertex-Dirichlet spectral gap
`γ > 0`, the single-particle (`k = 1`) Kawasaki chain mixes to total variation `≤ exp (-1)`
within `⌈(2 / γ) * n * log n⌉₊` steps for every inverse temperature `β : ℝ`.

Key steps:
1. On `State n 1 ≃ Fin n`, `d`-regularity makes the Gibbs energy constant across all states,
   so `gibbs G β` is the uniform distribution `1 / n` for every `β : ℝ`.
2. Consequently every Metropolis acceptance ratio is `1`, and `transition G β` conjugates to
   the symmetric doubly-stochastic vertex matrix
   `P u v = (1 - 1 / n) δ_{u, v} + (1 / (n d)) 1_{G.Adj u v}`.
3. Its quadratic form satisfies
   `⟨f, P f⟩ = ‖f‖₂² - (1 / (2 n d)) ∑_{e ∈ directedEdges G} (f e.1 - f e.2)²`,
   which is positive semidefinite for `n ≥ 2` and bounded by `(1 - γ / n) ‖f‖₂²` on `1^⊥`.
4. By the PSD Cauchy–Schwarz inequality applied to `(f, P f)`, `‖P f‖₂² ≤ (1 - γ / n)² ‖f‖₂²`
   on `1^⊥`, giving `‖P^r (e_s - π)‖₂² ≤ (1 - γ / n)^{2 r}` and hence
   `TV² ≤ (n / 4) (1 - γ / n)^{2 r} ≤ (n / 4) exp (-4 log n) = 1 / (4 n³) ≤ exp (-2)`.

-- Credit: @dynamicwebpaige
-/

namespace OMA.Proof_arxiv_2310_04609_R1_H1

open OMA.S_arxiv_2310_04609 OMA.R_arxiv_2310_04609_R1
open scoped BigOperators Classical

private def singleState {n : ℕ} (v : Fin n) : State n 1 :=
  ⟨{v}, Finset.card_singleton v⟩

private lemma singleState_injective {n : ℕ} : Function.Injective (@singleState n) := by
  intro u v h
  have hval : ({u} : Finset (Fin n)) = {v} := congrArg Subtype.val h
  exact Finset.singleton_injective hval

private lemma singleState_surjective {n : ℕ} : Function.Surjective (@singleState n) := by
  intro s
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp s.2
  exact ⟨v, Subtype.ext hv.symm⟩

private noncomputable def singleEquiv (n : ℕ) : Fin n ≃ State n 1 :=
  Equiv.ofBijective singleState ⟨singleState_injective, singleState_surjective⟩

private lemma singleEquiv_apply {n : ℕ} (v : Fin n) : singleEquiv n v = singleState v := rfl

private lemma adj_ne_of_mem_directedEdges {n : ℕ} {G : SimpleGraph (Fin n)}
    {e : Fin n × Fin n} (he : e ∈ directedEdges G) : e.1 ≠ e.2 := by
  have hadj : G.Adj e.1 e.2 := (Finset.mem_filter.mp he).2
  exact G.ne_of_adj hadj

private lemma card_directedEdges_fst_eq {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ regularGraphs n d) (v : Fin n) :
    ((directedEdges G).filter fun e => e.1 = v).card = d := by
  have hdeg := mem_regularGraphs_iff.mp hG v
  have hcard :
      ((directedEdges G).filter fun e => e.1 = v).card =
        ((Finset.univ : Finset (Fin n)).filter (G.Adj v)).card := by
    rw [Finset.card_eq_sum_ones, directedEdges, Finset.filter_filter, Finset.sum_filter,
      Fintype.sum_prod_type]
    have hsum :
        (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j ∧ i = v then (1 : ℕ) else 0) =
        ∑ j : Fin n, if G.Adj v j then (1 : ℕ) else 0 := by
      rw [Finset.sum_eq_single v]
      · refine Finset.sum_congr rfl fun j _ => by simp
      · intro i _ hiv
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hiv]
      · intro hv; exact False.elim (hv (Finset.mem_univ v))
    rw [hsum, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hcard, hdeg]

private lemma card_directedEdges_snd_eq {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ regularGraphs n d) (v : Fin n) :
    ((directedEdges G).filter fun e => e.2 = v).card = d := by
  have hdeg := mem_regularGraphs_iff.mp hG v
  have hcard :
      ((directedEdges G).filter fun e => e.2 = v).card =
        ((Finset.univ : Finset (Fin n)).filter (G.Adj v)).card := by
    rw [Finset.card_eq_sum_ones, directedEdges, Finset.filter_filter, Finset.sum_filter,
      Fintype.sum_prod_type, Finset.sum_comm]
    have hsum :
        (∑ j : Fin n, ∑ i : Fin n, if G.Adj i j ∧ j = v then (1 : ℕ) else 0) =
        ∑ i : Fin n, if G.Adj v i then (1 : ℕ) else 0 := by
      rw [Finset.sum_eq_single v]
      · refine Finset.sum_congr rfl fun i _ => by simp [G.adj_comm]
      · intro j _ hjv
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [hjv]
      · intro hv; exact False.elim (hv (Finset.mem_univ v))
    rw [hsum, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [hcard, hdeg]

private lemma spin_singleState_mul {n : ℕ} {G : SimpleGraph (Fin n)}
    {e : Fin n × Fin n} (he : e ∈ directedEdges G) (v : Fin n) :
    spin (singleState v) e.1 * spin (singleState v) e.2 =
      1 - (if e.1 = v then (2 : ℝ) else 0) - (if e.2 = v then (2 : ℝ) else 0) := by
  have hne : e.1 ≠ e.2 := adj_ne_of_mem_directedEdges he
  unfold spin singleState
  simp only [Finset.mem_singleton]
  by_cases h1 : e.1 = v <;> by_cases h2 : e.2 = v
  · exact False.elim (hne (h1.trans h2.symm))
  · simp [h1, h2]; norm_num
  · simp [h1, h2]; norm_num
  · simp [h1, h2]

private lemma sum_spin_singleState {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ regularGraphs n d) (v : Fin n) :
    ∑ e ∈ directedEdges G, spin (singleState v) e.1 * spin (singleState v) e.2 =
      ((n * d : ℕ) : ℝ) - 4 * (d : ℝ) := by
  have hrew :
      ∑ e ∈ directedEdges G, spin (singleState v) e.1 * spin (singleState v) e.2 =
      ∑ e ∈ directedEdges G,
        ((1 : ℝ) - (if e.1 = v then (2 : ℝ) else 0) - (if e.2 = v then (2 : ℝ) else 0)) :=
    Finset.sum_congr rfl fun e he => spin_singleState_mul he v
  rw [hrew, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ _e ∈ directedEdges G, (1 : ℝ)) = ((n * d : ℕ) : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_directedEdges_of_mem_regularGraphs hG]
  have h2 : (∑ e ∈ directedEdges G, if e.1 = v then (2 : ℝ) else 0) = 2 * (d : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_directedEdges_fst_eq hG v]
    ring
  have h3 : (∑ e ∈ directedEdges G, if e.2 = v then (2 : ℝ) else 0) = 2 * (d : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_directedEdges_snd_eq hG v]
    ring
  rw [h1, h2, h3]
  ring

private lemma gibbsWeight_state_one_const {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ regularGraphs n d) (β : ℝ) (s t : State n 1) :
    gibbsWeight G β s = gibbsWeight G β t := by
  obtain ⟨u, rfl⟩ := singleState_surjective s
  obtain ⟨v, rfl⟩ := singleState_surjective t
  unfold gibbsWeight
  rw [sum_spin_singleState hG u, sum_spin_singleState hG v]

private lemma gibbs_state_one {n d : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Fin n)}
    (hG : G ∈ regularGraphs n d) (β : ℝ) (s : State n 1) :
    gibbs G β s = 1 / (n : ℝ) := by
  unfold gibbs
  have hsum :
      ∑ z : State n 1, gibbsWeight G β z = (n : ℝ) * gibbsWeight G β s := by
    calc
      ∑ z : State n 1, gibbsWeight G β z
          = ∑ _z : State n 1, gibbsWeight G β s :=
            Finset.sum_congr rfl fun z _ => gibbsWeight_state_one_const hG β z s
      _ = (Fintype.card (State n 1) : ℝ) * gibbsWeight G β s := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (n : ℝ) * gibbsWeight G β s := by
            rw [Fintype.card_congr (singleEquiv n).symm, Fintype.card_fin]
  rw [hsum]
  have hw : gibbsWeight G β s ≠ 0 := (gibbsWeight_pos G β s).ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp [hw, hn0]

private noncomputable def vertTransition {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun u v =>
    (if u = v then 1 - 1 / (n : ℝ) else 0) +
    (if G.Adj u v then 1 / ((n : ℝ) * (d : ℝ)) else 0)

private lemma exchange_singleState {n : ℕ} (u i j : Fin n) :
    exchange (singleState u) i j = singleState (Equiv.swap i j u) := by
  apply Subtype.ext
  simp [exchange, singleState]

private lemma transition_singleState {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {G : SimpleGraph (Fin n)} (hG : G ∈ regularGraphs n d) (β : ℝ) (u v : Fin n) :
    transition G β (singleState u) (singleState v) = vertTransition d G u v := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hcardE : ((directedEdges G).card : ℝ) = (n : ℝ) * (d : ℝ) := by
    rw [card_directedEdges_of_mem_regularGraphs hG]
    push_cast
    rfl
  have hsimp :
      transition G β (singleState u) (singleState v) =
        (if u = v then (1 : ℝ) / 2 else 0) +
        (∑ e ∈ directedEdges G,
          if Equiv.swap e.1 e.2 u = v then (1 : ℝ) else 0) /
          (2 * ((n : ℝ) * (d : ℝ))) := by
    unfold transition
    rw [hcardE, if_congr singleState_injective.eq_iff rfl rfl]
    congr 2
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only
    have hrat :
        gibbsWeight G β (exchange (singleState u) e.1 e.2) /
          gibbsWeight G β (singleState u) = 1 := by
      rw [gibbsWeight_state_one_const hG β _ (singleState u)]
      exact div_self (gibbsWeight_pos G β _).ne'
    rw [hrat, min_self, sub_self, ite_self, add_zero, exchange_singleState]
    exact if_congr singleState_injective.eq_iff rfl rfl
  rw [hsimp]
  unfold vertTransition
  by_cases huv : u = v
  · subst huv
    have hnotadj : ¬ G.Adj u u := G.loopless.irrefl u
    simp only [↓reduceIte, hnotadj, add_zero]
    have hcount :
        (∑ e ∈ directedEdges G, if Equiv.swap e.1 e.2 u = u then (1 : ℝ) else 0) =
          (n : ℝ) * (d : ℝ) - 2 * (d : ℝ) := by
      have hterm : ∀ e ∈ directedEdges G,
          (if Equiv.swap e.1 e.2 u = u then (1 : ℝ) else 0) =
            1 - (if e.1 = u then (1 : ℝ) else 0) - (if e.2 = u then (1 : ℝ) else 0) := by
        intro e he
        have hne : e.1 ≠ e.2 := adj_ne_of_mem_directedEdges he
        by_cases h1 : e.1 = u
        · have h2 : e.2 ≠ u := fun h => hne (h1.trans h.symm)
          simp [h1, h2]
        · by_cases h2 : e.2 = u
          · simp [h1, h2]
          · have hsw : Equiv.swap e.1 e.2 u = u :=
              Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm h2)
            simp [h1, h2, hsw]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have h1 : (∑ _e ∈ directedEdges G, (1 : ℝ)) = (n : ℝ) * (d : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcardE]
      have h2 : (∑ e ∈ directedEdges G, if e.1 = u then (1 : ℝ) else 0) = (d : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          card_directedEdges_fst_eq hG u]
      have h3 : (∑ e ∈ directedEdges G, if e.2 = u then (1 : ℝ) else 0) = (d : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          card_directedEdges_snd_eq hG u]
      rw [h1, h2, h3]
      ring
    rw [hcount]
    field_simp [hn0, hd0]
    ring
  · simp only [huv, ↓reduceIte, zero_add]
    have hiff : ∀ e ∈ directedEdges G,
        Equiv.swap e.1 e.2 u = v ↔ e = (u, v) ∨ e = (v, u) := by
      intro e _
      constructor
      · intro h
        by_cases h1 : e.1 = u
        · have h2 : e.2 = v := by
            rw [h1, Equiv.swap_apply_left] at h
            exact h
          left; exact Prod.ext h1 h2
        · by_cases h2 : e.2 = u
          · have h1' : e.1 = v := by
              rw [h2, Equiv.swap_apply_right] at h
              exact h
            right; exact Prod.ext h1' h2
          · rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm h2)] at h
            exact False.elim (huv h)
      · rintro (rfl | rfl)
        · exact Equiv.swap_apply_left u v
        · exact Equiv.swap_apply_right v u
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte]
      have hmem1 : (u, v) ∈ directedEdges G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
      have hmem2 : (v, u) ∈ directedEdges G :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩
      have hne_pair : (u, v) ≠ (v, u) := fun h => huv (congrArg Prod.fst h)
      have hfilter :
          (directedEdges G).filter (fun e => Equiv.swap e.1 e.2 u = v) = {(u, v), (v, u)} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨he, hsw⟩
          exact (hiff e he).mp hsw
        · rintro (rfl | rfl)
          · exact ⟨hmem1, Equiv.swap_apply_left u v⟩
          · exact ⟨hmem2, Equiv.swap_apply_right v u⟩
      have hsum :
          (∑ e ∈ directedEdges G, if Equiv.swap e.1 e.2 u = v then (1 : ℝ) else 0) = 2 := by
        rw [← Finset.sum_filter, hfilter, Finset.sum_pair hne_pair]
        norm_num
      rw [hsum]
      field_simp [hn0, hd0]
    · simp only [hadj, ↓reduceIte]
      have hsum :
          (∑ e ∈ directedEdges G, if Equiv.swap e.1 e.2 u = v then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        have hnot : Equiv.swap e.1 e.2 u ≠ v := by
          intro hsw
          rcases (hiff e he).mp hsw with rfl | rfl
          · exact hadj (Finset.mem_filter.mp he).2
          · exact hadj ((Finset.mem_filter.mp he).2).symm
        simp [hnot]
      rw [hsum, zero_div]

private lemma transition_pow_singleState {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {G : SimpleGraph (Fin n)} (hG : G ∈ regularGraphs n d) (β : ℝ) (r : ℕ) (u v : Fin n) :
    ((transition G β : Matrix (State n 1) (State n 1) ℝ) ^ r) (singleState u) (singleState v) =
      (vertTransition d G ^ r) u v := by
  induction r generalizing u v with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    exact if_congr singleState_injective.eq_iff rfl rfl
  | succ r ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    symm
    refine Fintype.sum_equiv (singleEquiv n) _ _ fun w => ?_
    rw [singleEquiv_apply, ih u w, transition_singleState hn hd hG β w v]

private lemma vertTransition_symm {n d : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    vertTransition d G u v = vertTransition d G v u := by
  unfold vertTransition
  rw [if_congr eq_comm rfl rfl, if_congr (G.adj_comm u v) rfl rfl]

private lemma vertTransition_pow_symm {n d : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) (u v : Fin n) :
    (vertTransition d G ^ r) u v = (vertTransition d G ^ r) v u := by
  have ht : (vertTransition d G).transpose = vertTransition d G := by
    ext i j
    exact vertTransition_symm G j i
  have htr : (vertTransition d G ^ r).transpose = vertTransition d G ^ r := by
    rw [Matrix.transpose_pow, ht]
  exact congrFun (congrFun htr v) u

private lemma sum_vertTransition {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {G : SimpleGraph (Fin n)} (hG : G ∈ regularGraphs n d) (u : Fin n) :
    ∑ v : Fin n, vertTransition d G u v = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  unfold vertTransition
  rw [Finset.sum_add_distrib]
  have h1 : (∑ v : Fin n, if u = v then 1 - 1 / (n : ℝ) else 0) = 1 - 1 / (n : ℝ) := by
    simp
  have h2 :
      (∑ v : Fin n, if G.Adj u v then 1 / ((n : ℝ) * (d : ℝ)) else 0) = 1 / (n : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mem_regularGraphs_iff.mp hG u]
    field_simp [hn0, hd0]
  rw [h1, h2]
  ring

private lemma sum_vertTransition_pow {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {G : SimpleGraph (Fin n)} (hG : G ∈ regularGraphs n d) (r : ℕ) (u : Fin n) :
    ∑ v : Fin n, (vertTransition d G ^ r) u v = 1 := by
  induction r generalizing u with
  | zero => simp [Matrix.one_apply]
  | succ r ih =>
    simp_rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    trans ∑ w : Fin n, (vertTransition d G ^ r) u w * ∑ v : Fin n, vertTransition d G w v
    · refine Finset.sum_congr rfl fun w _ => by rw [← Finset.mul_sum]
    · simp_rw [sum_vertTransition hn hd hG, mul_one]
      exact ih u

private lemma sum_directedEdges_fst_sq {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ regularGraphs n d) (f : Fin n → ℝ) :
    ∑ e ∈ directedEdges G, f e.1 ^ 2 = (d : ℝ) * ∑ u : Fin n, f u ^ 2 := by
  rw [directedEdges, Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mem_regularGraphs_iff.mp hG u]

private lemma sum_directedEdges_snd_sq {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ regularGraphs n d) (f : Fin n → ℝ) :
    ∑ e ∈ directedEdges G, f e.2 ^ 2 = (d : ℝ) * ∑ u : Fin n, f u ^ 2 := by
  rw [directedEdges, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hrew :
      (∑ u : Fin n, if G.Adj u v then f v ^ 2 else 0) =
      ∑ u : Fin n, if G.Adj v u then f v ^ 2 else 0 :=
    Finset.sum_congr rfl fun u _ => if_congr (G.adj_comm u v) rfl rfl
  rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mem_regularGraphs_iff.mp hG v]

private lemma dirichlet_form_eq {n d : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G ∈ regularGraphs n d) (f : Fin n → ℝ) :
    ∑ e ∈ directedEdges G, (f e.1 - f e.2) ^ 2 =
      2 * (d : ℝ) * (∑ u : Fin n, f u ^ 2) - 2 * ∑ e ∈ directedEdges G, f e.1 * f e.2 := by
  have hexp :
      ∑ e ∈ directedEdges G, (f e.1 - f e.2) ^ 2 =
      ∑ e ∈ directedEdges G, (f e.1 ^ 2 + f e.2 ^ 2 - 2 * (f e.1 * f e.2)) :=
    Finset.sum_congr rfl fun e _ => by ring
  rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_directedEdges_fst_sq hG f, sum_directedEdges_snd_sq hG f]
  ring

private lemma quad_form_vertTransition {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {G : SimpleGraph (Fin n)} (hG : G ∈ regularGraphs n d) (f : Fin n → ℝ) :
    ∑ u : Fin n, f u * ((vertTransition d G).mulVec f u) =
      (∑ u : Fin n, f u ^ 2) -
        (1 / (2 * (n : ℝ) * (d : ℝ))) * ∑ e ∈ directedEdges G, (f e.1 - f e.2) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hmul :
      ∑ u : Fin n, f u * ((vertTransition d G).mulVec f u) =
        (1 - 1 / (n : ℝ)) * (∑ u : Fin n, f u ^ 2) +
          (1 / ((n : ℝ) * (d : ℝ))) * ∑ e ∈ directedEdges G, f e.1 * f e.2 := by
    have hstep :
        ∀ u : Fin n,
          f u * ((vertTransition d G).mulVec f u) =
            (1 - 1 / (n : ℝ)) * f u ^ 2 +
              (1 / ((n : ℝ) * (d : ℝ))) * ∑ v : Fin n, if G.Adj u v then f u * f v else 0 := by
      intro u
      simp only [Matrix.mulVec, dotProduct, vertTransition]
      have h1 :
          ∑ v : Fin n,
            ((if u = v then 1 - 1 / (n : ℝ) else 0) +
              (if G.Adj u v then 1 / ((n : ℝ) * (d : ℝ)) else 0)) * f v =
          (1 - 1 / (n : ℝ)) * f u +
            (1 / ((n : ℝ) * (d : ℝ))) * ∑ v : Fin n, if G.Adj u v then f v else 0 := by
        simp_rw [add_mul]
        rw [Finset.sum_add_distrib]
        congr 1
        · simp [ite_mul]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hadj : G.Adj u v <;> simp [hadj]
      rw [h1, mul_add]
      congr 1
      · ring
      · rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hadj : G.Adj u v <;> simp [hadj]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    rw [directedEdges, Finset.sum_filter, Fintype.sum_prod_type]
  rw [hmul, dirichlet_form_eq hG f]
  field_simp [hn0, hd0]
  ring

private lemma quad_form_vertTransition_nonneg {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    {G : SimpleGraph (Fin n)} (hG : G ∈ regularGraphs n d) (f : Fin n → ℝ) :
    0 ≤ ∑ u : Fin n, f u * ((vertTransition d G).mulVec f u) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hdir_le :
      ∑ e ∈ directedEdges G, (f e.1 - f e.2) ^ 2 ≤ 4 * (d : ℝ) * ∑ u : Fin n, f u ^ 2 := by
    calc
      ∑ e ∈ directedEdges G, (f e.1 - f e.2) ^ 2
          ≤ ∑ e ∈ directedEdges G, (2 * f e.1 ^ 2 + 2 * f e.2 ^ 2) :=
            Finset.sum_le_sum fun e _ => by nlinarith [sq_nonneg (f e.1 + f e.2)]
      _ = 2 * (∑ e ∈ directedEdges G, f e.1 ^ 2) + 2 * (∑ e ∈ directedEdges G, f e.2 ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 4 * (d : ℝ) * ∑ u : Fin n, f u ^ 2 := by
            rw [sum_directedEdges_fst_sq hG f, sum_directedEdges_snd_sq hG f]
            ring
  rw [quad_form_vertTransition (by omega) hd hG f]
  have hdiv :
      (1 / (2 * (n : ℝ) * (d : ℝ))) * ∑ e ∈ directedEdges G, (f e.1 - f e.2) ^ 2 ≤
        (2 / (n : ℝ)) * ∑ u : Fin n, f u ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hdir_le
      (show (0 : ℝ) ≤ 1 / (2 * (n : ℝ) * (d : ℝ)) by positivity)
    have heq : (1 / (2 * (n : ℝ) * (d : ℝ))) * (4 * (d : ℝ) * ∑ u : Fin n, f u ^ 2) =
        (2 / (n : ℝ)) * ∑ u : Fin n, f u ^ 2 := by
      field_simp [hn_pos.ne', hd_pos.ne']
      ring
    linarith
  have h2n : 2 / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]
    exact_mod_cast hn
  have hsum_nn : 0 ≤ ∑ u : Fin n, f u ^ 2 := Finset.sum_nonneg fun u _ => sq_nonneg _
  have hle : (2 / (n : ℝ)) * ∑ u : Fin n, f u ^ 2 ≤ ∑ u : Fin n, f u ^ 2 := by
    nlinarith
  linarith

private lemma quad_form_vertTransition_le {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {G : SimpleGraph (Fin n)} (hG : G ∈ regularGraphs n d) {γ : ℝ}
    (hgap : ∀ f : Fin n → ℝ, ∑ v : Fin n, f v = 0 →
      2 * γ * (d : ℝ) * ∑ v : Fin n, f v ^ 2 ≤
        ∑ e ∈ directedEdges G, (f e.1 - f e.2) ^ 2)
    {f : Fin n → ℝ} (hf : ∑ v : Fin n, f v = 0) :
    ∑ u : Fin n, f u * ((vertTransition d G).mulVec f u) ≤
      (1 - γ / (n : ℝ)) * ∑ u : Fin n, f u ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [quad_form_vertTransition hn hd hG f]
  have h1 := mul_le_mul_of_nonneg_left (hgap f hf)
    (show (0 : ℝ) ≤ 1 / (2 * (n : ℝ) * (d : ℝ)) by positivity)
  have heq :
      (1 / (2 * (n : ℝ) * (d : ℝ))) * (2 * γ * (d : ℝ) * ∑ v : Fin n, f v ^ 2) =
        (γ / (n : ℝ)) * ∑ v : Fin n, f v ^ 2 := by
    field_simp [hn_pos.ne', hd_pos.ne']
  linarith

private lemma inner_mulVec_symm {n d : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ) :
    ∑ u : Fin n, x u * ((vertTransition d G).mulVec y u) =
      ∑ u : Fin n, ((vertTransition d G).mulVec x u) * y u := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  rw [vertTransition_symm G u v]
  ring

private lemma sum_mulVec_zero {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {G : SimpleGraph (Fin n)} (hG : G ∈ regularGraphs n d)
    {f : Fin n → ℝ} (hf : ∑ u : Fin n, f u = 0) :
    ∑ u : Fin n, (vertTransition d G).mulVec f u = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  trans ∑ v : Fin n, (∑ u : Fin n, vertTransition d G v u) * f v
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => by rw [vertTransition_symm G u v]
  · simp_rw [sum_vertTransition hn hd hG, one_mul]
    exact hf

private lemma psd_cauchy_schwarz {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    {G : SimpleGraph (Fin n)} (hG : G ∈ regularGraphs n d) (x y : Fin n → ℝ) :
    (∑ u : Fin n, x u * ((vertTransition d G).mulVec y u)) ^ 2 ≤
      (∑ u : Fin n, x u * ((vertTransition d G).mulVec x u)) *
        (∑ u : Fin n, y u * ((vertTransition d G).mulVec y u)) := by
  set P := vertTransition d G
  set a := ∑ u : Fin n, y u * (P.mulVec y u)
  set b := ∑ u : Fin n, x u * (P.mulVec y u)
  set c := ∑ u : Fin n, x u * (P.mulVec x u)
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c := by
    intro t
    have hnn := quad_form_vertTransition_nonneg hn hd hG (fun u => x u + t * y u)
    have hexp :
        ∑ u : Fin n, (x u + t * y u) * (P.mulVec (fun v => x v + t * y v) u) =
          a * t ^ 2 + 2 * b * t + c := by
      have hlin : ∀ u : Fin n,
          P.mulVec (fun v => x v + t * y v) u = P.mulVec x u + t * P.mulVec y u := by
        intro u
        simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun v _ => by ring
      simp_rw [hlin]
      have hterm : ∀ u : Fin n,
          (x u + t * y u) * (P.mulVec x u + t * P.mulVec y u) =
            (y u * P.mulVec y u) * t ^ 2 +
            ((x u * P.mulVec y u) * t + ((P.mulVec x u) * y u) * t) +
            x u * P.mulVec x u := fun u => by ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
      have hsym : ∑ u : Fin n, (P.mulVec x u) * y u = b :=
        (inner_mulVec_symm G x y).symm
      rw [hsym]
      ring
    linarith
  have ha0 : 0 ≤ a := quad_form_vertTransition_nonneg hn hd hG y
  rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
  · have hb0 : b = 0 := by
      by_contra hb
      have h := hquad (-(c + 1) / (2 * b))
      rw [← ha_eq] at h
      have hval : 0 * (-(c + 1) / (2 * b)) ^ 2 + 2 * b * (-(c + 1) / (2 * b)) + c = -1 := by
        field_simp [hb]
        ring
      linarith
    rw [hb0, ← ha_eq]
    norm_num
  · have h := hquad (-b / a)
    have hval : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = c - b ^ 2 / a := by
      field_simp [ha_pos.ne']
      ring
    have hle : b ^ 2 / a ≤ c := by linarith
    exact (div_le_iff₀ ha_pos).mp hle

private lemma l2_step_contraction {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    {G : SimpleGraph (Fin n)} (hG : G ∈ regularGraphs n d) {γ : ℝ}
    (hgap : ∀ f : Fin n → ℝ, ∑ v : Fin n, f v = 0 →
      2 * γ * (d : ℝ) * ∑ v : Fin n, f v ^ 2 ≤
        ∑ e ∈ directedEdges G, (f e.1 - f e.2) ^ 2)
    {f : Fin n → ℝ} (hf : ∑ v : Fin n, f v = 0) :
    ∑ u : Fin n, ((vertTransition d G).mulVec f u) ^ 2 ≤
      (1 - γ / (n : ℝ)) ^ 2 * ∑ u : Fin n, f u ^ 2 := by
  set P := vertTransition d G
  set g := P.mulVec f
  have hg : ∑ v : Fin n, g v = 0 := sum_mulVec_zero (by omega) hd hG hf
  have hS_eq : ∑ u : Fin n, f u * (P.mulVec g u) = ∑ u : Fin n, g u ^ 2 := by
    rw [inner_mulVec_symm G f g]
    refine Finset.sum_congr rfl fun u _ => by rw [sq]
  have hcs := psd_cauchy_schwarz hn hd hG f g
  rw [hS_eq] at hcs
  have h1_nn : 0 ≤ ∑ u : Fin n, f u * (P.mulVec f u) :=
    quad_form_vertTransition_nonneg hn hd hG f
  have h1_le : ∑ u : Fin n, f u * (P.mulVec f u) ≤
      (1 - γ / (n : ℝ)) * ∑ u : Fin n, f u ^ 2 :=
    quad_form_vertTransition_le (by omega) hd hG hgap hf
  have h2_nn : 0 ≤ ∑ u : Fin n, g u * (P.mulVec g u) :=
    quad_form_vertTransition_nonneg hn hd hG g
  have h2_le : ∑ u : Fin n, g u * (P.mulVec g u) ≤
      (1 - γ / (n : ℝ)) * ∑ u : Fin n, g u ^ 2 :=
    quad_form_vertTransition_le (by omega) hd hG hgap hg
  have hprod :
      (∑ u : Fin n, g u ^ 2) ^ 2 ≤
        ((1 - γ / (n : ℝ)) ^ 2 * ∑ u : Fin n, f u ^ 2) * (∑ u : Fin n, g u ^ 2) := by
    calc
      (∑ u : Fin n, g u ^ 2) ^ 2
          ≤ (∑ u : Fin n, f u * (P.mulVec f u)) * (∑ u : Fin n, g u * (P.mulVec g u)) := hcs
      _ ≤ ((1 - γ / (n : ℝ)) * ∑ u : Fin n, f u ^ 2) *
            ((1 - γ / (n : ℝ)) * ∑ u : Fin n, g u ^ 2) :=
          mul_le_mul h1_le h2_le h2_nn (le_trans h1_nn h1_le)
      _ = ((1 - γ / (n : ℝ)) ^ 2 * ∑ u : Fin n, f u ^ 2) * (∑ u : Fin n, g u ^ 2) := by ring
  have hS_nn : 0 ≤ ∑ u : Fin n, g u ^ 2 := Finset.sum_nonneg fun u _ => sq_nonneg _
  rcases eq_or_lt_of_le hS_nn with hS0 | hSpos
  · rw [← hS0]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun u _ => sq_nonneg _)
  · nlinarith

private lemma l2_pow_contraction {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    {G : SimpleGraph (Fin n)} (hG : G ∈ regularGraphs n d) {γ : ℝ}
    (hgap : ∀ f : Fin n → ℝ, ∑ v : Fin n, f v = 0 →
      2 * γ * (d : ℝ) * ∑ v : Fin n, f v ^ 2 ≤
        ∑ e ∈ directedEdges G, (f e.1 - f e.2) ^ 2)
    (r : ℕ) {f : Fin n → ℝ} (hf : ∑ v : Fin n, f v = 0) :
    ∑ u : Fin n, ((vertTransition d G ^ r).mulVec f u) ^ 2 ≤
      ((1 - γ / (n : ℝ)) ^ 2) ^ r * ∑ u : Fin n, f u ^ 2 := by
  have hsum_zero : ∀ m : ℕ, ∑ u : Fin n, (vertTransition d G ^ m).mulVec f u = 0 := by
    intro m
    induction m with
    | zero => simpa using hf
    | succ m ih =>
      have hrew : (vertTransition d G ^ (m + 1)).mulVec f =
          (vertTransition d G).mulVec ((vertTransition d G ^ m).mulVec f) := by
        rw [pow_succ', Matrix.mulVec_mulVec]
      rw [hrew]
      exact sum_mulVec_zero (by omega) hd hG ih
  induction r with
  | zero => simp
  | succ r ih =>
    have hrew : (vertTransition d G ^ (r + 1)).mulVec f =
        (vertTransition d G).mulVec ((vertTransition d G ^ r).mulVec f) := by
      rw [pow_succ', Matrix.mulVec_mulVec]
    rw [hrew, pow_succ']
    calc
      ∑ u : Fin n, ((vertTransition d G).mulVec ((vertTransition d G ^ r).mulVec f) u) ^ 2
          ≤ (1 - γ / (n : ℝ)) ^ 2 *
              ∑ u : Fin n, ((vertTransition d G ^ r).mulVec f u) ^ 2 :=
            l2_step_contraction hn hd hG hgap (hsum_zero r)
      _ ≤ (1 - γ / (n : ℝ)) ^ 2 * (((1 - γ / (n : ℝ)) ^ 2) ^ r * ∑ u : Fin n, f u ^ 2) :=
            mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = (1 - γ / (n : ℝ)) ^ 2 * ((1 - γ / (n : ℝ)) ^ 2) ^ r * ∑ u : Fin n, f u ^ 2 := by
            ring

private lemma sq_sum_le_card_mul_sum_sq_fin {n : ℕ} (g : Fin n → ℝ) :
    (∑ i : Fin n, g i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, g i ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (g i - g j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp :
      ∑ i : Fin n, ∑ j : Fin n, (g i - g j) ^ 2 =
        2 * (n : ℝ) * (∑ i : Fin n, g i ^ 2) - 2 * (∑ i : Fin n, g i) ^ 2 := by
    have h1 :
        ∑ i : Fin n, ∑ j : Fin n, (g i - g j) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (g i ^ 2 + g j ^ 2 - 2 * (g i * g j)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ha : (∑ i : Fin n, ∑ _j : Fin n, g i ^ 2) = (n : ℝ) * ∑ i : Fin n, g i ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have hb : (∑ _i : Fin n, ∑ j : Fin n, g j ^ 2) = (n : ℝ) * ∑ j : Fin n, g j ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hc : (∑ i : Fin n, ∑ j : Fin n, 2 * (g i * g j)) = 2 * (∑ i : Fin n, g i) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum, Finset.mul_sum]
    rw [ha, hb, hc]
    ring
  linarith

end OMA.Proof_arxiv_2310_04609_R1_H1

theorem OMA.solution : OMA.R_arxiv_2310_04609_R1.H1 := by
  open OMA.S_arxiv_2310_04609 OMA.R_arxiv_2310_04609_R1 OMA.Proof_arxiv_2310_04609_R1_H1 in
  intro d γ hd hγ
  refine ⟨2 / γ, by positivity, ?_⟩
  intro n G β r hn hG hgap hr s
  obtain ⟨u₀, rfl⟩ := singleState_surjective s
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd1 : 1 ≤ d := by omega
  have hn1 : 1 ≤ n := by omega
  have htv_eq :
      (∑ t : State n 1,
        |((transition G β : Matrix (State n 1) (State n 1) ℝ) ^ r) (singleState u₀) t -
          gibbs G β t|) / 2 =
      (∑ v : Fin n, |(vertTransition d G ^ r) u₀ v - 1 / (n : ℝ)|) / 2 := by
    congr 1
    symm
    refine Fintype.sum_equiv (singleEquiv n) _ _ fun v => ?_
    rw [singleEquiv_apply, transition_pow_singleState hn1 hd1 hG β r u₀ v,
      gibbs_state_one hn1 hG β (singleState v)]
  rw [htv_eq]
  let f : Fin n → ℝ := fun v => (if v = u₀ then (1 : ℝ) else 0) - 1 / (n : ℝ)
  have hf_sum : ∑ v : Fin n, f v = 0 := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
    ring
  have hf_sq : ∑ v : Fin n, f v ^ 2 = 1 - 1 / (n : ℝ) := by
    have hexp : ∀ v : Fin n,
        f v ^ 2 =
          (if v = u₀ then (1 : ℝ) else 0) - (2 / (n : ℝ)) * (if v = u₀ then (1 : ℝ) else 0) +
            (1 / (n : ℝ)) ^ 2 := by
      intro v
      dsimp only [f]
      by_cases hv : v = u₀
      · simp [hv]; ring
      · simp [hv]
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
    ring
  have hf_sq_pos : 0 < ∑ v : Fin n, f v ^ 2 := by
    rw [hf_sq]
    have h1n : 1 / (n : ℝ) < 1 := by
      rw [div_lt_one hn_pos]
      exact_mod_cast (by omega : 1 < n)
    linarith
  have hf_sq_le_one : ∑ v : Fin n, f v ^ 2 ≤ 1 := by
    rw [hf_sq]
    have : 0 ≤ 1 / (n : ℝ) := by positivity
    linarith
  have h1m_nn : 0 ≤ 1 - γ / (n : ℝ) := by
    have hnn := quad_form_vertTransition_nonneg hn hd1 hG f
    have hle := quad_form_vertTransition_le hn1 hd1 hG hgap hf_sum
    have hmul : 0 ≤ (1 - γ / (n : ℝ)) * ∑ v : Fin n, f v ^ 2 := le_trans hnn hle
    exact nonneg_of_mul_nonneg_left hmul hf_sq_pos
  have hmulVec_eq : ∀ v : Fin n,
      (vertTransition d G ^ r).mulVec f v = (vertTransition d G ^ r) u₀ v - 1 / (n : ℝ) := by
    intro v
    simp only [Matrix.mulVec, dotProduct, f, mul_sub, Finset.sum_sub_distrib]
    have h1 :
        ∑ w : Fin n, (vertTransition d G ^ r) v w * (if w = u₀ then (1 : ℝ) else 0) =
          (vertTransition d G ^ r) u₀ v := by
      trans ∑ w : Fin n, if w = u₀ then (vertTransition d G ^ r) v w else 0
      · refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : w = u₀ <;> simp [hw]
      · simp [vertTransition_pow_symm G r v u₀]
    have h2 :
        ∑ w : Fin n, (vertTransition d G ^ r) v w * (1 / (n : ℝ)) = 1 / (n : ℝ) := by
      rw [← Finset.sum_mul, sum_vertTransition_pow hn1 hd1 hG r v, one_mul]
    rw [h1, h2]
  have hl2 :
      ∑ v : Fin n, ((vertTransition d G ^ r) u₀ v - 1 / (n : ℝ)) ^ 2 ≤
        ((1 - γ / (n : ℝ)) ^ 2) ^ r := by
    calc
      ∑ v : Fin n, ((vertTransition d G ^ r) u₀ v - 1 / (n : ℝ)) ^ 2
          = ∑ v : Fin n, ((vertTransition d G ^ r).mulVec f v) ^ 2 := by
            refine Finset.sum_congr rfl fun v _ => by rw [hmulVec_eq v]
      _ ≤ ((1 - γ / (n : ℝ)) ^ 2) ^ r * ∑ v : Fin n, f v ^ 2 :=
            l2_pow_contraction hn hd1 hG hgap r hf_sum
      _ ≤ ((1 - γ / (n : ℝ)) ^ 2) ^ r * 1 :=
            mul_le_mul_of_nonneg_left hf_sq_le_one (pow_nonneg (sq_nonneg _) r)
      _ = ((1 - γ / (n : ℝ)) ^ 2) ^ r := mul_one _
  have htv_sq :
      ((∑ v : Fin n, |(vertTransition d G ^ r) u₀ v - 1 / (n : ℝ)|) / 2) ^ 2 ≤
        ((n : ℝ) / 4) * ((1 - γ / (n : ℝ)) ^ 2) ^ r := by
    have hcs := sq_sum_le_card_mul_sum_sq_fin
      (fun v : Fin n => |(vertTransition d G ^ r) u₀ v - 1 / (n : ℝ)|)
    simp_rw [sq_abs] at hcs
    have hle : (∑ v : Fin n, |(vertTransition d G ^ r) u₀ v - 1 / (n : ℝ)|) ^ 2 ≤
        (n : ℝ) * ((1 - γ / (n : ℝ)) ^ 2) ^ r :=
      le_trans hcs (mul_le_mul_of_nonneg_left hl2 hn_pos.le)
    rw [div_pow]
    linarith
  have h1m_exp : (1 - γ / (n : ℝ)) ^ 2 ≤ Real.exp (-(2 * γ / (n : ℝ))) := by
    have h1 : 1 - γ / (n : ℝ) ≤ Real.exp (-(γ / (n : ℝ))) := by
      have := Real.add_one_le_exp (-(γ / (n : ℝ)))
      linarith
    calc
      (1 - γ / (n : ℝ)) ^ 2
          ≤ (Real.exp (-(γ / (n : ℝ)))) ^ 2 := pow_le_pow_left₀ h1m_nn h1 2
      _ = Real.exp (((2 : ℕ) : ℝ) * (-(γ / (n : ℝ)))) := (Real.exp_nat_mul _ 2).symm
      _ = Real.exp (-(2 * γ / (n : ℝ))) := by congr 1; push_cast; ring
  have hpow_exp : ((1 - γ / (n : ℝ)) ^ 2) ^ r ≤ ((n : ℝ) ^ 4)⁻¹ := by
    have hr' : (2 / γ) * (n : ℝ) * Real.log (n : ℝ) ≤ (r : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hr)
    have hexp_le : 4 * Real.log (n : ℝ) ≤ (r : ℝ) * (2 * γ / (n : ℝ)) := by
      calc
        4 * Real.log (n : ℝ)
            = ((2 / γ) * (n : ℝ) * Real.log (n : ℝ)) * (2 * γ / (n : ℝ)) := by
              field_simp [hγ.ne', hn_pos.ne']
              ring
        _ ≤ (r : ℝ) * (2 * γ / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hr' (by positivity)
    calc
      ((1 - γ / (n : ℝ)) ^ 2) ^ r
          ≤ (Real.exp (-(2 * γ / (n : ℝ)))) ^ r := pow_le_pow_left₀ (sq_nonneg _) h1m_exp r
      _ = Real.exp ((r : ℝ) * (-(2 * γ / (n : ℝ)))) := (Real.exp_nat_mul _ r).symm
      _ ≤ Real.exp (-(4 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (((4 : ℕ) : ℝ) * Real.log (n : ℝ)))⁻¹ := by
            rw [Real.exp_neg]; push_cast; rfl
      _ = ((Real.exp (Real.log (n : ℝ))) ^ 4)⁻¹ := by rw [Real.exp_nat_mul]
      _ = ((n : ℝ) ^ 4)⁻¹ := by rw [Real.exp_log hn_pos]
  have hfinal_sq :
      ((∑ v : Fin n, |(vertTransition d G ^ r) u₀ v - 1 / (n : ℝ)|) / 2) ^ 2 ≤
        (Real.exp (-1)) ^ 2 := by
    have hprod_eq : ((n : ℝ) / 4) * ((n : ℝ) ^ 4)⁻¹ = (4 * (n : ℝ) ^ 3)⁻¹ := by
      field_simp [hn_pos.ne']
    have hexp2_eq : (Real.exp (-1)) ^ 2 = (Real.exp 2)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      norm_num
    have hexp2_le : Real.exp 2 ≤ 4 * (n : ℝ) ^ 3 := by
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        norm_num
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn3 : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by
        calc
          (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn2 3
      have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have he0 : 0 < Real.exp 1 := Real.exp_pos 1
      rw [hsq]
      nlinarith
    calc
      ((∑ v : Fin n, |(vertTransition d G ^ r) u₀ v - 1 / (n : ℝ)|) / 2) ^ 2
          ≤ ((n : ℝ) / 4) * ((1 - γ / (n : ℝ)) ^ 2) ^ r := htv_sq
      _ ≤ ((n : ℝ) / 4) * ((n : ℝ) ^ 4)⁻¹ :=
            mul_le_mul_of_nonneg_left hpow_exp (by positivity)
      _ = (4 * (n : ℝ) ^ 3)⁻¹ := hprod_eq
      _ ≤ (Real.exp 2)⁻¹ := inv_anti₀ (Real.exp_pos 2) hexp2_le
      _ = (Real.exp (-1)) ^ 2 := hexp2_eq.symm
  have htv_nn : 0 ≤ (∑ v : Fin n, |(vertTransition d G ^ r) u₀ v - 1 / (n : ℝ)|) / 2 :=
    div_nonneg (Finset.sum_nonneg fun v _ => abs_nonneg _) (by norm_num)
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  nlinarith
