import FormalConjectures.ErdosProblems.«926»

section
open Finset SimpleGraph Erdos926

private lemma main_bd {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 2 ≤ k) (hfree : (H k).Free G) :
    (#G.edgeFinset : ℝ) ≤ 8 * k * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) := by
  classical
  let nb (P S : Finset V) := P.filter fun z => ∀ y ∈ S, G.Adj z y
  let wt (P S : Finset V) : ℝ := (#(nb P S) : ℝ)⁻¹
  let Ys (P U : Finset V) : ℝ := ∑ S ∈ U.powersetCard 2, wt P S
  let dg (S : Finset V) (v : V) := #(S.filter (G.Adj v))
  let cn (Q : Finset V) (a b : V) := Q.filter fun v => G.Adj a v ∧ G.Adj b v
  have core (P Q : Finset V) (hPQ : Disjoint P Q)
      (hsq : ∑ z ∈ P, (dg Q z : ℝ) ^ 2 ≤ ∑ v ∈ Q, (dg P v : ℝ) ^ 2)
      (hbig : 16 * (k : ℝ) ^ 2 * (#P : ℝ) ^ 2 < 3 * ∑ v ∈ Q, (dg P v : ℝ) ^ 2) : H k ⊑ G := by
    have hX : ∑ a ∈ P, ∑ b ∈ P, (#(cn Q a b) : ℝ) = ∑ v ∈ Q, (dg P v : ℝ) ^ 2 := by
      simp only [cn, dg, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
      exact sum_congr rfl fun v _ => by simp only [ite_and, sum_ite_irrel, sum_const_zero, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, sq, G.adj_comm v]
    have hY : ∑ a ∈ P, ∑ b ∈ P, Ys P (cn Q a b) ≤ (∑ z ∈ P, (dg Q z : ℝ) ^ 2) / 2 := by
      have hU (a b : V) : (cn Q a b).powersetCard 2 = (Q.powersetCard 2).filter fun S => (∀ y ∈ S, G.Adj a y) ∧ ∀ y ∈ S, G.Adj b y := by
        ext S; simp [cn, subset_iff, forall_and]; tauto
      have hcnt : ∑ S ∈ Q.powersetCard 2, #(nb P S) = ∑ z ∈ P, (dg Q z).choose 2 := by
        simp only [nb, card_filter]; rw [sum_comm]
        refine sum_congr rfl fun z _ => ?_; dsimp only [dg]; rw [← card_filter, ← card_powersetCard]; congr 1; ext S; simp only [mem_filter, mem_powersetCard, subset_iff]; aesop
      simp only [Ys, hU, sum_filter]; rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
      calc _ = ∑ S ∈ Q.powersetCard 2, (#(nb P S) : ℝ) := sum_congr rfl fun S _ => by simp only [ite_and, sum_ite_irrel, sum_const_zero, ← sum_filter, sum_const, nsmul_eq_mul, wt, nb, ← mul_assoc, mul_self_mul_inv]
        _ = ∑ z ∈ P, (((dg Q z).choose 2 : ℕ) : ℝ) := by exact_mod_cast hcnt
        _ ≤ _ := by rw [sum_div]; exact sum_le_sum fun z _ => by rw [Nat.cast_choose_two]; linarith [Nat.cast_nonneg (α := ℝ) (dg Q z)]
    have hlt : ∑ a ∈ P, ∑ b ∈ P, (Ys P (cn Q a b) / 2 + 4 * (k : ℝ) ^ 2) < ∑ a ∈ P, ∑ b ∈ P, (#(cn Q a b) : ℝ) := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div]; linarith
    obtain ⟨a, ha, h⟩ := exists_lt_of_sum_lt hlt; obtain ⟨b, _, hp⟩ := exists_lt_of_sum_lt h
    let U := cn Q a b
    have hYnn : 0 ≤ Ys P U := sum_nonneg fun _ _ => by dsimp [wt]; positivity
    have hXU : 4 * k * k < #U := by exact_mod_cast (by nlinarith [sq_nonneg (k : ℝ)] : (4 * k * k : ℝ) < #U)
    have hYU : Ys P U < 2 * #U := by nlinarith [sq_nonneg (k : ℝ)]
    have havg : ∃ U1 ⊆ U, #U1 = k ∧ Ys P U1 < 1 := by
      by_contra hcon; push Not at hcon; set A := U.powersetCard k with hA
      have h1 : (#A : ℝ) ≤ ∑ U1 ∈ A, Ys P U1 := by simpa using card_nsmul_le_sum A (Ys P) 1 fun U1 hU1 => let ⟨s, c⟩ := mem_powersetCard.1 (hA ▸ hU1); hcon U1 s c
      have h2 : ∑ U1 ∈ A, Ys P U1 = ∑ S ∈ U.powersetCard 2, (#(A.filter (S ⊆ ·)) : ℝ) * wt P S := by
        dsimp only [Ys]
        rw [sum_comm' (t' := U.powersetCard 2) (s' := fun S => A.filter (S ⊆ ·))]
        · exact sum_congr rfl fun _ _ => by rw [sum_const, nsmul_eq_mul]
        · intro U1 S; simp only [hA, mem_powersetCard, mem_filter]
          exact ⟨fun ⟨x, h3, h4⟩ => ⟨⟨x, h3⟩, h3.trans x.1, h4⟩, fun ⟨⟨x, h3⟩, _, h4⟩ => ⟨x, h3, h4⟩⟩
      set X := #U; have hkX : k ≤ X := by nlinarith
      have h4 : ∑ U1 ∈ A, Ys P U1 = ((X - 2).choose (k - 2) : ℝ) * Ys P U := by
        rw [h2]; dsimp only [Ys]; rw [mul_sum]; refine sum_congr rfl fun S hS => ?_
        obtain ⟨hS1, hS2⟩ := mem_powersetCard.1 hS; rw [hA, card_filter_powersetCard_subset S U k hS1 (by omega), hS2]
      have hid := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_mul (n := X) hk); simp only [Nat.cast_mul, Nat.cast_choose_two] at hid
      rw [h4, hA, card_powersetCard] at h1
      have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hXR : (4 * k * k : ℝ) < X := by exact_mod_cast hXU
      have hcR : (0 : ℝ) < ((X - 2).choose (k - 2) : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
      have hkey : Ys P U * (k * (k - 1) / 2) < X * (X - 1) / 2 := by nlinarith [mul_lt_mul_of_pos_right hYU (by nlinarith : (0 : ℝ) < k * (k - 1) / 2)]
      nlinarith [mul_le_mul_of_nonneg_right h1 (by nlinarith : (0 : ℝ) ≤ k * (k - 1) / 2), mul_lt_mul_of_pos_left hkey hcR]
    obtain ⟨U1, hU1, hcard, hY1⟩ := havg
    have hadj (y) (hy : y ∈ U1) : G.Adj a y := (mem_filter.1 (hU1 hy)).2.1
    let ι := {S // S ∈ U1.powersetCard 2}; let t (S : ι) := (nb P S.1).erase a
    have ha_nb (S : ι) : a ∈ nb P S.1 := mem_filter.2 ⟨ha, fun y hy => hadj y ((mem_powersetCard.1 S.2).1 hy)⟩
    have hall (F : Finset ι) : #F ≤ #(F.biUnion t) := by
      by_contra hlt; push Not at hlt
      have hnbS (S) (hS : S ∈ F) : #(nb P S.1) ≤ #F := by have := card_le_card (subset_biUnion_of_mem t hS); have := card_erase_add_one (ha_nb S); dsimp [t] at *; omega
      have h1 := card_nsmul_le_sum F (fun S => wt P S.1) (#F : ℝ)⁻¹ fun S hS => inv_anti₀ (by exact_mod_cast card_pos.2 ⟨a, ha_nb S⟩) (by exact_mod_cast hnbS S hS)
      rw [nsmul_eq_mul, mul_inv_cancel₀ (by norm_cast; omega)] at h1
      have : ∑ S ∈ F, wt P S.1 ≤ Ys P U1 := (sum_le_sum_of_subset_of_nonneg (subset_univ F) fun _ _ _ => by dsimp [wt]; positivity).trans_eq (sum_coe_sort (U1.powersetCard 2) (wt P))
      linarith
    obtain ⟨f, hfinj, hfmem⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hall
    have hfP (S : ι) : f S ≠ a ∧ f S ∈ P ∧ ∀ y ∈ S.1, G.Adj (f S) y := by simpa only [t, mem_erase, nb, mem_filter] using hfmem S
    let e (i : Fin k) : V := (U1.equivFin.symm (Fin.cast hcard.symm i) : V)
    have he_m (i) : e i ∈ U1 := (U1.equivFin.symm (Fin.cast hcard.symm i)).2
    have he_inj : Function.Injective e := fun _ _ h => by simpa using Subtype.ext h
    have he_Q (i) : e i ∈ Q := (hU1.trans (filter_subset _ _)) (he_m i)
    let Sp (p : {p : Fin k × Fin k // p.1 < p.2}) : ι := ⟨{e p.1.1, e p.1.2}, mem_powersetCard.2 ⟨by simp [insert_subset_iff, he_m], card_pair (he_inj.ne p.2.ne)⟩⟩
    have hSp : Function.Injective Sp := fun p q hpq => by
      have h := congrArg (fun S : ι => (S.1 : Set V)) hpq; simp only [Sp, coe_pair, Set.pair_eq_pair_iff, he_inj.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext (Prod.ext h1 h2)
      · have hp := p.2; rw [h1, h2] at hp; exact absurd hp (lt_asymm q.2)
    let φ : Unit ⊕ (Fin k ⊕ {p : Fin k × Fin k // p.1 < p.2}) → V
      | Sum.inl _ => a
      | Sum.inr (Sum.inl i) => e i
      | Sum.inr (Sum.inr p) => f (Sp p)
    have hd {x y} (hx : x ∈ P) (hy : y ∈ Q) : x ≠ y := fun h => disjoint_left.1 hPQ hx (h ▸ hy)
    refine ⟨⟨⟨φ, fun {x y} hxy => ?_⟩, fun x y hxy => ?_⟩⟩
    · rcases x with _ | i | p <;> rcases y with _ | j | q <;> simp [H] at hxy
      · exact hadj _ (he_m j)
      · exact (hadj _ (he_m i)).symm
      · exact ((hfP (Sp q)).2.2 (e i) (by rcases hxy with rfl | rfl <;> simp [Sp])).symm
      · exact (hfP (Sp p)).2.2 (e j) (by rcases hxy with rfl | rfl <;> simp [Sp])
    · rcases x with ⟨⟩ | i | p <;> rcases y with ⟨⟩ | j | q <;> simp only [φ] at hxy <;> first
        | rfl | rw [he_inj hxy] | rw [hSp (hfinj hxy)] | exact ((hfP _).1 hxy).elim | exact ((hfP _).1 hxy.symm).elim
        | exact (hd ha (he_Q _) hxy).elim | exact (hd ha (he_Q _) hxy.symm).elim
        | exact (hd (hfP _).2.1 (he_Q _) hxy).elim | exact (hd (hfP _).2.1 (he_Q _) hxy.symm).elim
  by_contra hlt; push Not at hlt
  have hcut : ∃ A : Finset V, (#G.edgeFinset : ℝ) ≤ 2 * ∑ v ∈ Aᶜ, (dg A v : ℝ) := by
    have csplit (u v : V) (huv : u ≠ v) : #((univ : Finset V).powerset.filter fun A => v ∈ Aᶜ ∧ u ∈ A) = (2 : ℝ) ^ Fintype.card V / 4 := by
      have hi : (univ : Finset V).powerset.filter (fun A => v ∈ Aᶜ ∧ u ∈ A) = (((univ : Finset V).erase u).erase v).powerset.image (insert u) := by
        ext A; simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_image, mem_compl]
        exact ⟨fun ⟨hv, hu⟩ => ⟨A.erase u, fun x hx => by simp only [mem_erase] at hx ⊢; exact ⟨fun h => hv (h ▸ hx.2), hx.1, mem_univ _⟩, insert_erase hu⟩,
          fun ⟨B, hB, e⟩ => e ▸ ⟨by simp only [mem_insert, not_or]; exact ⟨huv.symm, fun h => by have := hB h; simp at this⟩, mem_insert_self _ _⟩⟩
      rw [hi, card_image_of_injOn (fun B1 h1 B2 h2 h => by
        have h1' : u ∉ B1 := fun h' => by simpa using (mem_powerset.1 h1) h'
        have h2' : u ∉ B2 := fun h' => by simpa using (mem_powerset.1 h2) h'
        simpa [erase_insert h1', erase_insert h2'] using congrArg (·.erase u) h), card_powerset,
        ← card_univ, ← card_erase_add_one (mem_univ u), ← card_erase_add_one (s := univ.erase u) (a := v) (by simp [huv.symm])]
      push_cast; ring
    have e1 (A : Finset V) : ∑ v ∈ Aᶜ, (dg A v : ℝ) = ∑ v : V, ∑ u : V, if v ∈ Aᶜ ∧ u ∈ A ∧ G.Adj v u then (1 : ℝ) else 0 := by
      simp only [ite_and, sum_ite_irrel, sum_const_zero, sum_ite_mem_eq, dg, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have htot : ∑ A ∈ (univ : Finset V).powerset, ∑ v ∈ Aᶜ, (dg A v : ℝ) = (2 : ℝ) ^ Fintype.card V / 4 * (2 * #G.edgeFinset) := by
      simp_rw [e1]; rw [sum_comm, sum_congr rfl fun _ _ => sum_comm]
      have h3 (v u : V) : ∑ A ∈ (univ : Finset V).powerset, (if v ∈ Aᶜ ∧ u ∈ A ∧ G.Adj v u then (1 : ℝ) else 0) = (2 : ℝ) ^ Fintype.card V / 4 * if G.Adj v u then 1 else 0 := by
        by_cases hvu : G.Adj v u
        · simp only [hvu, and_true, if_true, mul_one]; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, csplit u v hvu.ne']
        · simp [hvu]
      simp_rw [h3, ← mul_sum]; congr 1
      have := sum_degrees_eq_twice_card_edges G; simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter] at this; exact_mod_cast this
    by_contra hcon; push Not at hcon
    have hlt' := sum_lt_sum_of_nonempty (s := (univ : Finset V).powerset) ⟨∅, by simp⟩ fun A _ => hcon A
    rw [← mul_sum, htot, sum_const, card_powerset, card_univ, nsmul_eq_mul] at hlt'; push_cast at hlt'; linarith
  obtain ⟨A, hA⟩ := hcut; set N : ℝ := (Fintype.card V : ℝ) with hNd; set e1 := ∑ v ∈ Aᶜ, (dg A v : ℝ)
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hpow : (N ^ (3 / 2 : ℝ)) ^ 2 = N ^ 3 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]; norm_num
  have hpow0 : 0 ≤ N ^ (3 / 2 : ℝ) := Real.rpow_nonneg hN0 _
  have he1sq : 16 * (k : ℝ) ^ 2 * N ^ 3 < e1 ^ 2 := by nlinarith [mul_self_lt_mul_self (by positivity : 0 ≤ 4 * k * N ^ (3 / 2 : ℝ)) (by linarith : 4 * k * N ^ (3 / 2 : ℝ) < e1)]
  have hPN : (#A : ℝ) ≤ N := by rw [hNd]; exact_mod_cast card_le_univ A
  have hQN : (#Aᶜ : ℝ) ≤ N := by rw [hNd]; exact_mod_cast card_le_univ Aᶜ
  have key (P Q : Finset V) (hP : (#P : ℝ) ≤ N) (hQ : (#Q : ℝ) ≤ N) (hsum : (∑ v ∈ Q, (dg P v : ℝ)) = e1) :
      16 * (k : ℝ) ^ 2 * (#P : ℝ) ^ 2 < 3 * ∑ v ∈ Q, (dg P v : ℝ) ^ 2 := by
    have hc : e1 ^ 2 ≤ #Q * ∑ v ∈ Q, (dg P v : ℝ) ^ 2 := hsum ▸ sq_sum_le_card_mul_sum_sq
    set T := ∑ v ∈ Q, (dg P v : ℝ) ^ 2
    have hT0 : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
    have h2 := lt_of_mul_lt_mul_right (by linarith [mul_le_mul_of_nonneg_right hQ hT0, show 16 * (k : ℝ) ^ 2 * N ^ 2 * N = 16 * (k : ℝ) ^ 2 * N ^ 3 by ring] : 16 * (k : ℝ) ^ 2 * N ^ 2 * N < T * N) hN0
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hP 2) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (sq_nonneg (k : ℝ)))]
  have dseq : ∑ z ∈ A, (dg Aᶜ z : ℝ) = e1 := by
    dsimp only [e1]; exact_mod_cast (show ∑ z ∈ A, dg Aᶜ z = ∑ v ∈ Aᶜ, dg A v by simp only [dg, card_filter]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp [G.adj_comm])
  rcases le_or_gt (∑ z ∈ A, (dg Aᶜ z : ℝ) ^ 2) (∑ v ∈ Aᶜ, (dg A v : ℝ) ^ 2) with hle | hlt2
  · exact hfree (core A Aᶜ disjoint_compl_right hle (key A Aᶜ hPN hQN rfl))
  · exact hfree (core Aᶜ A disjoint_compl_right.symm hlt2.le (key Aᶜ A hQN hPN dseq))

theorem OMA.solution : type_of% @Erdos926.erdos_926.variants.aks := ⟨8, fun k hk n => by
  classical
  have h := extremalNumber_le_iff_of_nonneg (V := Fin n) (H k) (m := 8 * (k : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) (by positivity)
  rw [Fintype.card_fin] at h; exact h.2 fun G _ hf => by simpa using main_bd G k (by omega) hf⟩

end
