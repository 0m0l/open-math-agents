import FormalConjectures.ErdosProblems.«926»

/-!
Erdős Problem 926 (aks variant). Credit: @senamakel, whose incumbent proof this shortens.
Argument (Alon–Krivelevich–Sudakov, CPC 2003, Thm 6.1, t = 2, s = 1), all steps reused from the
incumbent: a bipartite cut with half the edges (averaging over all vertex subsets, `count_split`),
Cauchy–Schwarz, a random pair a, b in P with large common neighbourhood, a random k-subset with
small weighted count of codegrees (`avg`), and Hall's theorem to embed H_k (`emb`).
Changes: the codegree cutoff in the weight is dropped (weight = 1/codegree), which removes the
#F ≤ k*k bound in Hall's step and makes n^2 * w = n exact; the existence of a, b uses
`exists_lt_of_sum_lt`; double-counting lemmas use `ite_and`/`sum_ite_irrel`/`sum_filter` rewriting;
the count of subsets with u in, v out is 2^n/4 (so no case split on n ≥ 2); shorter case analyses.
-/

open Finset SimpleGraph


namespace OMA926
open Erdos926
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def nb (P S : Finset V) : Finset V := P.filter (fun z => ∀ y ∈ S, G.Adj z y)

noncomputable def wt (P S : Finset V) : ℝ := (#(nb G P S) : ℝ)⁻¹

noncomputable def Ysum (P U : Finset V) : ℝ :=
  ∑ S ∈ U.powersetCard 2, wt G P S

lemma wt_nonneg (P S : Finset V) : 0 ≤ wt G P S := by
  unfold wt; positivity

lemma emb (k : ℕ) (P Q : Finset V) (hPQ : Disjoint P Q) (a : V) (ha : a ∈ P)
    (U1 : Finset V) (hU1Q : U1 ⊆ Q) (hcard : #U1 = k) (hadj : ∀ y ∈ U1, G.Adj a y)
    (hY : Ysum G P U1 < 1) : (H k) ⊑ G := by
  classical
  let ι := {S // S ∈ U1.powersetCard 2}
  let t : ι → Finset V := fun S => (nb G P S.1).erase a
  have ha_nb : ∀ S : ι, a ∈ nb G P S.1 := fun S =>
    mem_filter.2 ⟨ha, fun y hy => hadj y ((mem_powersetCard.1 S.2).1 hy)⟩
  have hall : ∀ F : Finset ι, #F ≤ #(F.biUnion t) := by
    intro F
    by_contra hlt
    push Not at hlt
    have hnbS : ∀ S ∈ F, #(nb G P S.1) ≤ #F := by
      intro S hS
      have h1 : #(t S) ≤ #(F.biUnion t) := card_le_card (subset_biUnion_of_mem t hS)
      have h2 : #(t S) + 1 = #(nb G P S.1) := card_erase_add_one (ha_nb S)
      omega
    have := card_nsmul_le_sum F (fun S => wt G P S.1) (#F : ℝ)⁻¹ fun S hS =>
      inv_anti₀ (by exact_mod_cast card_pos.2 ⟨a, ha_nb S⟩) (by exact_mod_cast hnbS S hS)
    rw [nsmul_eq_mul, mul_inv_cancel₀ (by norm_cast; omega)] at this
    have : ∑ S ∈ F, wt G P S.1 ≤ Ysum G P U1 :=
      calc ∑ S ∈ F, wt G P S.1 ≤ ∑ S : ι, wt G P S.1 :=
            sum_le_sum_of_subset_of_nonneg (subset_univ F) (fun S _ _ => wt_nonneg G P S.1)
        _ = ∑ S ∈ U1.powersetCard 2, wt G P S :=
            Finset.sum_coe_sort (U1.powersetCard 2) (wt G P)
    linarith
  obtain ⟨f, hfinj, hfmem⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hfP : ∀ S : ι, f S ≠ a ∧ f S ∈ P ∧ ∀ y ∈ S.1, G.Adj (f S) y := fun S => by
    simpa only [t, mem_erase, nb, mem_filter] using hfmem S
  let e : Fin k → V := fun i => (U1.equivFin.symm (Fin.cast hcard.symm i) : V)
  have he_mem : ∀ i, e i ∈ U1 := fun i => (U1.equivFin.symm (Fin.cast hcard.symm i)).2
  have he_inj : Function.Injective e := fun i j h => by simpa using Subtype.ext h
  have he_Q : ∀ i, e i ∈ Q := fun i => hU1Q (he_mem i)
  have hpair : ∀ p : {p : Fin k × Fin k // p.1 < p.2},
      ({e p.1.1, e p.1.2} : Finset V) ∈ U1.powersetCard 2 := by
    intro p
    rw [mem_powersetCard]
    exact ⟨by simp [insert_subset_iff, he_mem], card_pair (he_inj.ne (ne_of_lt p.2))⟩
  let Sp : {p : Fin k × Fin k // p.1 < p.2} → ι := fun p => ⟨_, hpair p⟩
  have hSp_inj : Function.Injective Sp := by
    intro p q hpq
    have h := congrArg (fun S : ι => (S.1 : Set V)) hpq
    simp only [Sp, coe_pair, Set.pair_eq_pair_iff, he_inj.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · have hp := p.2; rw [h1, h2] at hp; exact absurd hp (lt_asymm q.2)
  let φ : Unit ⊕ (Fin k ⊕ {p : Fin k × Fin k // p.1 < p.2}) → V := fun x =>
    match x with
    | Sum.inl _ => a
    | Sum.inr (Sum.inl i) => e i
    | Sum.inr (Sum.inr p) => f (Sp p)
  have hφ : ∀ x y, (H k).Adj x y → G.Adj (φ x) (φ y) := by
    intro x y hxy
    rcases x with _ | i | p <;> rcases y with _ | j | q <;> simp [H] at hxy
    · exact hadj _ (he_mem j)
    · exact (hadj _ (he_mem i)).symm
    · refine ((hfP (Sp q)).2.2 (e i) ?_).symm
      rcases hxy with rfl | rfl <;> simp [Sp]
    · refine ((hfP (Sp p)).2.2 (e j) ?_)
      rcases hxy with rfl | rfl <;> simp [Sp]
  have hφinj : Function.Injective φ := by
    have hd : ∀ {x y}, x ∈ P → y ∈ Q → x ≠ y := fun hx hy h => disjoint_left.1 hPQ hx (h ▸ hy)
    intro x y hxy
    rcases x with ⟨⟩ | i | p <;> rcases y with ⟨⟩ | j | q <;> simp only [φ] at hxy <;>
      first
      | rfl
      | rw [he_inj hxy]
      | rw [hSp_inj (hfinj hxy)]
      | exact ((hfP _).1 hxy).elim
      | exact ((hfP _).1 hxy.symm).elim
      | exact (hd ha (he_Q _) hxy).elim
      | exact (hd ha (he_Q _) hxy.symm).elim
      | exact (hd (hfP _).2.1 (he_Q _) hxy).elim
      | exact (hd (hfP _).2.1 (he_Q _) hxy.symm).elim
  exact ⟨⟨⟨φ, fun {x y} h => hφ x y h⟩, hφinj⟩⟩


lemma avg (P : Finset V) (k : ℕ) (hk : 2 ≤ k) (U : Finset V) (hX : 4 * k * k < #U)
    (hY : Ysum G P U < 2 * #U) : ∃ U1 ⊆ U, #U1 = k ∧ Ysum G P U1 < 1 := by
  classical
  by_contra hcon
  push Not at hcon
  set A := U.powersetCard k with hA
  have h1 : ((#A : ℕ) : ℝ) ≤ ∑ U1 ∈ A, Ysum G P U1 := by
    have := Finset.card_nsmul_le_sum A (fun U1 => Ysum G P U1) 1 (by
      intro U1 hU1
      rw [hA, mem_powersetCard] at hU1
      exact hcon U1 hU1.1 hU1.2)
    simpa using this
  have h2 : ∑ U1 ∈ A, Ysum G P U1 =
      ∑ S ∈ U.powersetCard 2, ((#(A.filter (fun U1 => S ⊆ U1)) : ℕ) : ℝ) * wt G P S := by
    unfold Ysum
    rw [Finset.sum_comm' (t' := U.powersetCard 2) (s' := fun S => A.filter (fun U1 => S ⊆ U1))]
    · apply sum_congr rfl
      intro S _
      rw [sum_const, nsmul_eq_mul]
    · intro U1 S
      simp only [hA, mem_powersetCard, mem_filter]
      exact ⟨fun ⟨x, h3, h4⟩ => ⟨⟨x, h3⟩, h3.trans x.1, h4⟩, fun ⟨⟨x, h3⟩, _, h4⟩ => ⟨x, h3, h4⟩⟩
  set X := #U
  have hkX : k ≤ X := by nlinarith
  have h4 : ∑ U1 ∈ A, Ysum G P U1 = ((X - 2).choose (k - 2) : ℝ) * Ysum G P U := by
    rw [h2, Ysum, mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [mem_powersetCard] at hS
    rw [hA, card_filter_powersetCard_subset S U k hS.1 (by omega), hS.2]
  have hid := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_mul (n := X) hk)
  simp only [Nat.cast_mul, Nat.cast_choose_two] at hid
  rw [h4, hA, card_powersetCard] at h1
  have hYnn : 0 ≤ Ysum G P U := sum_nonneg fun S _ => wt_nonneg G P S
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hXR : (4 * k * k : ℝ) < X := by exact_mod_cast hX
  have hcR : (0 : ℝ) < ((X - 2).choose (k - 2) : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hkey : Ysum G P U * (k * (k - 1) / 2) < X * (X - 1) / 2 := by
    nlinarith [mul_lt_mul_of_pos_right hY (by nlinarith : (0 : ℝ) < k * (k - 1) / 2)]
  nlinarith [mul_le_mul_of_nonneg_right h1 (by nlinarith : (0 : ℝ) ≤ k * (k - 1) / 2),
    mul_lt_mul_of_pos_left hkey hcR]

def deg (S : Finset V) (v : V) : ℕ := #(S.filter (G.Adj v))

def Ucn (Q : Finset V) (a b : V) : Finset V := Q.filter (fun v => G.Adj a v ∧ G.Adj b v)

lemma sumX (P Q : Finset V) :
    ∑ a ∈ P, ∑ b ∈ P, ((#(Ucn G Q a b) : ℕ) : ℝ) = ∑ v ∈ Q, ((deg G P v : ℕ) : ℝ) ^ 2 := by
  simp only [Ucn, deg, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  simp only [ite_and, sum_ite_irrel, sum_const_zero, ← sum_filter, sum_const, nsmul_eq_mul,
    mul_one, sq, G.adj_comm v]

lemma sumY (P Q : Finset V) :
    ∑ a ∈ P, ∑ b ∈ P, Ysum G P (Ucn G Q a b) ≤ (∑ z ∈ P, ((deg G Q z : ℕ) : ℝ) ^ 2) / 2 := by
  have hU : ∀ a b, (Ucn G Q a b).powersetCard 2 =
      (Q.powersetCard 2).filter (fun S => (∀ y ∈ S, G.Adj a y) ∧ ∀ y ∈ S, G.Adj b y) := by
    intro a b; ext S; simp [Ucn, subset_iff, forall_and]; tauto
  have hcount : ∑ S ∈ Q.powersetCard 2, #(nb G P S) = ∑ z ∈ P, (deg G Q z).choose 2 := by
    simp only [nb, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← card_filter, deg, ← card_powersetCard]
    congr 1; ext S; simp only [mem_filter, mem_powersetCard, subset_iff]; aesop
  simp only [Ysum, hU, sum_filter]
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
  calc _ = ∑ S ∈ Q.powersetCard 2, ((#(nb G P S) : ℕ) : ℝ) := sum_congr rfl fun S _ => by
        simp only [ite_and, sum_ite_irrel, sum_const_zero, ← sum_filter, sum_const, nsmul_eq_mul,
          wt, nb, ← mul_assoc, mul_self_mul_inv]
    _ = ∑ z ∈ P, (((deg G Q z).choose 2 : ℕ) : ℝ) := by exact_mod_cast hcount
    _ ≤ _ := by
      rw [sum_div]; apply sum_le_sum; intro z _
      rw [Nat.cast_choose_two]
      have : (0:ℝ) ≤ ((deg G Q z : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith

lemma core (k : ℕ) (hk : 2 ≤ k) (P Q : Finset V) (hPQ : Disjoint P Q)
    (hsq : ∑ z ∈ P, ((deg G Q z : ℕ) : ℝ) ^ 2 ≤ ∑ v ∈ Q, ((deg G P v : ℕ) : ℝ) ^ 2)
    (hbig : 16 * (k : ℝ) ^ 2 * (#P : ℝ) ^ 2 < 3 * ∑ v ∈ Q, ((deg G P v : ℕ) : ℝ) ^ 2) :
    (H k) ⊑ G := by
  classical
  have hX := sumX G P Q
  have hY := sumY G P Q
  have hlt : ∑ a ∈ P, ∑ b ∈ P, (Ysum G P (Ucn G Q a b) / 2 + 4 * (k : ℝ) ^ 2) <
      ∑ a ∈ P, ∑ b ∈ P, ((#(Ucn G Q a b) : ℕ) : ℝ) := by
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div]
    linarith
  obtain ⟨a, ha, h⟩ := exists_lt_of_sum_lt hlt
  obtain ⟨b, hb, hpos⟩ := exists_lt_of_sum_lt h
  have hYnn : 0 ≤ Ysum G P (Ucn G Q a b) := sum_nonneg (fun S _ => wt_nonneg G P S)
  obtain ⟨U1, hU1, hcard, hY1⟩ := avg G P k hk (Ucn G Q a b)
    (by exact_mod_cast (by nlinarith [sq_nonneg (k : ℝ)] : (4 * k * k : ℝ) < #(Ucn G Q a b)))
    (by nlinarith [sq_nonneg (k : ℝ)])
  exact emb G k P Q hPQ a ha U1 (hU1.trans (filter_subset _ _)) hcard
    (fun y hy => (mem_filter.1 (hU1 hy)).2.1) hY1

lemma count_split (u v : V) (huv : u ≠ v) :
    #((univ : Finset V).powerset.filter (fun A => v ∈ Aᶜ ∧ u ∈ A)) = (2 : ℝ) ^ Fintype.card V / 4 := by
  have himg : (univ : Finset V).powerset.filter (fun A => v ∈ Aᶜ ∧ u ∈ A) =
      (((univ : Finset V).erase u).erase v).powerset.image (insert u) := by
    ext A
    simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_image, mem_compl]
    constructor
    · rintro ⟨hv, hu⟩
      refine ⟨A.erase u, ?_, insert_erase hu⟩
      intro x hx
      simp only [mem_erase] at hx ⊢
      exact ⟨fun h => hv (h ▸ hx.2), hx.1, mem_univ _⟩
    · rintro ⟨B, hB, rfl⟩
      refine ⟨?_, mem_insert_self _ _⟩
      simp only [mem_insert, not_or]
      refine ⟨huv.symm, fun h => ?_⟩
      have := hB h
      simp at this
  rw [himg, card_image_of_injOn, card_powerset]
  · rw [← card_univ, ← card_erase_add_one (mem_univ u),
      ← card_erase_add_one (s := univ.erase u) (a := v) (by simp [huv.symm])]
    push_cast; ring
  · intro B1 hB1 B2 hB2 h
    have hu1 : u ∉ B1 := fun h' => by simpa using (mem_powerset.1 hB1) h'
    have hu2 : u ∉ B2 := fun h' => by simpa using (mem_powerset.1 hB2) h'
    have := congrArg (fun A => A.erase u) h
    simpa [erase_insert hu1, erase_insert hu2] using this

lemma cut : ∃ A : Finset V, (#G.edgeFinset : ℝ) ≤ 2 * ∑ v ∈ Aᶜ, ((deg G A v : ℕ) : ℝ) := by
  classical
  have e1 : ∀ A : Finset V, ∑ v ∈ Aᶜ, ((deg G A v : ℕ) : ℝ) =
      ∑ v : V, ∑ u : V, if v ∈ Aᶜ ∧ u ∈ A ∧ G.Adj v u then (1 : ℝ) else 0 := by
    intro A
    simp only [ite_and, sum_ite_irrel, sum_const_zero, sum_ite_mem_eq, deg, card_filter,
      Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have htot : ∑ A ∈ (univ : Finset V).powerset, ∑ v ∈ Aᶜ, ((deg G A v : ℕ) : ℝ) =
      (2 : ℝ) ^ Fintype.card V / 4 * (2 * #G.edgeFinset) := by
    simp_rw [e1]
    rw [sum_comm, sum_congr rfl fun v _ => sum_comm]
    have h3 : ∀ v u : V, ∑ A ∈ (univ : Finset V).powerset,
        (if v ∈ Aᶜ ∧ u ∈ A ∧ G.Adj v u then (1 : ℝ) else 0) =
        (2 : ℝ) ^ Fintype.card V / 4 * if G.Adj v u then 1 else 0 := by
      intro v u
      by_cases hvu : G.Adj v u
      · simp only [hvu, and_true, if_true, mul_one]
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, count_split u v hvu.ne']
      · simp [hvu]
    simp_rw [h3, ← mul_sum]
    congr 1
    have := sum_degrees_eq_twice_card_edges G
    simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter] at this
    exact_mod_cast this
  by_contra hcon
  push Not at hcon
  have hlt : ∑ A ∈ (univ : Finset V).powerset, (2 * ∑ v ∈ Aᶜ, ((deg G A v : ℕ) : ℝ)) <
      ∑ A ∈ (univ : Finset V).powerset, (#G.edgeFinset : ℝ) :=
    sum_lt_sum_of_nonempty ⟨∅, by simp⟩ (fun A _ => hcon A)
  rw [← mul_sum, htot, sum_const, card_powerset, card_univ, nsmul_eq_mul] at hlt
  push_cast at hlt
  linarith

lemma dsum_eq (P Q : Finset V) :
    ∑ z ∈ P, ((deg G Q z : ℕ) : ℝ) = ∑ v ∈ Q, ((deg G P v : ℕ) : ℝ) := by
  have : ∑ z ∈ P, deg G Q z = ∑ v ∈ Q, deg G P v := by
    simp only [deg, card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp [G.adj_comm]
  exact_mod_cast this

lemma main_bound (k : ℕ) (hk : 2 ≤ k) (hfree : (H k).Free G) :
    (#G.edgeFinset : ℝ) ≤ 8 * k * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨A, hA⟩ := cut G
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  set e1 := ∑ v ∈ Aᶜ, ((deg G A v : ℕ) : ℝ) with he1
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hpow : ((N ^ (3 / 2 : ℝ)) ^ 2) = N ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]; norm_num
  have hpow0 : 0 ≤ N ^ (3 / 2 : ℝ) := Real.rpow_nonneg hN0 _
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have he1sq : 16 * (k : ℝ) ^ 2 * N ^ 3 < e1 ^ 2 := by
    nlinarith [mul_self_lt_mul_self (by positivity : 0 ≤ 4 * k * N ^ (3 / 2 : ℝ))
      (by linarith : 4 * k * N ^ (3 / 2 : ℝ) < e1)]
  have hPN : ((#A : ℕ) : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast card_le_univ A
  have hQN : ((#Aᶜ : ℕ) : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast card_le_univ Aᶜ
  have hdisj : Disjoint A Aᶜ := disjoint_compl_right
  have key : ∀ P Q : Finset V, ((#P : ℕ) : ℝ) ≤ N → ((#Q : ℕ) : ℝ) ≤ N →
      (∑ v ∈ Q, ((deg G P v : ℕ) : ℝ)) = e1 →
      16 * (k : ℝ) ^ 2 * (#P : ℝ) ^ 2 < 3 * ∑ v ∈ Q, ((deg G P v : ℕ) : ℝ) ^ 2 := by
    intro P Q hP hQ hsum
    have hc : e1 ^ 2 ≤ #Q * ∑ v ∈ Q, ((deg G P v : ℕ) : ℝ) ^ 2 := hsum ▸ sq_sum_le_card_mul_sum_sq
    set T := ∑ v ∈ Q, ((deg G P v : ℕ) : ℝ) ^ 2
    have hT : 0 ≤ T := by positivity
    have h1 : 16 * (k : ℝ) ^ 2 * N ^ 2 * N < T * N := by
      nlinarith [mul_le_mul_of_nonneg_right hQ hT]
    have h2 := lt_of_mul_lt_mul_right h1 hN0
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hP 2)
      (by positivity : (0 : ℝ) ≤ 16 * (k : ℝ) ^ 2)
    linarith
  rcases le_or_gt (∑ z ∈ A, ((deg G Aᶜ z : ℕ) : ℝ) ^ 2) (∑ v ∈ Aᶜ, ((deg G A v : ℕ) : ℝ) ^ 2)
    with hle | hlt2
  · exact hfree (core G k hk A Aᶜ hdisj hle (key A Aᶜ hPN hQN rfl))
  · exact hfree (core G k hk Aᶜ A hdisj.symm hlt2.le (key Aᶜ A hQN hPN (dsum_eq G A Aᶜ)))

theorem solution : ∃ C : ℝ, ∀ k : ℕ, 4 ≤ k → ∀ n : ℕ,
    (extremalNumber n (H k) : ℝ) ≤ C * k * (n : ℝ) ^ (3 / 2 : ℝ) := by
  refine ⟨8, fun k hk n => ?_⟩
  have h := extremalNumber_le_iff_of_nonneg (V := Fin n) (H k)
    (m := 8 * (k : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) (by positivity)
  rw [Fintype.card_fin] at h
  exact h.2 fun G _ hfree => by simpa using main_bound G k (by omega) hfree

end OMA926

theorem OMA.solution : type_of% @Erdos926.erdos_926.variants.aks := OMA926.solution
