import OMAStatements.S_mo_82892

open OMA.S_mo_82892

namespace OMA.P_mo_82892

lemma small_support {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {σ : Type} [Fintype σ] [DecidableEq σ] (f : MvPolynomial σ K) (n : ℕ)
    (hf : f.totalDegree ≤ n) (a : σ → K) (ha : MvPolynomial.eval a f ≠ 0)
    (hmin : ∀ x : σ → K, MvPolynomial.eval x f ≠ 0 →
      (Finset.univ.filter (fun t => a t ≠ 0)).card ≤ (Finset.univ.filter (fun t => x t ≠ 0)).card) :
    (Finset.univ.filter (fun t => a t ≠ 0)).card ≤ n := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨h, hh⟩ : ∃ h : MvPolynomial σ K, h = f * ∏ t, ∏ c ∈ (Finset.univ.erase (0:K)).erase (a t),
      (MvPolynomial.X t - MvPolynomial.C c) := ⟨_, rfl⟩
  have hc : ∀ t, ((Finset.univ.erase (0:K)).erase (a t)).card + (if a t ≠ 0 then 1 else 0)
      = Fintype.card K - 1 := by
    intro t
    split_ifs with h0
    · rw [Finset.card_erase_add_one (by simp [h0]), Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
    · push_neg at h0
      rw [h0, Finset.erase_idem, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      rfl
  have hs : ∑ t, ((Finset.univ.erase (0:K)).erase (a t)).card
      + (Finset.univ.filter (fun t => a t ≠ 0)).card = (Fintype.card K - 1) * Fintype.card σ := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun t _ => hc t)]
    simp [Finset.sum_const, Finset.card_univ, mul_comm]
  have h1 : ∀ t, (∏ c ∈ (Finset.univ.erase (0:K)).erase (a t),
      (MvPolynomial.X t - MvPolynomial.C c : MvPolynomial σ K)).totalDegree
      ≤ ((Finset.univ.erase (0:K)).erase (a t)).card := by
    intro t
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 ?_).trans (by simp)
    intro c _
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    simp [MvPolynomial.totalDegree_X]
  have hdeg : h.totalDegree < (Fintype.card K - 1) * Fintype.card σ := by
    have h2 : h.totalDegree ≤ n + ∑ t, ((Finset.univ.erase (0:K)).erase (a t)).card := by
      rw [hh]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      exact add_le_add hf ((MvPolynomial.totalDegree_finsetProd _ _).trans
        (Finset.sum_le_sum fun t _ => h1 t))
    rw [← hs]
    omega
  have hsum := MvPolynomial.sum_eval_eq_zero h hdeg
  have hev : ∀ x, MvPolynomial.eval x h = MvPolynomial.eval x f *
      ∏ t, ∏ c ∈ (Finset.univ.erase (0:K)).erase (a t), (x t - c) := by
    intro x
    rw [hh]
    simp [map_prod]
  have hz : ∀ x, x ≠ a → MvPolynomial.eval x h = 0 := by
    intro x hxa
    by_contra hne
    rw [hev] at hne
    have hfx : MvPolynomial.eval x f ≠ 0 := left_ne_zero_of_mul hne
    have hpr := right_ne_zero_of_mul hne
    rw [Finset.prod_ne_zero_iff] at hpr
    have hx0 : ∀ t, x t = 0 ∨ x t = a t := by
      intro t
      by_contra hcon
      push_neg at hcon
      have h3 := hpr t (Finset.mem_univ _)
      rw [Finset.prod_ne_zero_iff] at h3
      exact h3 (x t) (by simp [hcon.1, hcon.2]) (sub_self _)
    have hsub : Finset.univ.filter (fun t => x t ≠ 0) ⊆ Finset.univ.filter (fun t => a t ≠ 0) := by
      intro t ht
      rw [Finset.mem_filter] at ht ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hx0 t with h4 | h4
      · exact absurd h4 ht.2
      · rw [← h4]; exact ht.2
    have heq := Finset.eq_of_subset_of_card_le hsub (hmin x hfx)
    apply hxa
    funext t
    rcases hx0 t with h4 | h4
    · have h5 : t ∉ Finset.univ.filter (fun t => a t ≠ 0) := by
        rw [← heq]; simp [h4]
      rw [h4]
      by_contra h6
      exact h5 (by simp; exact fun h7 => h6 h7.symm)
    · exact h4
  have h0 : MvPolynomial.eval a h = 0 := by
    rw [← hsum]
    symm
    exact Finset.sum_eq_single a (fun x _ hx => hz x hx) (fun hn => absurd (Finset.mem_univ a) hn)
  rw [hev] at h0
  refine mul_ne_zero ha ?_ h0
  rw [Finset.prod_ne_zero_iff]
  intro t _
  rw [Finset.prod_ne_zero_iff]
  intro c hcm
  exact sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hcm).1)

lemma decode_eq {K : Type} [Field K] {n : ℕ} (w : Code n K) (i : Index n) :
    decode w i = ∑ j, (w j).elim 0 (fun p => if p.1 = i then p.2 else 0) := by
  unfold decode
  apply Finset.sum_congr rfl
  intro j _
  rcases w j with _ | ⟨t, b⟩ <;> rfl

lemma exists_code {K : Type} [Field K] [DecidableEq K] {n : ℕ} (a : Index n → K)
    (hs : (Finset.univ.filter (fun t => a t ≠ 0)).card ≤ n) :
    ∃ w : Code n K, decode w = a := by
  obtain ⟨T, hT⟩ : ∃ T : Finset (Index n), T = Finset.univ.filter (fun t => a t ≠ 0) := ⟨_, rfl⟩
  rw [← hT] at hs
  obtain ⟨e', he'⟩ : ∃ e' : Fin n → Option (Index n), ∀ j : Fin n, e' j =
      if h : j.val < T.card then some (T.equivFin.symm ⟨j.val, h⟩).1 else none := ⟨_, fun _ => rfl⟩
  refine ⟨fun j => (e' j).map (fun t => (t, a t)), ?_⟩
  funext i
  have hterm : ∀ j : Fin n, (((e' j).map (fun t => (t, a t))).elim 0
      (fun p => if p.1 = i then p.2 else 0)) = if e' j = some i then a i else 0 := by
    intro j
    rcases e' j with _ | t
    · simp
    · by_cases h1 : t = i
      · simp [h1]
      · simp [h1]
  rw [decode_eq]
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  by_cases hi : a i = 0
  · simp [hi]
  · have him : i ∈ T := by rw [hT]; simp [hi]
    obtain ⟨k, hk⟩ : ∃ k : Fin n, k.val = (T.equivFin ⟨i, him⟩).val :=
      ⟨⟨_, lt_of_lt_of_le (Fin.isLt _) hs⟩, rfl⟩
    have hklt : k.val < T.card := hk ▸ Fin.isLt _
    rw [Finset.sum_eq_single k]
    · have h2 : (⟨k.val, hklt⟩ : Fin T.card) = T.equivFin ⟨i, him⟩ := Fin.ext hk
      have h3 : e' k = some i := by
        rw [he', dif_pos hklt, h2, Equiv.symm_apply_apply]
      rw [if_pos h3]
    · intro j _ hj
      rw [if_neg]
      intro hej
      apply hj
      rw [he'] at hej
      by_cases hlt : j.val < T.card
      · rw [dif_pos hlt] at hej
        have h4 : T.equivFin.symm ⟨j.val, hlt⟩ = ⟨i, him⟩ := Subtype.ext (Option.some.inj hej)
        have h5 := congrArg T.equivFin h4
        rw [Equiv.apply_symm_apply] at h5
        apply Fin.ext
        rw [hk, ← h5]
      · rw [dif_neg hlt] at hej
        exact absurd hej (by simp)
    · intro hn
      exact absurd (Finset.mem_univ k) hn

lemma forward {K : Type} [Field K] [Fintype K] {n : ℕ} (A : Index n → Fin n → Fin n → K)
    (x : Index n → K) (hx : (pencil A x).det ≠ 0) :
    ∃ w : Code n K, (pencil A (decode w)).det ≠ 0 := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (Index n) K, f = Matrix.det
      (Matrix.of (fun i j : Fin n => ∑ t, MvPolynomial.X t * MvPolynomial.C (A t i j))) := ⟨_, rfl⟩
  have hev : ∀ y : Index n → K, MvPolynomial.eval y f = (pencil A y).det := by
    intro y
    rw [hf, RingHom.map_det]
    congr 1
    ext i j
    simp [pencil, RingHom.mapMatrix_apply]
  have hentry : ∀ i j : Fin n, (∑ t, MvPolynomial.X t * MvPolynomial.C (A t i j) :
      MvPolynomial (Index n) K).totalDegree ≤ 1 := by
    intro i j
    apply MvPolynomial.totalDegree_finsetSum_le
    intro t _
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
  have hdeg : f.totalDegree ≤ n := by
    rw [hf, Matrix.det_apply']
    apply MvPolynomial.totalDegree_finsetSum_le
    intro σ _
    have h0 : (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial (Index n) K).totalDegree = 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    refine (add_le_add (le_of_eq h0) ?_).trans (le_of_eq (zero_add n))
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 ?_).trans (by simp)
    intro i _
    exact hentry _ _
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun y : Index n → K => MvPolynomial.eval y f ≠ 0))
    (fun y => (Finset.univ.filter (fun t => y t ≠ 0)).card)
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hev]; exact hx⟩⟩
  have ha' : MvPolynomial.eval a f ≠ 0 := (Finset.mem_filter.mp ha).2
  have hsm := small_support f n hdeg a ha'
    (fun y hy => hmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩))
  obtain ⟨w, hw⟩ := exists_code a hsm
  exact ⟨w, by rw [hw, ← hev]; exact ha'⟩

lemma b1 (n q : ℕ) (hq : 2 ≤ q) : n * n * q + 1 ≤ q ^ (2 * n.log2 + 3) := by
  have h1 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have h2 : 2 ^ (n.log2 + 1) ≤ q ^ (n.log2 + 1) := Nat.pow_le_pow_left hq _
  have h3 : n + 1 ≤ q ^ (n.log2 + 1) := by omega
  have h4 : (n + 1) * (n + 1) ≤ q ^ (n.log2 + 1) * q ^ (n.log2 + 1) := Nat.mul_le_mul h3 h3
  have h5 : q ^ (2 * n.log2 + 3) = q ^ (n.log2 + 1) * q ^ (n.log2 + 1) * q := by ring
  rw [h5]
  have h6 : (n * n + 1) * q ≤ q ^ (n.log2 + 1) * q ^ (n.log2 + 1) * q :=
    Nat.mul_le_mul_right q (by nlinarith)
  nlinarith

lemma b2 (n q : ℕ) (hq : 2 ≤ q) : n * n * q + 1 ≤ q ^ (4 * n.sqrt + 5) := by
  have h1 : n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
  have h2 : n.sqrt + 1 ≤ 2 ^ n.sqrt := Nat.lt_two_pow_self
  have h2' : 2 ^ n.sqrt ≤ q ^ n.sqrt := Nat.pow_le_pow_left hq _
  have h2'' : n.sqrt + 1 ≤ q ^ n.sqrt := le_trans h2 h2'
  have h3 : (n.sqrt + 1) * (n.sqrt + 1) ≤ q ^ n.sqrt * q ^ n.sqrt := Nat.mul_le_mul h2'' h2''
  have h3' : n + 1 ≤ q ^ n.sqrt * q ^ n.sqrt := by omega
  have h4 : (n + 1) * (n + 1) ≤ q ^ n.sqrt * q ^ n.sqrt * (q ^ n.sqrt * q ^ n.sqrt) :=
    Nat.mul_le_mul h3' h3'
  have h5 : q ^ (4 * n.sqrt + 1) = q ^ n.sqrt * q ^ n.sqrt * (q ^ n.sqrt * q ^ n.sqrt) * q := by
    ring
  have h7 : q ^ (4 * n.sqrt + 1) ≤ q ^ (4 * n.sqrt + 5) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  refine le_trans ?_ h7
  rw [h5]
  have h6 : (n * n + 1) * q ≤ q ^ n.sqrt * q ^ n.sqrt * (q ^ n.sqrt * q ^ n.sqrt) * q :=
    Nat.mul_le_mul_right q (by nlinarith)
  nlinarith

end OMA.P_mo_82892

theorem OMA.solution : type_of% @OMA.S_mo_82892.main := by
  intro n K _ _
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hcard : Fintype.card (Code n K) = (n * n * Fintype.card K + 1) ^ n := by
    simp [Code, Index]
  refine ⟨?_, hcard, ?_, ?_⟩
  · intro A
    constructor
    · rintro ⟨x, hx⟩
      exact OMA.P_mo_82892.forward A x hx
    · rintro ⟨w, hw⟩
      exact ⟨_, hw⟩
  · rw [hcard, pow_mul]
    exact Nat.pow_le_pow_left (OMA.P_mo_82892.b1 n _ hq) n
  · rw [hcard, pow_mul]
    exact Nat.pow_le_pow_left (OMA.P_mo_82892.b2 n _ hq) n
