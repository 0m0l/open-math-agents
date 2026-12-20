import OMAReductions.R_oeis_a060432_R1

open Nat Finset List Fin Fintype
open OMA.S_oeis_a060432

private lemma f_le_iff (i k : ℕ) :
    (sqrt (8 * i + 1) + 1) / 2 ≤ k ↔ i < k * (k + 1) / 2 := by
  have h1 : (sqrt (8 * i + 1) + 1) / 2 ≤ k ↔ sqrt (8 * i + 1) < 2 * k + 1 := by omega
  rw [h1, sqrt_lt']
  have hsq : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  rw [hsq]
  have heven : 2 ∣ k * (k + 1) := even_mul_succ_self k |>.two_dvd
  rcases heven with ⟨m, hm⟩
  rw [hm]
  omega

private lemma sum_eq_sum_card_gt {α : Type*} (s : Finset α) (v : α → ℕ) (M : ℕ)
    (hM : ∀ x ∈ s, v x ≤ M) :
    ∑ x ∈ s, v x = ∑ k ∈ Finset.range M, (s.filter (fun x => k < v x)).card := by
  have h1 : ∀ x ∈ s, v x = ∑ k ∈ Finset.range M, if k < v x then 1 else 0 := by
    intro x hx
    rw [sum_boole, cast_id]
    have hfilt : (Finset.range M).filter (fun k => k < v x) = Finset.range (v x) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      have := hM x hx
      omega
    rw [hfilt, Finset.card_range]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_boole, cast_id]

private lemma sum_Icc_eq (k : ℕ) : ∑ d ∈ Icc 1 k, d = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext d; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp), ih]
    have h1 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
    have h2 : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
      rw [h1, add_mul_div_left _ _ (by norm_num : 0 < 2)]
    rw [show k + 1 + 1 = k + 2 by omega]
    omega

theorem OMA.solution : OMA.R_oeis_a060432_R1.H2 := by
  intro n _ D hD
  rcases hD with ⟨S, hScard, hadm, rfl⟩
  let L : List ℤ := S.sort (· ≤ ·)
  have hLlen : L.length = n + 1 := by rw [length_sort, hScard]
  have hLsorted : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hLnodup : L.Pairwise (· ≠ ·) := S.sort_nodup (· ≤ ·)
  have hLlt : L.Pairwise (· < ·) := by
    rw [pairwise_iff_getElem] at hLsorted hLnodup ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hLsorted i j hi hj hij) (hLnodup i j hi hj hij)
  let x : Fin (n + 1) → ℤ := fun i => L[i.val]'(by omega)
  have hx_mem : ∀ i : Fin (n + 1), x i ∈ S := fun i =>
    (S.mem_sort (· ≤ ·)).mp (getElem_mem _)
  have hx_strict : StrictMono x := by
    intro i j hij
    exact (pairwise_iff_getElem.mp hLlt) i.val j.val (by omega) (by omega) hij
  let g : Fin n → ℕ := fun i => (x i.succ - x i.castSucc).toNat
  have hg_pos : ∀ i : Fin n, 0 < g i := by
    intro i
    have hlt : x i.castSucc < x i.succ := hx_strict (by simp [lt_def])
    dsimp only [g]
    omega
  have hg_cast : ∀ i : Fin n, (g i : ℤ) = x i.succ - x i.castSucc := by
    intro i
    have hlt : x i.castSucc < x i.succ := hx_strict (by simp [lt_def])
    dsimp only [g]
    omega
  have htelesc : ∀ m : ℕ, (hm : m ≤ n) →
      (∑ i : Fin m, (x ⟨i.val + 1, by omega⟩ - x ⟨i.val, by omega⟩)) =
        x ⟨m, by omega⟩ - x ⟨0, by omega⟩ := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [sum_univ_castSucc]
      simp only [val_castSucc, val_last]
      rw [ih (by omega)]
      ring
  have hsum_g_le : ∑ i : Fin n, g i ≤ diameter S := by
    have hcast : ((∑ i : Fin n, g i : ℕ) : ℤ) = x ⟨n, by omega⟩ - x ⟨0, by omega⟩ := by
      rw [cast_sum]
      simp_rw [hg_cast]
      exact htelesc n le_rfl
    have hmem : (x ⟨n, by omega⟩, x ⟨0, by omega⟩) ∈ S ×ˢ S :=
      mem_product.mpr ⟨hx_mem _, hx_mem _⟩
    have hsup : (x ⟨n, by omega⟩ - x ⟨0, by omega⟩).natAbs ≤ diameter S :=
      le_sup (f := fun xy : ℤ × ℤ => (xy.1 - xy.2).natAbs) hmem
    omega
  have hcard_eq_d : ∀ d : ℕ, 0 < d → (univ.filter (fun i : Fin n => g i = d)).card ≤ d := by
    intro d hd
    refine le_trans ?_ (hadm d hd)
    refine card_le_card_of_injOn (fun i : Fin n => x i.castSucc) ?_ ?_
    · intro i hi
      simp only [mem_coe, Finset.mem_filter, mem_univ, true_and] at hi ⊢
      refine ⟨hx_mem i.castSucc, ?_⟩
      have h1 : x i.castSucc + (d : ℤ) = x i.succ := by
        have := hg_cast i
        rw [hi] at this
        linarith
      rw [h1]
      exact hx_mem i.succ
    · intro i _ j _ heq
      exact castSucc_injective n (hx_strict.injective heq)
  have hcard_le_k : ∀ k : ℕ,
      (univ.filter (fun i : Fin n => g i ≤ k)).card ≤ min n (k * (k + 1) / 2) := by
    intro k
    rw [le_min_iff]
    constructor
    · calc (univ.filter (fun i : Fin n => g i ≤ k)).card
          ≤ (univ : Finset (Fin n)).card := card_filter_le _ _
        _ = n := by simp
    · have hbi : univ.filter (fun i : Fin n => g i ≤ k) =
          (Icc 1 k).biUnion (fun d => univ.filter (fun i : Fin n => g i = d)) := by
        ext i
        simp only [Finset.mem_filter, mem_univ, true_and, mem_biUnion, mem_Icc]
        constructor
        · intro hik; exact ⟨g i, ⟨hg_pos i, hik⟩, rfl⟩
        · rintro ⟨d, ⟨_, hdk⟩, rfl⟩; exact hdk
      rw [hbi]
      calc ((Icc 1 k).biUnion (fun d => univ.filter (fun i : Fin n => g i = d))).card
          ≤ ∑ d ∈ Icc 1 k, (univ.filter (fun i : Fin n => g i = d)).card :=
            card_biUnion_le
        _ ≤ ∑ d ∈ Icc 1 k, d :=
            Finset.sum_le_sum fun d hd => hcard_eq_d d (mem_Icc.mp hd).1
        _ = k * (k + 1) / 2 := sum_Icc_eq k
  let f : ℕ → ℕ := fun i => (sqrt (8 * i + 1) + 1) / 2
  let M : ℕ := max (diameter S + 1) (n + 1)
  have hg_le_M : ∀ i ∈ (univ : Finset (Fin n)), g i ≤ M := by
    intro i _
    have hle : g i ≤ ∑ j : Fin n, g j := single_le_sum (fun _ _ => zero_le _) (mem_univ i)
    omega
  have hf_le_M : ∀ i ∈ Finset.range n, f i ≤ M := by
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    have hle : f i ≤ n := by
      rw [f_le_iff]
      have h1 : 2 * n ≤ n * (n + 1) := by nlinarith
      omega
    omega
  have hlayer_g := sum_eq_sum_card_gt univ g M hg_le_M
  have hlayer_f := sum_eq_sum_card_gt (Finset.range n) f M hf_le_M
  have ha_le_sum_g : a n ≤ ∑ i : Fin n, g i := by
    change ∑ i ∈ Finset.range n, f i ≤ ∑ i : Fin n, g i
    rw [hlayer_f, hlayer_g]
    refine Finset.sum_le_sum fun k _ => ?_
    have hcomp_f : ((Finset.range n).filter (fun i => k < f i)).card +
        ((Finset.range n).filter (fun i => f i ≤ k)).card = n := by
      have hunion : (Finset.range n).filter (fun i => k < f i) ∪
          (Finset.range n).filter (fun i => f i ≤ k) = Finset.range n := by
        ext i; simp only [mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases lt_or_ge k (f i) with hlt | hle
          · exact Or.inl ⟨h, hlt⟩
          · exact Or.inr ⟨h, hle⟩
      have hdisj : Disjoint ((Finset.range n).filter (fun i => k < f i))
          ((Finset.range n).filter (fun i => f i ≤ k)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter] at h1 h2; omega
      rw [← card_union_of_disjoint hdisj, hunion, Finset.card_range]
    have hcomp_g : (univ.filter (fun i : Fin n => k < g i)).card +
        (univ.filter (fun i : Fin n => g i ≤ k)).card = n := by
      have hunion : univ.filter (fun i : Fin n => k < g i) ∪
          univ.filter (fun i : Fin n => g i ≤ k) = univ := by
        ext i; simp only [mem_union, Finset.mem_filter, mem_univ, true_and, iff_true]
        exact lt_or_ge k (g i)
      have hdisj : Disjoint (univ.filter (fun i : Fin n => k < g i))
          (univ.filter (fun i : Fin n => g i ≤ k)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter] at h1 h2; omega
      rw [← card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hf_card : ((Finset.range n).filter (fun i => f i ≤ k)).card = min n (k * (k + 1) / 2) := by
      have hfilt : (Finset.range n).filter (fun i => f i ≤ k) = Finset.range (min n (k * (k + 1) / 2)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, f, f_le_iff]
        omega
      rw [hfilt, Finset.card_range]
    have hg_card := hcard_le_k k
    omega
  exact ha_le_sum_g.trans hsum_g_le
