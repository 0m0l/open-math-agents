import OMAReductions.R_arxiv_2403_19573_R2

-- Problem: arxiv-2403.19573.R2.H4 (order recovery for trees from principalCoeff)
-- Credit: @vidyakin

open Finset SimpleGraph OMA.S_arxiv_2403_19573

private lemma principalCoeff_le {m : ℕ} (hm : 1 ≤ m) (G : SimpleGraph (Fin m)) (d : ℕ) :
    principalCoeff G d ≤ (d + 1) ^ (m - 1) := by
  classical
  let proj : {c : G.Coloring (Fin (d + 1)) // (∑ v, (c v).val) + 1 = d} →
      (Fin (m - 1) → Fin (d + 1)) :=
    fun c i => c.1 ⟨i.val, by omega⟩
  have hinj : Function.Injective proj := by
    intro c1 c2 h
    apply Subtype.ext
    ext v
    by_cases hv : v.val < m - 1
    · have hi := congrFun h ⟨v.val, hv⟩
      exact congrArg Fin.val hi
    · have hlast : v = ⟨m - 1, by omega⟩ := Fin.ext (by have := v.isLt; simp; omega)
      rw [hlast]
      have hsum1 := c1.2
      have hsum2 := c2.2
      let rest : Finset (Fin m) := (univ : Finset (Fin m)).erase ⟨m - 1, by omega⟩
      have hsplit : ∀ (c : G.Coloring (Fin (d + 1))),
          ∑ u : Fin m, (c u).val =
            (∑ u ∈ rest, (c u).val) + (c ⟨m - 1, by omega⟩).val := by
        intro c
        rw [Finset.sum_erase_add _ _ (mem_univ _)]
      rw [hsplit c1.1] at hsum1
      rw [hsplit c2.1] at hsum2
      have heq_rest : ∑ u ∈ rest, (c1.1 u).val = ∑ u ∈ rest, (c2.1 u).val := by
        refine sum_congr rfl fun u hu => ?_
        have hne : u.val ≠ m - 1 := fun heq => (mem_erase.mp hu).1 (Fin.ext heq)
        have hlt : u.val < m - 1 := by omega
        have hi := congrFun h ⟨u.val, hlt⟩
        simpa [proj] using congrArg Fin.val hi
      omega
  have hle := Nat.card_le_card_of_injective proj hinj
  simpa [principalCoeff, Nat.card_eq_fintype_card, Fintype.card_fun] using hle

private lemma principalCoeff_ge {n : ℕ} (hn : 1 ≤ n) (H : SimpleGraph (Fin n)) (B : ℕ) :
    (B + 1) ^ (n - 1) ≤
      principalCoeff H (n * (n * B) + (∑ i : Fin n, i.val) + 1) := by
  classical
  let d : ℕ := n * (n * B) + (∑ i : Fin n, i.val) + 1
  let rest : Finset (Fin n) := (univ : Finset (Fin n)).erase ⟨n - 1, by omega⟩
  let mkVal (q : Fin (n - 1) → Fin (B + 1)) (i : Fin n) : ℕ :=
    if hi : i.val < n - 1 then n * (q ⟨i.val, hi⟩).val + i.val
    else n * (n * B - ∑ j : Fin (n - 1), (q j).val) + i.val
  have hq_sum_le : ∀ q : Fin (n - 1) → Fin (B + 1),
      ∑ j : Fin (n - 1), (q j).val ≤ n * B := by
    intro q
    calc ∑ j : Fin (n - 1), (q j).val
        ≤ ∑ _j : Fin (n - 1), B := sum_le_sum fun j _ => Nat.lt_succ_iff.mp (q j).isLt
      _ = (n - 1) * B := by simp
      _ ≤ n * B := Nat.mul_le_mul_right B (by omega)
  have hmk_sum : ∀ q : Fin (n - 1) → Fin (B + 1),
      (∑ i : Fin n, mkVal q i) + 1 = d := by
    intro q
    have hsplit : ∑ i : Fin n, mkVal q i =
        (∑ i ∈ rest, mkVal q i) + mkVal q ⟨n - 1, by omega⟩ := by
      rw [Finset.sum_erase_add _ _ (mem_univ _)]
    rw [hsplit]
    have hrest : ∑ i ∈ rest, mkVal q i =
        n * (∑ j : Fin (n - 1), (q j).val) + ∑ i ∈ rest, i.val := by
      have h1 : n * (∑ j : Fin (n - 1), (q j).val) =
          ∑ i ∈ rest, if hi : i.val < n - 1 then n * (q ⟨i.val, hi⟩).val else 0 := by
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun (i : Fin n) hi => (⟨i.val, by
            have hne : i.val ≠ n - 1 := fun h => (mem_erase.mp hi).1 (Fin.ext h)
            omega⟩ : Fin (n - 1))) ?_ ?_ ?_ ?_
        · intro i _; exact mem_univ _
        · intro i1 _ i2 _ h; exact Fin.ext (congrArg (Fin.val : Fin (n - 1) → ℕ) h)
        · intro j _
          refine ⟨⟨j.val, by omega⟩, mem_erase.mpr ⟨fun h => by
            have h1 := congrArg Fin.val h
            have h2 := j.isLt
            simp at h1; omega, mem_univ _⟩, Fin.ext rfl⟩
        · intro i hi
          have hlt : i.val < n - 1 := by
            have hne : i.val ≠ n - 1 := fun h => (mem_erase.mp hi).1 (Fin.ext h)
            omega
          simp [hlt]
      rw [h1, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hlt : i.val < n - 1 := by
        have hne : i.val ≠ n - 1 := fun h => (mem_erase.mp hi).1 (Fin.ext h)
        omega
      simp [mkVal, hlt]
    have hlast : mkVal q ⟨n - 1, by omega⟩ =
        n * (n * B - ∑ j : Fin (n - 1), (q j).val) + (n - 1) := by
      simp [mkVal]
    have hisum : ∑ i : Fin n, i.val = (∑ i ∈ rest, i.val) + (n - 1) := by
      rw [Finset.sum_erase_add _ _ (mem_univ _)]
    have hle := hq_sum_le q
    rw [hrest, hlast]
    dsimp [d]
    rw [hisum]
    have hmul : n * (∑ j : Fin (n - 1), (q j).val) +
        n * (n * B - ∑ j : Fin (n - 1), (q j).val) = n * (n * B) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hle]
    omega
  have hmk_lt : ∀ q (i : Fin n), mkVal q i < d + 1 := by
    intro q i
    have hle : mkVal q i ≤ ∑ j : Fin n, mkVal q j :=
      Finset.single_le_sum (f := fun j => mkVal q j) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hs := hmk_sum q
    omega
  have hmk_mod : ∀ q (i : Fin n), mkVal q i % n = i.val := by
    intro q i
    dsimp [mkVal]
    split_ifs <;> rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  let mkCol (q : Fin (n - 1) → Fin (B + 1)) :
      {c : H.Coloring (Fin (d + 1)) // (∑ v, (c v).val) + 1 = d} :=
    ⟨⟨fun i : Fin n => ⟨mkVal q i, hmk_lt q i⟩, fun {u v} huv heq => by
      have hmod : u.val = v.val := by
        rw [← hmk_mod q u, ← hmk_mod q v]
        exact congrArg (fun x : Fin (d + 1) => x.val % n) heq
      exact H.ne_of_adj huv (Fin.ext hmod)⟩,
     hmk_sum q⟩
  have hinj : Function.Injective mkCol := by
    intro q1 q2 h
    funext j
    have hval : mkVal q1 ⟨j.val, by omega⟩ = mkVal q2 ⟨j.val, by omega⟩ := by
      have hc := congrArg (fun x : {c : H.Coloring (Fin (d + 1)) // (∑ v, (c v).val) + 1 = d} =>
        (x.1 ⟨j.val, by omega⟩).val) h
      exact hc
    simp only [mkVal, j.isLt, dite_true, Fin.eta] at hval
    exact Fin.ext (Nat.mul_left_cancel (by omega : 0 < n) (by omega))
  have hle := Nat.card_le_card_of_injective mkCol hinj
  simpa [d, principalCoeff, Nat.card_eq_fintype_card, Fintype.card_fun] using hle

theorem OMA.solution : OMA.R_arxiv_2403_19573_R2.H4 := by
  intro m n G H hG hH heq
  have hm : 1 ≤ m := by
    have : Nonempty (Fin m) := hG.connected.nonempty
    exact Fin.pos (Classical.arbitrary (Fin m))
  have hn : 1 ≤ n := by
    have : Nonempty (Fin n) := hH.connected.nonempty
    exact Fin.pos (Classical.arbitrary (Fin n))
  have hnot_lt : ∀ {a b : ℕ} (Ga : SimpleGraph (Fin a)) (Gb : SimpleGraph (Fin b)),
      1 ≤ a → 1 ≤ b → (∀ d, principalCoeff Ga d = principalCoeff Gb d) → ¬ a < b := by
    intro a b Ga Gb ha hb hab hlt
    let C : ℕ := b * b + 3
    let B : ℕ := C ^ (a - 1)
    let d : ℕ := b * (b * B) + (∑ i : Fin b, i.val) + 1
    have hsum_i : ∑ i : Fin b, i.val ≤ b * b := by
      calc ∑ i : Fin b, i.val ≤ ∑ _i : Fin b, b := sum_le_sum fun i _ => le_of_lt i.isLt
        _ = b * b := by simp
    have hd_le : d + 1 ≤ C * (B + 1) := by
      dsimp [d, C]
      nlinarith
    have hupper : principalCoeff Ga d ≤ (C * (B + 1)) ^ (a - 1) :=
      (principalCoeff_le ha Ga d).trans (Nat.pow_le_pow_left hd_le (a - 1))
    have hlower : (B + 1) ^ (b - 1) ≤ principalCoeff Gb d :=
      principalCoeff_ge hb Gb B
    rw [hab d] at hupper
    have htrans : (B + 1) ^ (b - 1) ≤ C ^ (a - 1) * (B + 1) ^ (a - 1) := by
      rw [← mul_pow]
      exact hlower.trans hupper
    have hpow_le : (B + 1) * (B + 1) ^ (a - 1) ≤ (B + 1) ^ (b - 1) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (Nat.succ_pos B) (by omega)
    have hlt_strict : C ^ (a - 1) * (B + 1) ^ (a - 1) < (B + 1) * (B + 1) ^ (a - 1) :=
      Nat.mul_lt_mul_of_pos_right (by dsimp [B]; omega) (Nat.pow_pos (Nat.succ_pos B))
    omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hnot_lt G H hm hn heq hlt
  · exact hnot_lt H G hn hm (fun d => (heq d).symm) hgt
