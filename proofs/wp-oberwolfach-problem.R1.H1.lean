import OMAReductions.R_wp_oberwolfach_problem_R1

-- Credit: @jaltez

namespace OMA.P_wp_oberwolfach_problem_R1_H1

open OMA.S_wp_oberwolfach_problem

private def cycAdj (k : ℕ) (i j : Fin k) : Prop :=
  (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val

private noncomputable def nextVert {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (prev cur : V) : V :=
  if h : ((H.neighborFinset cur).erase prev).Nonempty then h.choose else cur

private theorem nextVert_spec {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdeg : ∀ v : V, H.degree v = 2) {prev cur : V} (hadj : H.Adj prev cur) :
    H.Adj cur (nextVert H prev cur) ∧
    nextVert H prev cur ≠ prev ∧
    ∀ w : V, H.Adj cur w → w = prev ∨ w = nextVert H prev cur := by
  have hmem : prev ∈ H.neighborFinset cur := (H.mem_neighborFinset cur prev).mpr hadj.symm
  have hcard : ((H.neighborFinset cur).erase prev).card = 1 := by
    rw [Finset.card_erase_of_mem hmem, H.card_neighborFinset_eq_degree, hdeg cur]
  have hne : ((H.neighborFinset cur).erase prev).Nonempty := Finset.card_pos.mp (by omega)
  have hchomem : nextVert H prev cur ∈ (H.neighborFinset cur).erase prev := by
    unfold nextVert
    rw [dif_pos hne]
    exact hne.choose_spec
  have hcho := hchomem
  rw [Finset.mem_erase, H.mem_neighborFinset] at hcho
  refine ⟨hcho.2, hcho.1, fun w hw => ?_⟩
  by_cases hwp : w = prev
  · left; exact hwp
  · right
    have hwmem : w ∈ (H.neighborFinset cur).erase prev :=
      Finset.mem_erase.mpr ⟨hwp, (H.mem_neighborFinset cur w).mpr hw⟩
    exact Finset.card_le_one.mp (by omega : ((H.neighborFinset cur).erase prev).card ≤ 1)
      w hwmem _ hchomem

private noncomputable def walkPair {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v0 v1 : V) : ℕ → V × V
  | 0 => (v0, v1)
  | t + 1 =>
    let p := walkPair H v0 v1 t
    (p.2, nextVert H p.1 p.2)

private theorem walkPair_adj {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdeg : ∀ v : V, H.degree v = 2) {v0 v1 : V} (h01 : H.Adj v0 v1) :
    ∀ t : ℕ, H.Adj (walkPair H v0 v1 t).1 (walkPair H v0 v1 t).2
  | 0 => h01
  | t + 1 => (nextVert_spec H hdeg (walkPair_adj H hdeg h01 t)).1

private theorem connected_two_reg_iso_cycle
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hconn : H.Connected) (hdeg : ∀ v : V, H.degree v = 2) :
    3 ≤ Fintype.card V ∧
    ∃ e : Fin (Fintype.card V) ≃ V,
      ∀ i j : Fin (Fintype.card V), H.Adj (e i) (e j) ↔ cycAdj (Fintype.card V) i j := by
  classical
  obtain ⟨v0⟩ := hconn.nonempty
  have hne0 : (H.neighborFinset v0).Nonempty := by
    rw [← Finset.card_pos, H.card_neighborFinset_eq_degree, hdeg v0]
    omega
  obtain ⟨v1, hv1⟩ := hne0
  have h01 : H.Adj v0 v1 := (H.mem_neighborFinset v0 v1).mp hv1
  have hcard3 : 3 ≤ Fintype.card V := by
    have hnotin : v0 ∉ H.neighborFinset v0 := by
      rw [H.mem_neighborFinset]
      exact H.loopless.irrefl v0
    have hsub : (insert v0 (H.neighborFinset v0)).card ≤ Fintype.card V :=
      Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem hnotin, H.card_neighborFinset_eq_degree, hdeg v0] at hsub
    exact hsub
  let f : ℕ → V := fun t => (walkPair H v0 v1 t).1
  have hf_snd : ∀ t : ℕ, (walkPair H v0 v1 t).2 = f (t + 1) := fun _ => rfl
  have hf_adj : ∀ t : ℕ, H.Adj (f t) (f (t + 1)) := fun t => by
    have h := walkPair_adj H hdeg h01 t
    rwa [hf_snd] at h
  have hf_ne2 : ∀ t : ℕ, f (t + 2) ≠ f t := fun t =>
    (nextVert_spec H hdeg (walkPair_adj H hdeg h01 t)).2.1
  have hf_nbrs : ∀ t : ℕ, ∀ w : V, H.Adj (f (t + 1)) w → w = f t ∨ w = f (t + 2) := fun t w hw =>
    (nextVert_spec H hdeg (walkPair_adj H hdeg h01 t)).2.2 w hw
  have hex_rep : ∃ j : ℕ, ∃ i < j, f i = f j := by
    have hlt : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
    obtain ⟨a, b, hab, hfab⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun x : Fin (Fintype.card V + 1) => f x.val) hlt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
    · exact ⟨b.val, a.val, h, hfab⟩
    · exact ⟨a.val, b.val, h, hfab.symm⟩
  let L : ℕ := Nat.find hex_rep
  have hL_spec : ∃ i < L, f i = f L := Nat.find_spec hex_rep
  have hL_min : ∀ j < L, ∀ i < j, f i ≠ f j := fun j hj i hij hEq =>
    Nat.find_min hex_rep hj ⟨i, hij, hEq⟩
  obtain ⟨i0, hi0_lt, hi0_eq⟩ := hL_spec
  have hi0_zero : i0 = 0 := by
    by_contra hne0
    obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne0
    obtain ⟨L', hL'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
    have hL'adj : H.Adj (f (i' + 1)) (f L') := by
      rw [hi0_eq, hL']
      exact (hf_adj L').symm
    rcases hf_nbrs i' (f L') hL'adj with h1 | h2
    · exact hL_min L' (by omega) i' (by omega) h1.symm
    · have hne1 : L' ≠ i' + 1 := by
        intro heq
        rw [heq] at h2
        exact (hf_adj (i' + 1)).ne h2
      by_cases hgt : i' + 2 < L'
      · exact hL_min L' (by omega) (i' + 2) hgt h2.symm
      · have heq2 : L' = i' + 2 := by omega
        rw [hL', heq2] at hi0_eq
        exact hf_ne2 (i' + 1) hi0_eq.symm
  subst hi0_zero
  have hL_ge3 : 3 ≤ L := by
    have h1 : L ≠ 0 := by omega
    have h2 : L ≠ 1 := by
      intro h; rw [h] at hi0_eq; exact (hf_adj 0).ne hi0_eq
    have h3 : L ≠ 2 := by
      intro h; rw [h] at hi0_eq; exact hf_ne2 0 hi0_eq.symm
    omega
  have hf_inj : ∀ a b : Fin L, f a.val = f b.val → a = b := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hL_min b.val b.isLt a.val h hab
    · exact hL_min a.val a.isLt b.val h hab.symm
  have hf0_nbrs : ∀ w : V, H.Adj (f 0) w → w = f 1 ∨ w = f (L - 1) := by
    intro w hw
    have ha1 : H.Adj (f 0) (f 1) := hf_adj 0
    have ha2 : H.Adj (f 0) (f (L - 1)) := by
      rw [hi0_eq, show L = (L - 1) + 1 by omega]
      exact (hf_adj (L - 1)).symm
    have hne12 : f 1 ≠ f (L - 1) := by
      intro heq
      have hfin : (⟨1, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ := hf_inj _ _ heq
      have : (1 : ℕ) = L - 1 := congrArg Fin.val hfin
      omega
    have hmem : ∀ u, H.Adj (f 0) u → u ∈ H.neighborFinset (f 0) :=
      fun u hu => (H.mem_neighborFinset (f 0) u).mpr hu
    have hsub : ({f 1, f (L - 1)} : Finset V) ⊆ H.neighborFinset (f 0) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hmem _ ha1
      · exact hmem _ ha2
    have hcard_eq : ({f 1, f (L - 1)} : Finset V).card = (H.neighborFinset (f 0)).card := by
      rw [Finset.card_pair hne12, H.card_neighborFinset_eq_degree, hdeg (f 0)]
    have heq_set := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    have hw_mem : w ∈ ({f 1, f (L - 1)} : Finset V) := by
      rw [heq_set]; exact hmem w hw
    simpa using hw_mem
  have hf_closed : ∀ a : Fin L, ∀ w : V, H.Adj (f a.val) w → ∃ b : Fin L, f b.val = w := by
    intro a w hw
    by_cases ha0 : a.val = 0
    · rw [ha0] at hw
      rcases hf0_nbrs w hw with rfl | rfl
      · exact ⟨⟨1, by omega⟩, rfl⟩
      · exact ⟨⟨L - 1, by omega⟩, rfl⟩
    · obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero ha0
      rw [ha'] at hw
      rcases hf_nbrs a' w hw with rfl | rfl
      · exact ⟨⟨a', by omega⟩, rfl⟩
      · by_cases hlast : a' + 2 = L
        · exact ⟨⟨0, by omega⟩, by rw [hi0_eq, hlast]⟩
        · exact ⟨⟨a' + 2, by omega⟩, rfl⟩
  have hf_surj : Function.Surjective (fun a : Fin L => f a.val) := by
    intro w
    obtain ⟨p⟩ := hconn (f 0) w
    have hwalk : ∀ {u v : V}, H.Walk u v → (∃ a : Fin L, f a.val = u) → ∃ b : Fin L, f b.val = v := by
      intro u v p
      induction p with
      | nil => intro hu; exact hu
      | cons hadj _ ih =>
        intro ⟨a, ha⟩
        subst ha
        exact ih (hf_closed a _ hadj)
    exact hwalk p ⟨⟨0, by omega⟩, rfl⟩
  let eL : Fin L ≃ V := Equiv.ofBijective (fun a : Fin L => f a.val) ⟨hf_inj, hf_surj⟩
  have hcard_eq : L = Fintype.card V := by
    simpa using Fintype.card_congr eL
  let e : Fin (Fintype.card V) ≃ V := (finCongr hcard_eq.symm).trans eL
  refine ⟨hcard3, e, fun i j => ?_⟩
  have hstep : ∀ a : Fin L, H.Adj (f a.val) (f ((a.val + 1) % L)) := by
    intro a
    by_cases hlast : a.val + 1 = L
    · rw [hlast, Nat.mod_self, hi0_eq]
      have h := hf_adj a.val
      rwa [hlast] at h
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact hf_adj a.val
  have he_val : ∀ x : Fin (Fintype.card V), e x = f (x.cast hcard_eq.symm).val := fun _ => rfl
  have hcyc_cast : cycAdj (Fintype.card V) i j ↔
      cycAdj L (i.cast hcard_eq.symm) (j.cast hcard_eq.symm) := by
    unfold cycAdj
    simp [hcard_eq]
  rw [he_val, he_val, hcyc_cast]
  set ai : Fin L := i.cast hcard_eq.symm
  set aj : Fin L := j.cast hcard_eq.symm
  constructor
  · intro hadj
    unfold cycAdj
    by_cases ha0 : ai.val = 0
    · rw [ha0] at hadj
      rcases hf0_nbrs (f aj.val) hadj with h1 | h2
      · left
        have := congrArg Fin.val (hf_inj aj ⟨1, by omega⟩ h1)
        dsimp at this
        rw [ha0, this]
        exact Nat.mod_eq_of_lt (by omega)
      · right
        have := congrArg Fin.val (hf_inj aj ⟨L - 1, by omega⟩ h2)
        dsimp at this
        rw [ha0, this, show L - 1 + 1 = L by omega, Nat.mod_self]
    · obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero ha0
      rw [ha'] at hadj
      rcases hf_nbrs a' (f aj.val) hadj with h1 | h2
      · right
        have := congrArg Fin.val (hf_inj aj ⟨a', by omega⟩ h1)
        dsimp at this
        rw [this, ha']
        exact Nat.mod_eq_of_lt (by omega)
      · left
        by_cases hlast : a' + 2 = L
        · have h0 : f aj.val = f 0 := by rw [h2, hlast, ← hi0_eq]
          have := congrArg Fin.val (hf_inj aj ⟨0, by omega⟩ h0)
          dsimp at this
          rw [ha', hlast, Nat.mod_self, this]
        · have := congrArg Fin.val (hf_inj aj ⟨a' + 2, by omega⟩ h2)
          dsimp at this
          rw [ha', this]
          exact Nat.mod_eq_of_lt (by omega)
  · intro hcyc
    rcases hcyc with h1 | h2
    · rw [← h1]; exact hstep ai
    · rw [← h2]; exact (hstep aj).symm

-- Part 2: Walecki's Hamiltonian cycle decomposition of K_{2m+1}

private def waleckiFwd (m : ℕ) (k : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
  if h1 : k.val = 2 * m then ⟨2 * m, by omega⟩
  else if h2 : k.val = 0 then ⟨0, by omega⟩
  else if h3 : k.val % 2 = 1 then ⟨(k.val + 1) / 2, by have := k.isLt; omega⟩
  else ⟨2 * m - k.val / 2, by have := k.isLt; omega⟩

private def waleckiInv (m : ℕ) (x : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
  if h1 : x.val = 2 * m then ⟨2 * m, by omega⟩
  else if h2 : x.val = 0 then ⟨0, by omega⟩
  else if h3 : x.val ≤ m then ⟨2 * x.val - 1, by omega⟩
  else ⟨2 * (2 * m - x.val), by have := x.isLt; omega⟩

private def waleckiBase (m : ℕ) : Equiv.Perm (Fin (2 * m + 1)) where
  toFun := waleckiFwd m
  invFun := waleckiInv m
  left_inv k := by
    apply Fin.ext; unfold waleckiFwd waleckiInv; have := k.isLt; grind
  right_inv x := by
    apply Fin.ext; unfold waleckiFwd waleckiInv; have := x.isLt; grind

private def rotFwd (m : ℕ) (i : Fin m) (v : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
  if h1 : v.val = 2 * m then ⟨2 * m, by omega⟩
  else if h2 : v.val + i.val < 2 * m then ⟨v.val + i.val, by omega⟩
  else ⟨v.val + i.val - 2 * m, by have := v.isLt; have := i.isLt; omega⟩

private def rotInv (m : ℕ) (i : Fin m) (v : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
  if h1 : v.val = 2 * m then ⟨2 * m, by omega⟩
  else if h2 : i.val ≤ v.val then ⟨v.val - i.val, by have := v.isLt; omega⟩
  else ⟨v.val + 2 * m - i.val, by have := v.isLt; have := i.isLt; omega⟩

private def waleckiRot (m : ℕ) (i : Fin m) : Equiv.Perm (Fin (2 * m + 1)) where
  toFun := rotFwd m i
  invFun := rotInv m i
  left_inv v := by
    apply Fin.ext; unfold rotFwd rotInv; have := v.isLt; have := i.isLt; grind
  right_inv v := by
    apply Fin.ext; unfold rotFwd rotInv; have := v.isLt; have := i.isLt; grind

private theorem cycAdj_iff_linear {k : ℕ} (x y : Fin k) :
    cycAdj k x y ↔
      (x.val + 1 = y.val) ∨ (x.val + 1 = k ∧ y.val = 0) ∨
      (y.val + 1 = x.val) ∨ (y.val + 1 = k ∧ x.val = 0) := by
  unfold cycAdj
  have hx := x.isLt
  have hy := y.isLt
  have hxm : (x.val + 1) % k = if x.val + 1 = k then 0 else x.val + 1 := by
    by_cases h : x.val + 1 = k
    · rw [if_pos h, h, Nat.mod_self]
    · rw [if_neg h]; exact Nat.mod_eq_of_lt (by omega)
  have hym : (y.val + 1) % k = if y.val + 1 = k then 0 else y.val + 1 := by
    by_cases h : y.val + 1 = k
    · rw [if_pos h, h, Nat.mod_self]
    · rw [if_neg h]; exact Nat.mod_eq_of_lt (by omega)
  rw [hxm, hym]
  grind

private theorem walecki_base_adj {m : ℕ} (hm : 1 ≤ m) (a b : Fin (2 * m + 1)) :
    cycAdj (2 * m + 1) (waleckiInv m a) (waleckiInv m b) ↔
      (a.val = 2 * m ∧ (b.val = 0 ∨ b.val = m)) ∨
      (b.val = 2 * m ∧ (a.val = 0 ∨ a.val = m)) ∨
      (a.val < 2 * m ∧ b.val < 2 * m ∧ a.val ≠ b.val ∧
        (a.val + b.val = 1 ∨ a.val + b.val = 2 * m ∨ a.val + b.val = 2 * m + 1)) := by
  rw [cycAdj_iff_linear]
  unfold waleckiInv
  have ha := a.isLt
  have hb := b.isLt
  by_cases ha1 : a.val = 2 * m <;> by_cases ha2 : a.val = 0 <;> by_cases ha3 : a.val ≤ m <;>
  by_cases hb1 : b.val = 2 * m <;> by_cases hb2 : b.val = 0 <;> by_cases hb3 : b.val ≤ m <;>
    simp only [ha1, ha2, ha3, hb1, hb2, hb3, dite_true, dite_false, Fin.val_mk] <;> grind

private theorem walecki_decomp (m : ℕ) (hm : 1 ≤ m) :
    ∃ σ : Fin m → Equiv.Perm (Fin (2 * m + 1)),
      ∀ u v : Fin (2 * m + 1), u ≠ v →
        ∃! i : Fin m, cycAdj (2 * m + 1) ((σ i).symm u) ((σ i).symm v) := by
  refine ⟨fun i => (waleckiBase m).trans (waleckiRot m i), fun u v huv => ?_⟩
  have huv_val : u.val ≠ v.val := Fin.val_ne_of_ne huv
  have hcond : ∀ i : Fin m,
      cycAdj (2 * m + 1)
        (((waleckiBase m).trans (waleckiRot m i)).symm u)
        (((waleckiBase m).trans (waleckiRot m i)).symm v) ↔
      (u.val = 2 * m ∧ (v.val = i.val ∨ v.val = i.val + m)) ∨
      (v.val = 2 * m ∧ (u.val = i.val ∨ u.val = i.val + m)) ∨
      (u.val < 2 * m ∧ v.val < 2 * m ∧
        (u.val + v.val = 2 * i.val ∨ u.val + v.val = 2 * i.val + 1 ∨
         u.val + v.val = 2 * m + 2 * i.val ∨ u.val + v.val = 2 * m + 2 * i.val + 1)) := by
    intro i
    change cycAdj (2 * m + 1)
      (waleckiInv m (rotInv m i u))
      (waleckiInv m (rotInv m i v)) ↔ _
    rw [walecki_base_adj hm]
    unfold rotInv
    have hu := u.isLt; have hv := v.isLt; have hi := i.isLt
    by_cases hu1 : u.val = 2 * m <;> by_cases hu2 : i.val ≤ u.val <;>
    by_cases hv1 : v.val = 2 * m <;> by_cases hv2 : i.val ≤ v.val <;>
      simp only [hu1, hu2, hv1, hv2, dite_true, dite_false, Fin.val_mk] <;> grind
  by_cases hu : u.val = 2 * m
  · have hv : v.val < 2 * m := by omega
    refine ⟨⟨if v.val < m then v.val else v.val - m, by split_ifs <;> omega⟩, ?_, ?_⟩
    · dsimp only; rw [hcond]; dsimp; split_ifs <;> omega
    · intro j hj; dsimp only at hj; rw [hcond] at hj; ext; dsimp; have := j.isLt; split_ifs <;> omega
  · by_cases hv : v.val = 2 * m
    · have hu' : u.val < 2 * m := by omega
      refine ⟨⟨if u.val < m then u.val else u.val - m, by split_ifs <;> omega⟩, ?_, ?_⟩
      · dsimp only; rw [hcond]; dsimp; split_ifs <;> omega
      · intro j hj; dsimp only at hj; rw [hcond] at hj; ext; dsimp; have := j.isLt; split_ifs <;> omega
    · have hu' : u.val < 2 * m := by omega
      have hv' : v.val < 2 * m := by omega
      let idx : ℕ := if u.val + v.val < 2 * m then (u.val + v.val) / 2
                     else (u.val + v.val - 2 * m) / 2
      refine ⟨⟨idx, by dsimp [idx]; split_ifs <;> omega⟩, ?_, ?_⟩
      · dsimp only; rw [hcond]; dsimp [idx]; split_ifs <;> omega
      · intro j hj; dsimp only at hj; rw [hcond] at hj; ext; dsimp [idx]; have := j.isLt; split_ifs <;> omega

-- Part 3: Prime-power uniform p-cycle decomposition via (Fin (r'+1) -> ZMod p)

private theorem zmod_val_neg_of_ne_zero {p : ℕ} [NeZero p] {c : ZMod p} (hc : c ≠ 0) :
    (-c).val = p - c.val := by
  have h1 : (-c + c).val = 0 := by simp
  rw [ZMod.val_add] at h1
  have hc_pos : 0 < c.val := Nat.pos_of_ne_zero (fun h => hc ((ZMod.val_eq_zero c).mp h))
  have hc_lt : c.val < p := c.val_lt
  have hnc_lt : (-c).val < p := (-c).val_lt
  have hsum : (-c).val + c.val < 2 * p := by omega
  have hdiv : p ∣ (-c).val + c.val := Nat.dvd_of_mod_eq_zero h1
  obtain ⟨k, hk⟩ := hdiv
  have hk1 : k = 1 := by nlinarith
  rw [hk1, mul_one] at hk
  omega

private def isHalfDir {p r : ℕ} (d : Fin r → ZMod p) : Prop :=
  ∃ k : Fin r, d k ≠ 0 ∧ (∀ j : Fin r, j < k → d j = 0) ∧ (d k).val ≤ (p - 1) / 2

private theorem halfDir_ne_zero {p r : ℕ} {d : Fin r → ZMod p} (hd : isHalfDir d) : d ≠ 0 := by
  obtain ⟨k, hk, _, _⟩ := hd
  intro h
  exact hk (by simp [h])

private theorem halfDir_xor_neg {p r : ℕ} [NeZero p] (hodd : Odd p)
    {w : Fin r → ZMod p} (hw : w ≠ 0) :
    (isHalfDir w ∧ ¬ isHalfDir (-w)) ∨ (¬ isHalfDir w ∧ isHalfDir (-w)) := by
  classical
  have hne : (Finset.univ.filter (fun j : Fin r => w j ≠ 0)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hw
    ext j
    simp only [Pi.zero_apply]
    by_contra hj
    have : j ∈ Finset.univ.filter (fun j : Fin r => w j ≠ 0) := by simp [hj]
    rw [h] at this
    exact Finset.notMem_empty j this
  let k := (Finset.univ.filter (fun j : Fin r => w j ≠ 0)).min' hne
  have hk_mem : k ∈ Finset.univ.filter (fun j : Fin r => w j ≠ 0) := Finset.min'_mem _ hne
  have hk_ne : w k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
  have hk_min : ∀ j : Fin r, j < k → w j = 0 := by
    intro j hj
    by_contra hne_j
    have hmem_j : j ∈ Finset.univ.filter (fun j : Fin r => w j ≠ 0) := by simp [hne_j]
    have hle : k ≤ j := Finset.min'_le _ j hmem_j
    exact not_lt_of_ge hle hj
  have hk_uniq : ∀ k' : Fin r, w k' ≠ 0 → (∀ j : Fin r, j < k' → w j = 0) → k' = k := by
    intro k' hk' hmin'
    rcases lt_trichotomy k' k with h | h | h
    · exact False.elim (hk' (hk_min k' h))
    · exact h
    · exact False.elim (hk_ne (hmin' k h))
  have hneg_val : (-w k).val = p - (w k).val := zmod_val_neg_of_ne_zero hk_ne
  have hwk_pos : 0 < (w k).val := Nat.pos_of_ne_zero (fun h => hk_ne ((ZMod.val_eq_zero _).mp h))
  have hwk_lt : (w k).val < p := (w k).val_lt
  obtain ⟨q, hq⟩ := hodd
  by_cases hle : (w k).val ≤ (p - 1) / 2
  · left
    refine ⟨⟨k, hk_ne, hk_min, hle⟩, ?_⟩
    rintro ⟨k', hk', hmin', hle'⟩
    have hk'eq : k' = k := hk_uniq k' (by simpa using hk') (fun j hj => by simpa using hmin' j hj)
    subst hk'eq
    change (-w k).val ≤ (p - 1) / 2 at hle'
    omega
  · right
    refine ⟨?_, ⟨k, by simpa using hk_ne, fun j hj => by simp [hk_min j hj], ?_⟩⟩
    · rintro ⟨k', hk', hmin', hle'⟩
      have hk'eq : k' = k := hk_uniq k' hk' hmin'
      subst hk'eq
      exact hle hle'
    · change (-w k).val ≤ (p - 1) / 2
      omega

private noncomputable def zmodEquivFin (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun t := (t.val : ZMod p)
  invFun z := ⟨z.val, z.val_lt⟩
  left_inv t := by
    ext
    dsimp
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt t.isLt]
  right_inv z := ZMod.natCast_zmod_val z

private theorem zmod_add_one_iff {p : ℕ} [NeZero p] (a b : ZMod p) :
    b = a + 1 ↔ (a.val + 1) % p = b.val := by
  have h1 : (1 : ZMod p).val = 1 % p := by
    simpa using ZMod.val_natCast p 1
  constructor
  · intro h
    subst h
    rw [ZMod.val_add, h1, Nat.add_mod_mod]
  · intro h
    apply ZMod.val_injective
    rw [ZMod.val_add, h1, Nat.add_mod_mod, h]

private theorem card_coord_zero {p r' : ℕ} [NeZero p] (k : Fin (r' + 1)) :
    Nonempty (Fin (p ^ r') ≃ {x : Fin (r' + 1) → ZMod p // x k = 0}) := by
  classical
  let Sk := {x : Fin (r' + 1) → ZMod p // x k = 0}
  let eSkFun : (Fin r' → ZMod p) ≃ Sk :=
    { toFun := fun f =>
        ⟨k.insertNth (α := fun _ => ZMod p) 0 f,
         Fin.insertNth_apply_same (α := fun _ => ZMod p) k 0 f⟩
      invFun := fun x i => x.1 (k.succAbove i)
      left_inv := fun f => by
        ext i
        exact Fin.insertNth_apply_succAbove (α := fun _ => ZMod p) k 0 f i
      right_inv := fun x => by
        apply Subtype.ext
        ext j
        dsimp only
        refine Fin.succAboveCases k ?_ (fun i => ?_) j
        · exact (Fin.insertNth_apply_same (α := fun _ => ZMod p) k 0 (fun i => x.1 (k.succAbove i))).trans x.2.symm
        · exact Fin.insertNth_apply_succAbove (α := fun _ => ZMod p) k 0 (fun i => x.1 (k.succAbove i)) i }
  have hcardSk : Fintype.card Sk = p ^ r' := by
    rw [← Fintype.card_congr eSkFun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact ⟨(Fintype.equivFinOfCardEq hcardSk).symm⟩

private theorem stepGraph_diff {p r' : ℕ} [Fact p.Prime]
    {d : Fin (r' + 1) → ZMod p} {k : Fin (r' + 1)} (hk : d k ≠ 0)
    (x y : {x : Fin (r' + 1) → ZMod p // x k = 0}) (a b : ZMod p) :
    (fun j => y.1 j + b * d j) - (fun j => x.1 j + a * d j) = d ↔ x = y ∧ b = a + 1 := by
  constructor
  · intro h
    have hk_eq := congrFun h k
    simp only [Pi.sub_apply, x.2, y.2, zero_add] at hk_eq
    have hba : (b - a - 1) * d k = 0 := by
      have : (b - a - 1) * d k = (b * d k - a * d k) - d k := by ring
      rw [this, hk_eq, sub_self]
    have hba0 : b - a - 1 = 0 := (mul_eq_zero.mp hba).resolve_right hk
    have hb : b = a + 1 := by
      have : b = (b - a - 1) + (a + 1) := by ring
      rw [this, hba0, zero_add]
    refine ⟨?_, hb⟩
    apply Subtype.ext
    ext j
    have hj := congrFun h j
    simp only [Pi.sub_apply, hb] at hj
    have : y.1 j - x.1 j = 0 := by
      have h1 : y.1 j - x.1 j = (y.1 j + (a + 1) * d j - (x.1 j + a * d j)) - d j := by ring
      rw [h1, hj, sub_self]
    exact (sub_eq_zero.mp this).symm
  · rintro ⟨rfl, rfl⟩
    ext j
    simp only [Pi.sub_apply]
    ring

private theorem stepGraphEquiv {p r' : ℕ} [Fact p.Prime]
    (d : Fin (r' + 1) → ZMod p) (hd : d ≠ 0) :
    ∃ ψ : Fin (p ^ r') × Fin p ≃ (Fin (r' + 1) → ZMod p),
      ∀ u v : Fin (r' + 1) → ZMod p,
        ((ψ.symm u).1 = (ψ.symm v).1 ∧ cycAdj p (ψ.symm u).2 (ψ.symm v).2) ↔
          (v - u = d ∨ u - v = d) := by
  have hex : ∃ k : Fin (r' + 1), d k ≠ 0 := by
    by_contra h
    push Not at h
    exact hd (funext h)
  obtain ⟨k, hk⟩ := hex
  let Sk := {x : Fin (r' + 1) → ZMod p // x k = 0}
  obtain ⟨eSk⟩ := card_coord_zero (p := p) (r' := r') k
  let phiD : Sk × ZMod p ≃ (Fin (r' + 1) → ZMod p) :=
    { toFun := fun xt j => xt.1.1 j + xt.2 * d j
      invFun := fun y =>
        (⟨fun j => y j - (y k * (d k)⁻¹) * d j, by
          dsimp only
          rw [mul_assoc, inv_mul_cancel₀ hk, mul_one, sub_self]⟩,
         y k * (d k)⁻¹)
      left_inv := fun ⟨⟨x, hx⟩, t⟩ => by
        have ht : (x k + t * d k) * (d k)⁻¹ = t := by
          rw [hx, zero_add, mul_assoc, mul_inv_cancel₀ hk, mul_one]
        apply Prod.ext
        · apply Subtype.ext
          ext j
          dsimp only
          rw [ht, add_sub_cancel_right]
        · exact ht
      right_inv := fun y => by
        ext j
        exact sub_add_cancel _ _ }
  let ψ : Fin (p ^ r') × Fin p ≃ (Fin (r' + 1) → ZMod p) :=
    (Equiv.prodCongr eSk (zmodEquivFin p)).trans phiD
  refine ⟨ψ, fun u v => ?_⟩
  set pu := phiD.symm u
  set pv := phiD.symm v
  have hu : u = fun j => pu.1.1 j + pu.2 * d j := (phiD.apply_symm_apply u).symm
  have hv : v = fun j => pv.1.1 j + pv.2 * d j := (phiD.apply_symm_apply v).symm
  have h1 : (ψ.symm u).1 = (ψ.symm v).1 ↔ pu.1 = pv.1 := by
    change eSk.symm pu.1 = eSk.symm pv.1 ↔ pu.1 = pv.1
    exact eSk.symm.injective.eq_iff
  have h2 : cycAdj p (ψ.symm u).2 (ψ.symm v).2 ↔ pv.2 = pu.2 + 1 ∨ pu.2 = pv.2 + 1 := by
    change cycAdj p ((zmodEquivFin p).symm pu.2) ((zmodEquivFin p).symm pv.2) ↔ _
    unfold cycAdj zmodEquivFin
    dsimp
    rw [← zmod_add_one_iff pu.2 pv.2, ← zmod_add_one_iff pv.2 pu.2]
  rw [h1, h2]
  have hvu : v - u = d ↔ pu.1 = pv.1 ∧ pv.2 = pu.2 + 1 := by
    rw [hu, hv]; exact stepGraph_diff hk pu.1 pv.1 pu.2 pv.2
  have huv : u - v = d ↔ pv.1 = pu.1 ∧ pu.2 = pv.2 + 1 := by
    rw [hu, hv]; exact stepGraph_diff hk pv.1 pu.1 pv.2 pu.2
  rw [hvu, huv]
  tauto

private theorem comp_ec_left_inv {n p : ℕ} {G : SimpleGraph (Fin n)}
    (ec : ∀ c : G.ConnectedComponent, Fin p ≃ c.supp)
    (c : G.ConnectedComponent) (t : Fin p) :
    (ec (G.connectedComponentMk (ec c t).1)).symm ⟨(ec c t).1, rfl⟩ = t := by
  have h : G.connectedComponentMk (ec c t).1 = c := (ec c t).2
  generalize hx : (ec c t).1 = x at h ⊢
  have hsub : (⟨x, h⟩ : c.supp) = ec c t := Subtype.ext hx.symm
  cases h
  rw [hsub]
  exact (ec _).symm_apply_apply t

private theorem prime_power_decomp {n p r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r) (hn : n = p ^ r)
    (hdeg : ∀ v, G.degree v = 2)
    (hcomp : ∀ c ∈ componentSizes G, c = p) :
    ∃ (m : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
      ∀ u v : Fin n, u ≠ v → ∃! i : Fin m, G.Adj ((σ i).symm u) ((σ i).symm v) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hcs_size : ∀ c : G.ConnectedComponent, Fintype.card c.supp = p := by
    intro c
    have hmem : c.supp.ncard ∈ componentSizes G := by
      unfold componentSizes
      simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
      exact ⟨c, rfl⟩
    have hnc : c.supp.ncard = p := hcomp _ hmem
    rw [← hnc, Set.ncard_eq_toFinset_card' c.supp]
    simp
  have hcomp_iso : ∀ c : G.ConnectedComponent,
      ∃ ec : Fin p ≃ c.supp, ∀ i j : Fin p, G.Adj (ec i).1 (ec j).1 ↔ cycAdj p i j := by
    intro c
    have : Nonempty c.supp := Fintype.card_pos_iff.mp (by rw [hcs_size c]; exact hp.pos)
    let Hc : SimpleGraph c.supp := G.induce c.supp
    have hHc_conn : Hc.Connected := by
      refine SimpleGraph.Connected.mk (fun u v => ?_)
      have hreach : G.Reachable u.1 v.1 := by
        rw [← SimpleGraph.ConnectedComponent.eq]
        exact (SimpleGraph.ConnectedComponent.mem_supp_iff c u.1).mp u.2 |>.trans
          ((SimpleGraph.ConnectedComponent.mem_supp_iff c v.1).mp v.2).symm
      obtain ⟨w⟩ := hreach
      have hlift : ∀ {x y : Fin n} (p : G.Walk x y) (hx : x ∈ c.supp) (hy : y ∈ c.supp),
          Hc.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y p
        induction p with
        | nil => intro hx _; exact SimpleGraph.Reachable.refl _
        | @cons x y z hadj rest ih =>
          intro hx hz
          have hy : y ∈ c.supp := (SimpleGraph.ConnectedComponent.mem_supp_congr_adj c hadj).mp hx
          exact SimpleGraph.Reachable.trans
            (SimpleGraph.Adj.reachable (G := Hc) (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hadj)
            (ih hy hz)
      exact hlift w u.2 v.2
    have hHc_deg : ∀ v : c.supp, Hc.degree v = 2 := by
      intro v
      rw [← Hc.card_neighborFinset_eq_degree]
      have hbij : (Hc.neighborFinset v).card = (G.neighborFinset v.1).card := by
        refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
        · intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw ⊢
          exact hw
        · intro w1 _ w2 _ heq
          exact Subtype.ext heq
        · intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          have hyc : y ∈ c.supp := (SimpleGraph.ConnectedComponent.mem_supp_congr_adj c hy).mp v.2
          exact ⟨⟨y, hyc⟩, (Hc.mem_neighborFinset v ⟨y, hyc⟩).mpr hy, rfl⟩
      rw [hbij, G.card_neighborFinset_eq_degree, hdeg v.1]
    obtain ⟨_, e0, he0⟩ := connected_two_reg_iso_cycle Hc hHc_conn hHc_deg
    refine ⟨(finCongr (hcs_size c).symm).trans e0, fun i j => ?_⟩
    have h := he0 (i.cast (hcs_size c).symm) (j.cast (hcs_size c).symm)
    have hcyc : cycAdj (Fintype.card c.supp) (i.cast (hcs_size c).symm) (j.cast (hcs_size c).symm) ↔
        cycAdj p i j := by
      unfold cycAdj
      simp [hcs_size c]
    exact h.trans hcyc
  choose ec hec using hcomp_iso
  let eSigma : (Σ c : G.ConnectedComponent, c.supp) ≃ Fin n :=
    { toFun := fun x => x.2.1
      invFun := fun v => ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩
      left_inv := fun ⟨c, ⟨v, hv⟩⟩ => by
        have hvc : G.connectedComponentMk v = c := hv
        subst hvc
        rfl
      right_inv := fun _ => rfl }
  have hcard_comp : Fintype.card G.ConnectedComponent = p ^ r' := by
    have h1 : Fintype.card (Σ c : G.ConnectedComponent, c.supp) = n := by
      simpa using Fintype.card_congr eSigma
    rw [Fintype.card_sigma] at h1
    simp only [hcs_size, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
    have h2 : Fintype.card G.ConnectedComponent * p = p ^ r' * p := by
      rw [h1, hn, pow_succ]
    exact Nat.eq_of_mul_eq_mul_right hp.pos h2
  let eComp : Fin (p ^ r') ≃ G.ConnectedComponent := (Fintype.equivFinOfCardEq hcard_comp).symm
  let eG : Fin (p ^ r') × Fin p ≃ Fin n :=
    { toFun := fun at_ => (ec (eComp at_.1) at_.2).1
      invFun := fun v =>
        (eComp.symm (G.connectedComponentMk v),
         (ec (G.connectedComponentMk v)).symm ⟨v, rfl⟩)
      left_inv := fun ⟨a, t⟩ => by
        have hmk : G.connectedComponentMk (ec (eComp a) t).1 = eComp a := (ec (eComp a) t).2
        apply Prod.ext
        · dsimp
          rw [hmk, eComp.symm_apply_apply]
        · exact comp_ec_left_inv ec (eComp a) t
      right_inv := fun v => by
        dsimp
        have h := eComp.apply_symm_apply (G.connectedComponentMk v)
        generalize eComp.symm (G.connectedComponentMk v) = a at h ⊢
        rw [h]
        exact congrArg Subtype.val ((ec (G.connectedComponentMk v)).apply_symm_apply ⟨v, rfl⟩) }
  have heG_adj : ∀ x y : Fin (p ^ r') × Fin p,
      G.Adj (eG x) (eG y) ↔ x.1 = y.1 ∧ cycAdj p x.2 y.2 := by
    intro ⟨a1, t1⟩ ⟨a2, t2⟩
    constructor
    · intro hadj
      have hmk1 : G.connectedComponentMk (ec (eComp a1) t1).1 = eComp a1 := (ec (eComp a1) t1).2
      have hmk2 : G.connectedComponentMk (ec (eComp a2) t2).1 = eComp a2 := (ec (eComp a2) t2).2
      have hmk_eq : G.connectedComponentMk (ec (eComp a1) t1).1 =
          G.connectedComponentMk (ec (eComp a2) t2).1 :=
        SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
      have ha : a1 = a2 := eComp.injective (hmk1.symm.trans (hmk_eq.trans hmk2))
      subst ha
      exact ⟨rfl, (hec (eComp a1) t1 t2).mp hadj⟩
    · rintro ⟨rfl, hcyc⟩
      exact (hec (eComp a1) t1 t2).mpr hcyc
  let V := Fin (r' + 1) → ZMod p
  have hcardV : Fintype.card (Fin n) = Fintype.card V := by
    simp [V, hn, ZMod.card]
  let eV : Fin n ≃ V := Fintype.equivOfCardEq hcardV
  let D := {d : V // isHalfDir d}
  let m := Fintype.card D
  let eD : Fin m ≃ D := (Fintype.equivFin D).symm
  have hstep : ∀ i : Fin m,
      ∃ ψ : Fin (p ^ r') × Fin p ≃ V,
        ∀ u v : V,
          ((ψ.symm u).1 = (ψ.symm v).1 ∧ cycAdj p (ψ.symm u).2 (ψ.symm v).2) ↔
            (v - u = (eD i).1 ∨ u - v = (eD i).1) :=
    fun i => stepGraphEquiv (eD i).1 (halfDir_ne_zero (eD i).2)
  choose ψ hψ using hstep
  refine ⟨m, fun i => eG.symm.trans ((ψ i).trans eV.symm), fun u v huv => ?_⟩
  have hiff : ∀ i : Fin m,
      G.Adj ((eG.symm.trans ((ψ i).trans eV.symm)).symm u)
            ((eG.symm.trans ((ψ i).trans eV.symm)).symm v) ↔
      (eV v - eV u = (eD i).1 ∨ eV u - eV v = (eD i).1) := by
    intro i
    change G.Adj (eG ((ψ i).symm (eV u))) (eG ((ψ i).symm (eV v))) ↔ _
    rw [heG_adj, hψ i]
  have hw_ne : eV v - eV u ≠ 0 := sub_ne_zero.mpr (eV.injective.ne huv.symm)
  rcases halfDir_xor_neg hodd hw_ne with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
  · refine ⟨eD.symm ⟨eV v - eV u, hpos⟩, ?_, ?_⟩
    · dsimp only; rw [hiff, eD.apply_symm_apply]; left; rfl
    · intro j hj
      dsimp only at hj
      rw [hiff] at hj
      apply eD.injective
      rw [eD.apply_symm_apply]
      apply Subtype.ext
      rcases hj with h1 | h2
      · exact h1.symm
      · exfalso
        have : eV u - eV v = -(eV v - eV u) := by abel
        rw [this] at h2
        exact hneg (h2 ▸ (eD j).2)
  · have hpos' : isHalfDir (eV u - eV v) := by
      rwa [show eV u - eV v = -(eV v - eV u) by abel]
    refine ⟨eD.symm ⟨eV u - eV v, hpos'⟩, ?_, ?_⟩
    · dsimp only; rw [hiff, eD.apply_symm_apply]; right; rfl
    · intro j hj
      dsimp only at hj
      rw [hiff] at hj
      apply eD.injective
      rw [eD.apply_symm_apply]
      apply Subtype.ext
      rcases hj with h1 | h2
      · exfalso
        exact hneg (h1 ▸ (eD j).2)
      · exact h2.symm

private theorem proof : OMA.R_wp_oberwolfach_problem_R1.H1 := by
  intro n G _ hodd hdeg _ _ hcase
  rcases hcase with hconn | ⟨p, r, hp, hpodd, hr, hn, hcomp⟩
  · obtain ⟨hcard3, e, he⟩ := connected_two_reg_iso_cycle G hconn hdeg
    have hcardn : Fintype.card (Fin n) = n := Fintype.card_fin n
    obtain ⟨m, hm_eq⟩ := hodd
    have hm1 : 1 ≤ m := by omega
    have hn_eq : n = 2 * m + 1 := hm_eq
    subst hn_eq
    let e' : Fin (2 * m + 1) ≃ Fin (2 * m + 1) := (finCongr hcardn.symm).trans e
    have he' : ∀ i j : Fin (2 * m + 1), G.Adj (e' i) (e' j) ↔ cycAdj (2 * m + 1) i j := by
      intro i j
      have h := he (i.cast hcardn.symm) (j.cast hcardn.symm)
      have hcyc : cycAdj (Fintype.card (Fin (2 * m + 1))) (i.cast hcardn.symm) (j.cast hcardn.symm) ↔
          cycAdj (2 * m + 1) i j := by
        unfold cycAdj
        simp [hcardn]
      exact h.trans hcyc
    obtain ⟨σ, hσ⟩ := walecki_decomp m hm1
    refine ⟨m, fun i => e'.symm.trans (σ i), fun u v huv => ?_⟩
    convert hσ u v huv using 2 with i
    change G.Adj (e' ((σ i).symm u)) (e' ((σ i).symm v)) ↔ _
    exact he' _ _
  · exact prime_power_decomp G hp hpodd hr hn hdeg hcomp

end OMA.P_wp_oberwolfach_problem_R1_H1

theorem OMA.solution : OMA.R_wp_oberwolfach_problem_R1.H1 :=
  OMA.P_wp_oberwolfach_problem_R1_H1.proof
