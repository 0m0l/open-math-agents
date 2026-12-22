import OMAStatements.S_mo_107202

namespace OMA.S_mo_107202.Aux
open SimpleGraph Finset

noncomputable def y (n m : ℕ) (k : ℕ) : ℝ := (k : ℝ) / n + if m ≤ k then 1 else 0

noncomputable def pt (n m : ℕ) (i : Fin n) : Plane := EuclideanSpace.single 0 (y n m i)

lemma dist_pt (n m : ℕ) (i j : Fin n) :
    dist (pt n m i) (pt n m j) = |y n m i - y n m j| := by
  simp [pt, Real.dist_eq]

lemma y_mono (n m : ℕ) (hn : 0 < n) : StrictMono (y n m) := by
  intro k l hkl
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (k : ℝ) / n < l / n := by
    apply div_lt_div_of_pos_right _ hn'
    exact_mod_cast hkl
  unfold y
  split_ifs with h2 h3 h3
  · linarith
  · omega
  · linarith
  · linarith

lemma weight_mono {n : ℕ} (p : Fin n → Plane) {B K : SimpleGraph (Fin n)} (h : B ≤ K) :
    weight p B ≤ weight p K := by
  classical
  unfold weight
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro j _
  split_ifs with h1 h2 h2
  · exact le_refl _
  · exact absurd ⟨h1.1, h h1.2⟩ h2
  · exact dist_nonneg
  · exact le_refl _

lemma weight_path (n m : ℕ) (hn : 0 < n) (hm0 : 0 < m) (hm : m ≤ n) :
    weight (pt n m) (pathGraph n) ≤ 2 := by
  classical
  unfold weight
  have key : ∀ i : Fin n, ∑ j : Fin n, (if i < j ∧ (pathGraph n).Adj i j then
      dist (pt n m i) (pt n m j) else 0) ≤ y n m ((i : ℕ) + 1) - y n m i := by
    intro i
    have h0 : 0 ≤ y n m ((i : ℕ) + 1) - y n m i :=
      sub_nonneg.2 ((y_mono n m hn).monotone (Nat.le_succ _))
    calc _ ≤ ∑ j : Fin n, (if (j : ℕ) = (i : ℕ) + 1 then
          y n m ((i : ℕ) + 1) - y n m i else 0) := by
          apply Finset.sum_le_sum; intro j _
          split_ifs with h1 h2 h2
          · rw [dist_pt, ← h2, abs_sub_comm, abs_of_nonneg (by rw [h2]; exact h0)]
          · exfalso
            obtain ⟨hl, ha⟩ := h1
            rw [pathGraph_adj] at ha
            have := Fin.lt_def.1 hl
            omega
          · exact h0
          · exact le_refl _
      _ = ∑ k ∈ range n, (if k = (i : ℕ) + 1 then
          y n m ((i : ℕ) + 1) - y n m i else 0) :=
          Fin.sum_univ_eq_sum_range (fun k => if k = (i : ℕ) + 1 then
            y n m ((i : ℕ) + 1) - y n m i else 0) n
      _ ≤ _ := by
          rw [Finset.sum_ite_eq']
          split_ifs <;> linarith
  calc _ ≤ ∑ i : Fin n, (y n m ((i : ℕ) + 1) - y n m i) := Finset.sum_le_sum (fun i _ => key i)
    _ = ∑ k ∈ range n, (y n m (k + 1) - y n m k) :=
        Fin.sum_univ_eq_sum_range (fun k => y n m (k + 1) - y n m k) n
    _ = y n m n - y n m 0 := Finset.sum_range_sub _ _
    _ = 2 := by
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        unfold y
        rw [if_pos hm, if_neg (by omega)]
        field_simp
        norm_num

lemma weight_T (n m : ℕ) (hmn : m < n) (G T : SimpleGraph (Fin n)) (hT : T ≤ G)
    (hTc : T.Connected) (hG : ∀ u v, G.Adj u v → ¬((u : ℕ) < m ∧ (v : ℕ) < m)) :
    (m : ℝ) ≤ weight (pt n m) T := by
  classical
  unfold weight
  have hn : 0 < n := by omega
  have row : ∀ i : Fin n, (if (i : ℕ) < m then (1 : ℝ) else 0) ≤ ∑ j : Fin n,
      (if i < j ∧ T.Adj i j then dist (pt n m i) (pt n m j) else 0) := by
    intro i
    split_ifs with hi
    · have nb : ∀ v, T.Reachable i v → i ≠ v → ∃ j, T.Adj i j := by
        intro v ⟨w⟩ hne
        cases w with
        | nil => exact absurd rfl hne
        | cons h _ => exact ⟨_, h⟩
      obtain ⟨j, hj⟩ := nb ⟨m, hmn⟩ (hTc.preconnected _ _)
        (fun h => by rw [Fin.ext_iff] at h; simp at h; omega)
      have hjm : m ≤ (j : ℕ) := by
        by_contra hc
        exact hG i j (hT hj) ⟨hi, by omega⟩
      have hij : i < j := Fin.lt_def.2 (by omega)
      have hy : 1 ≤ y n m j - y n m i := by
        unfold y
        rw [if_pos hjm, if_neg (by omega)]
        have : (i : ℝ) / n ≤ (j : ℝ) / n := by
          gcongr
          exact_mod_cast hij.le
        linarith
      calc (1 : ℝ) ≤ (if i < j ∧ T.Adj i j then dist (pt n m i) (pt n m j) else 0) := by
            rw [if_pos ⟨hij, hj⟩, dist_pt, abs_sub_comm]
            exact hy.trans (le_abs_self _)
        _ ≤ _ := Finset.single_le_sum (f := fun j => (if i < j ∧ T.Adj i j then
              dist (pt n m i) (pt n m j) else 0))
              (fun k _ => by split_ifs <;> first | exact dist_nonneg | exact le_refl _)
              (Finset.mem_univ j)
    · exact Finset.sum_nonneg (fun j _ => by
        split_ifs <;> first | exact dist_nonneg | exact le_refl _)
  calc (m : ℝ) = ∑ i : Fin n, (if (i : ℕ) < m then (1 : ℝ) else 0) := by
        rw [Finset.sum_boole, Fin.card_filter_val_lt]
        rw [min_eq_right hmn.le]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => row i)


def F (n m : ℕ) (H : SimpleGraph (Fin n)) (b : Prop) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ¬((u : ℕ) < m ∧ (v : ℕ) < m) ∧
    (((u : ℕ) < m ∨ (v : ℕ) < m) → (H.Adj u v ∨ (u : ℕ) = m ∨ (v : ℕ) = m)) ∧
    (¬((u : ℕ) < m ∨ (v : ℕ) < m) → (H.Adj u v ↔ b))
  symm := ⟨by
    intro u v h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have e := H.adj_comm u v
    refine ⟨h1.symm, by tauto, ?_, ?_⟩
    · intro h; have := h3 (by tauto); rw [e] at this; tauto
    · intro h; have := h4 (by tauto); rw [e] at this; tauto⟩
  loopless := ⟨fun u h => h.1 rfl⟩

lemma F_adj (n m : ℕ) (H : SimpleGraph (Fin n)) (b : Prop) (u v : Fin n) :
    (F n m H b).Adj u v ↔ (u ≠ v ∧ ¬((u : ℕ) < m ∧ (v : ℕ) < m) ∧
    (((u : ℕ) < m ∨ (v : ℕ) < m) → (H.Adj u v ∨ (u : ℕ) = m ∨ (v : ℕ) = m)) ∧
    (¬((u : ℕ) < m ∨ (v : ℕ) < m) → (H.Adj u v ↔ b))) := Iff.rfl

lemma F_hub (n m : ℕ) (hmn : m < n) (H : SimpleGraph (Fin n)) (b : Prop) (u : Fin n)
    (hu : (u : ℕ) < m) : (F n m H b).Adj ⟨m, hmn⟩ u := by
  rw [F_adj]
  refine ⟨fun h => by rw [Fin.ext_iff] at h; simp at h; omega, by simp, ?_, ?_⟩
  · intro _; right; left; rfl
  · intro h; exfalso; exact h (Or.inr hu)

lemma F_conn (n m : ℕ) (hmn : m < n) (H : SimpleGraph (Fin n)) (b : Prop)
    (h : ∀ x y : Fin n, m ≤ (x : ℕ) → m ≤ (y : ℕ) → (F n m H b).Reachable x y) :
    (F n m H b).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨m, hmn⟩, fun w => ?_⟩
  by_cases hw : (w : ℕ) < m
  · exact (F_hub n m hmn H b w hw).reachable
  · exact h _ _ (le_refl _) (by omega)

lemma F_small (n m : ℕ) (H : SimpleGraph (Fin n)) (b : Prop) (u v : Fin n)
    (h : (F n m H b).Adj u v) : ¬((u : ℕ) < m ∧ (v : ℕ) < m) := ((F_adj ..).1 h).2.1

lemma F_compl (n m : ℕ) (hmn : m < n) (H : SimpleGraph (Fin n))
    (h1 : ¬(F n m H True).Connected) : (F n m H False).Connected := by
  set G1 := F n m H True
  have red : ∀ w : Fin n, ∃ x : Fin n, m ≤ (x : ℕ) ∧ G1.Reachable w x := by
    intro w
    by_cases hw : (w : ℕ) < m
    · exact ⟨⟨m, hmn⟩, le_refl _, (F_hub n m hmn H True w hw).reachable.symm⟩
    · exact ⟨w, by omega, Reachable.refl _⟩
  have hb : ∃ u v : Fin n, m ≤ (u : ℕ) ∧ m ≤ (v : ℕ) ∧ ¬G1.Reachable u v := by
    by_contra hc
    push Not at hc
    exact h1 (F_conn n m hmn H True hc)
  obtain ⟨u, v, hu, hv, huv⟩ := hb
  have hz : ∀ x : Fin n, ∃ z : Fin n, m ≤ (z : ℕ) ∧ ¬G1.Reachable x z := by
    intro x
    by_cases hxu : G1.Reachable x u
    · refine ⟨v, hv, fun hxv => huv (hxu.symm.trans hxv)⟩
    · exact ⟨u, hu, hxu⟩
  have hadj : ∀ x y : Fin n, m ≤ (x : ℕ) → m ≤ (y : ℕ) → ¬G1.Reachable x y →
      (F n m H False).Adj x y := by
    intro x y hx hy hr
    have hne : x ≠ y := fun e => hr (e ▸ Reachable.refl _)
    have hH : ¬H.Adj x y := by
      intro hH
      apply hr
      refine Adj.reachable ((F_adj ..).2 ⟨hne, by omega, by omega, fun _ => by simpa using hH⟩)
    exact (F_adj ..).2 ⟨hne, by omega, by omega, fun _ => by simpa using hH⟩
  apply F_conn n m hmn H False
  intro x y hx hy
  by_cases hr : G1.Reachable x y
  · obtain ⟨z, hzm, hxz⟩ := hz x
    have hyz : ¬G1.Reachable y z := fun h => hxz (hr.trans h)
    exact (hadj x z hx hzm hxz).reachable.trans (hadj y z hy hzm hyz).reachable.symm
  · exact (hadj x y hx hy hr).reachable

lemma F_adj_iff (n m : ℕ) (H : SimpleGraph (Fin n)) (b : Prop) (u v : Fin n) (huv : u ≠ v)
    (h : ¬((u : ℕ) ≤ m ∧ (v : ℕ) ≤ m ∧ ((u : ℕ) < m ∨ (v : ℕ) < m))) :
    (F n m H b).Adj u v ↔ (H.Adj u v ↔ ((u : ℕ) < m ∨ (v : ℕ) < m ∨ b)) := by
  rw [F_adj]
  by_cases hu : (u : ℕ) < m <;> by_cases hv : (v : ℕ) < m
  · omega
  · have : (u : ℕ) ≠ m := by omega
    have : (v : ℕ) ≠ m := by omega
    simp_all
  · have : (u : ℕ) ≠ m := by omega
    have : (v : ℕ) ≠ m := by omega
    simp_all
  · simp only [hu, hv, false_or]
    tauto

lemma iff_cancel (p q r : Prop) (h : (p ↔ r) ↔ (q ↔ r)) : p ↔ q := by
  by_cases hr : r
  · simpa [hr] using h
  · exact not_iff_not.1 (by simpa [hr] using h)

lemma expensive_of (a : ℝ) (ha : 0 < a) (n m : ℕ) (hm : 2 * a < m) (hmn : m < n)
    (G : SimpleGraph (Fin n)) (hGc : G.Connected)
    (hG : ∀ u v, G.Adj u v → ¬((u : ℕ) < m ∧ (v : ℕ) < m)) :
    expensive a (pt n m) G := by
  have hn : 0 < n := by omega
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  have hP : (pathGraph n).Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact ⟨pathGraph_preconnected n⟩
  obtain ⟨B, hBle, hB⟩ := hP.exists_isTree_le
  refine ⟨hGc, B, hB, fun T hT hTt => ?_⟩
  have h1 := weight_mono (pt n m) hBle
  have h2 := weight_path n m hn hm0 hmn.le
  have h3 := weight_T n m hmn G T hT hTt.connected hG
  have : a * weight (pt n m) B ≤ a * 2 := mul_le_mul_of_nonneg_left (h1.trans h2) ha.le
  linarith

end OMA.S_mo_107202.Aux

theorem OMA.solution : type_of% @OMA.S_mo_107202.main := by
  classical
  open OMA.S_mo_107202 OMA.S_mo_107202.Aux in
  intro a ha
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * a < m := exists_nat_gt (2 * a)
  refine ⟨Nat.card (Bool × (Fin m → Fin (m + 1) → Bool)), m + 1, Nat.card_pos,
    fun n hn => ?_⟩
  have hmn : m < n := by omega
  have hn0 : 0 < n := by omega
  refine ⟨pt n m, ?_, fun i => by simp [pt], ?_⟩
  · intro i j h
    have := congrArg (fun q : Plane => q 0) h
    simp [pt] at this
    exact Fin.ext ((y_mono n m hn0).injective this)
  · obtain ⟨f, hfdef⟩ : ∃ f : SimpleGraph (Fin n) → SimpleGraph (Fin n), ∀ H, f H =
        if (F n m H True).Connected then F n m H True else F n m H False := ⟨_, fun _ => rfl⟩
    have hf : ∀ H, expensive a (pt n m) (f H) := by
      intro H
      by_cases hc : (F n m H True).Connected
      · have : f H = F n m H True := (hfdef H).trans (if_pos hc)
        rw [this]
        exact expensive_of a ha n m hm hmn _ hc (F_small n m H True)
      · have : f H = F n m H False := (hfdef H).trans (if_neg hc)
        rw [this]
        exact expensive_of a ha n m hm hmn _ (F_compl n m hmn H hc) (F_small n m H False)
    let g : SimpleGraph (Fin n) →
        {G : SimpleGraph (Fin n) // expensive a (pt n m) G} ×
          (Bool × (Fin m → Fin (m + 1) → Bool)) := fun H =>
      (⟨f H, hf H⟩, (decide (F n m H True).Connected,
        fun i j => decide (H.Adj (Fin.castLE hmn.le i) (Fin.castLE hmn j))))
    have hg : Function.Injective g := by
      intro H1 H2 h
      simp only [g, Prod.mk.injEq, Subtype.mk.injEq] at h
      obtain ⟨hf12, hc12, ht12⟩ := h
      have hc : (F n m H1 True).Connected ↔ (F n m H2 True).Connected := by
        exact decide_eq_decide.1 hc12
      ext u v
      by_cases huv : u = v
      · subst huv; simp
      by_cases hs : (u : ℕ) ≤ m ∧ (v : ℕ) ≤ m ∧ ((u : ℕ) < m ∨ (v : ℕ) < m)
      · obtain ⟨hu, hv, h3⟩ := hs
        rcases h3 with h3 | h3
        · have := congrFun (congrFun ht12 ⟨u, h3⟩) ⟨v, by omega⟩
          simpa using this
        · have := congrFun (congrFun ht12 ⟨v, h3⟩) ⟨u, by omega⟩
          simp at this
          rw [H1.adj_comm, H2.adj_comm]
          exact this
      · have key : ∀ b : Prop, ((F n m H1 b).Adj u v ↔ (F n m H2 b).Adj u v) →
            (H1.Adj u v ↔ H2.Adj u v) := by
          intro b hb
          rw [F_adj_iff n m H1 b u v huv hs, F_adj_iff n m H2 b u v huv hs] at hb
          exact iff_cancel _ _ _ hb
        by_cases h1 : (F n m H1 True).Connected
        · have h2 := hc.1 h1
          apply key True
          have e1 : f H1 = F n m H1 True := (hfdef H1).trans (if_pos h1)
          have e2 : f H2 = F n m H2 True := (hfdef H2).trans (if_pos h2)
          rw [← e1, ← e2, hf12]
        · have h2 : ¬(F n m H2 True).Connected := fun h => h1 (hc.2 h)
          apply key False
          have e1 : f H1 = F n m H1 False := (hfdef H1).trans (if_neg h1)
          have e2 : f H2 = F n m H2 False := (hfdef H2).trans (if_neg h2)
          rw [← e1, ← e2, hf12]
    clear_value g
    have h1 := Nat.card_le_card_of_injective g hg
    have h2 := Nat.card_prod {G : SimpleGraph (Fin n) // expensive a (pt n m) G}
      (Bool × (Fin m → Fin (m + 1) → Bool))
    exact h1.trans (h2.trans (mul_comm _ _)).le
