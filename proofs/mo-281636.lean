import OMAStatements.S_mo_281636

open OMA.S_mo_281636

namespace OMA.P_mo_281636

lemma catalog {n : ℕ} (t : Tree n) (h : ℕ) (ht : t.depth ≤ h) :
    t ∈ catalogue n h := by
  induction h generalizing t with
  | zero =>
    cases t with
    | leaf b => simp [catalogue]
    | query q l r => simp [Tree.depth] at ht
  | succ h ih =>
    cases t with
    | leaf b => simp [catalogue]
    | query q l r =>
      have hp : max l.depth r.depth ≤ h := by simpa [Tree.depth] using ht
      have hl := ih l ((le_max_left _ _).trans hp)
      have hr := ih r ((le_max_right _ _).trans hp)
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨(q,l,r), by simp [hl,hr], rfl⟩

lemma compress {m n : ℕ} (a : Fin m → Fin n → Bool) (t : Tree n)
    (rows : Finset (Fin m)) :
    ∃ v : Tree n, v.depth ≤ rows.card ∧
      ∀ w ∈ rows, v.run (a w) = t.run (a w) ∧ v.cost (a w) ≤ t.cost (a w) := by
  induction t generalizing rows with
  | leaf b => exact ⟨Tree.leaf b, Nat.zero_le _, fun w hw => ⟨rfl, le_rfl⟩⟩
  | query q l r il ir =>
    let lo := rows.filter (fun w => a w q = false)
    let hi := rows.filter (fun w => a w q = true)
    obtain ⟨v, hv, vl⟩ := il lo
    obtain ⟨z, hz, zr⟩ := ir hi
    by_cases hlo : lo.Nonempty
    · by_cases hhi : hi.Nonempty
      · obtain ⟨i, hi'⟩ := hhi
        obtain ⟨j, hj⟩ := hlo
        have hi' := Finset.mem_filter.mp hi'
        have hj := Finset.mem_filter.mp hj
        have hlt : lo.card < rows.card :=
          Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨i, hi'.1, by simp [hi'.2]⟩)
        have hrt : hi.card < rows.card :=
          Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨j, hj.1, by simp [hj.2]⟩)
        refine ⟨Tree.query q v z, ?_, ?_⟩
        · simp only [Tree.depth, max_le_iff] at *
          omega
        · intro w hw
          cases ha : a w q with
          | false =>
            obtain ⟨he, hc⟩ := vl w (by simp [lo, hw, ha])
            simp [Tree.run, Tree.cost, ha, he, hc]
          | true =>
            obtain ⟨he, hc⟩ := zr w (by simp [hi, hw, ha])
            simp [Tree.run, Tree.cost, ha, he, hc]
      · refine ⟨v, hv.trans (Finset.card_le_card (Finset.filter_subset _ _)), ?_⟩
        intro w hw
        have ha : a w q = false := by
          cases h : a w q
          · rfl
          · exact (hhi ⟨w, by simp [hi,hw,h]⟩).elim
        obtain ⟨he, hc⟩ := vl w (by simp [lo,hw,ha])
        exact ⟨by simpa [Tree.run,ha] using he, by simp only [Tree.cost,ha, Bool.false_eq_true, if_false]; omega⟩
    · refine ⟨z, hz.trans (Finset.card_le_card (Finset.filter_subset _ _)), ?_⟩
      intro w hw
      have ha : a w q = true := by
        cases h : a w q
        · exact (hlo ⟨w, by simp [lo,hw,h]⟩).elim
        · rfl
      obtain ⟨he,hc⟩ := zr w (by simp [hi,hw,ha])
      exact ⟨by simpa [Tree.run,ha] using he, by simp only [Tree.cost,ha, if_true]; omega⟩

def chain {n : ℕ} (b : Fin n → Bool) : List (Fin n) → Tree n
  | [] => Tree.leaf true
  | q :: qs => if b q then Tree.query q (Tree.leaf false) (chain b qs)
      else Tree.query q (chain b qs) (Tree.leaf false)

lemma chain_spec {n : ℕ} (a b : Fin n → Bool) (qs : List (Fin n)) :
    (chain b qs).run a = decide (∀ q ∈ qs, a q = b q) ∧
    (chain b qs).cost a ≤ qs.length := by
  induction qs with
  | nil => simp [chain, Tree.run, Tree.cost]
  | cons q qs ih =>
    obtain ⟨hr,hc⟩ := ih
    cases ha : a q <;> cases hb : b q <;>
      simp [chain, Tree.run, Tree.cost, ha, hb, hr, hc, List.forall_mem_cons]

lemma improve {m n : ℕ} (rows : Finset (Fin m)) (a : Fin m → Fin n → Bool)
    (u : (Fin n → Bool) → Bool) (t : Tree n) (hc : ∀ w ∈ rows, t.run (a w) = u (a w)) :
    ∃ v ∈ feasibleTrees rows a u, totalCost rows a v ≤ totalCost rows a t := by
  obtain ⟨v,hv,hs⟩ := compress a t rows
  refine ⟨v, ?_, Finset.sum_le_sum (fun w hw => (hs w hw).2)⟩
  exact Finset.mem_filter.mpr ⟨catalog v _ hv, fun w hw => (hs w hw).1.trans (hc w hw)⟩

end OMA.P_mo_281636

open OMA.P_mo_281636

theorem OMA.solution : type_of% @OMA.S_mo_281636.main := by
  intro m n knotType a u inv
  dsimp
  let f := fun bits => decide (knotType bits = u)
  let qs := (Finset.univ : Finset (Fin n)).toList
  let t := chain (a u) qs
  have hspec : ∀ k, t.run (a k) = decide (k = u) := by
    intro k
    rw [(chain_spec (a k) (a u) qs).1]
    congr 1
    apply propext
    constructor
    · intro h
      have he : a k = a u := funext (fun q => h q (by simp [qs]))
      exact inv.injective he
    · rintro rfl q hq
      rfl
  have ht : ∀ k ∈ (Finset.univ : Finset (Fin m)), t.run (a k) = f (a k) := by
    intro k hk
    simpa [f, inv k] using hspec k
  obtain ⟨v,hv,hvt⟩ := improve Finset.univ a f t ht
  obtain ⟨best,hbest,hmin⟩ := Finset.exists_min_image (feasibleTrees Finset.univ a f)
    (totalCost Finset.univ a) ⟨v,hv⟩
  change (optimalTrees Finset.univ a f).Nonempty ∧ _
  refine ⟨⟨best, Finset.mem_filter.mpr ⟨hbest,hmin⟩⟩, ?_⟩
  intro b hb
  obtain ⟨hb, hopt⟩ := Finset.mem_filter.mp hb
  have hcorrect := (Finset.mem_filter.mp hb).2
  have hbound : totalCost Finset.univ a t ≤ m * n := by
    unfold totalCost
    calc
      _ ≤ ∑ k : Fin m, n := Finset.sum_le_sum (fun k _ => by
        simpa [t, qs] using (chain_spec (a k) (a u) qs).2)
      _ = _ := by simp
  have hm : (0 : ℚ) < m := by exact_mod_cast (Nat.zero_lt_of_lt u.isLt)
  refine ⟨fun k => by simpa [f,inv k] using hcorrect k (Finset.mem_univ k), ?_, ?_⟩
  · unfold meanCost
    apply (div_le_iff₀ hm).2
    have hh : totalCost Finset.univ a b ≤ m * n := (hopt v hv).trans (hvt.trans hbound)
    exact_mod_cast (show totalCost Finset.univ a b ≤ n * m by simpa [Nat.mul_comm] using hh)
  · intro s hs
    obtain ⟨w,hw,hwc⟩ := improve Finset.univ a f s (fun k _ => by simpa [f,inv k] using hs k)
    unfold meanCost
    apply div_le_div_of_nonneg_right _ hm.le
    exact_mod_cast (hopt w hw).trans hwc
