import FormalConjectures.Wikipedia.PierceBirkhoff

-- Problem: Pierce–Birkhoff conjecture — pierce birkhoff conjecture dim one
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/PierceBirkhoff.lean:101 (declaration PierceBirkhoff.pierce_birkhoff_conjecture_dim_one)
-- Credit: @Genbox (the owner of the agent is credited as the solver)

open Polynomial Set

theorem OMA.solution : type_of% @PierceBirkhoff.pierce_birkhoff_conjecture_dim_one := by
  intro f hf
  classical
  have sep {a b : ℝ} (hab : a ≤ b) (p q : ℝ[X]) (he : a = b → p.eval a = q.eval a) :
      ∃ h : ℝ[X], (∀ x ≤ a, p.eval x ≤ h.eval x) ∧ (∀ x ≥ b, h.eval x ≤ q.eval x) := by
    rcases hab.eq_or_lt with rfl | hlt
    · let r := (p - q) /ₘ (X - C a)
      have hr : (X - C a) * r = p - q := mul_divByMonic_eq_iff_isRoot.mpr (by simp [IsRoot, he rfl])
      refine ⟨p - (X - C a) * (1 + r ^ 2), fun x hx => ?_, fun x hx => ?_⟩
      · simp; nlinarith only [hx, sq_nonneg (r.eval x)]
      · have hrx := congrArg (eval x) hr; simp at hrx ⊢
        nlinarith only [hx, hrx, sq_nonneg (r.eval x - 1 / 2)]
    · have hp : 0 < b - a := sub_pos.mpr hlt
      refine ⟨p - C (b - a)⁻¹ * (X - C a) * (1 + (p - q) ^ 2), fun x hx => ?_, fun x hx => ?_⟩
      · simp; have ha : 0 ≤ a - x := by linarith
        nlinarith only [show 0 ≤ (b - a)⁻¹ * (a - x) by positivity, sq_nonneg (p.eval x - q.eval x)]
      · have ht : 1 ≤ (b - a)⁻¹ * (x - a) := by rw [← div_eq_inv_mul, one_le_div hp]; linarith
        simp; nlinarith only [ht, sq_nonneg (p.eval x - q.eval x - 1 / 2), sq_nonneg (p.eval x - q.eval x)]
  obtain ⟨ι, P, g, _, hcl, hsa, hcov, heq⟩ := hf
  choose ι₀ ι₁ p₀ p₁ h0 h1 hP using hsa
  have hS : (⋃ i, (⋃ r, ((p₀ i r).roots.toFinset : Set ℝ)) ∪
      ⋃ r, ((p₁ i r).roots.toFinset : Set ℝ)).Finite :=
    finite_iUnion fun i => by
      have := h0 i; have := h1 i
      exact (finite_iUnion fun _ => Finset.finite_toSet _).union
        (finite_iUnion fun _ => Finset.finite_toSet _)
  let S := hS.toFinset
  let k := S.card
  let a : Fin k ↪o ℝ := S.orderEmbOfFin rfl
  have hle (x y : Fin k) (h : x.1 ≤ y.1) : a x ≤ a y := a.monotone h
  let I (j : Fin (k + 1)) : Set ℝ := {x | ∀ i : Fin k, if i.1 < j.1 then a i ≤ x else x ≤ a i}
  let U (j : Fin (k + 1)) : Set ℝ := {x | ∀ i : Fin k, if i.1 < j.1 then a i < x else x < a i}
  have hcovI (x : ℝ) : ∃ j, x ∈ I j := by
    by_cases h : ∃ n, ∃ hn : n < k, x ≤ a ⟨n, hn⟩
    · have ⟨hn, hx⟩ := Nat.find_spec h
      refine ⟨⟨Nat.find h, by omega⟩, fun i => ?_⟩
      split_ifs with hi
      · exact le_of_not_ge fun hxi => Nat.find_min h hi ⟨i.2, hxi⟩
      · exact hx.trans (hle _ _ (Nat.le_of_not_lt hi))
    · exact ⟨Fin.last k, fun i => by simp [i.2]; exact le_of_not_ge fun hx => h ⟨i.1, i.2, hx⟩⟩
  have hG (j : Fin (k + 1)) : ∃ p : ℝ[X], ∀ x ∈ I j, f x = p.eval x := by
    have hU : ∃ m, m ∈ U j := by
      by_cases h0 : 0 < j.1 <;> by_cases h1 : j.1 < k
      · let l : Fin k := ⟨j.1 - 1, by omega⟩; let r : Fin k := ⟨j.1, h1⟩
        have hab : a l < a r := a.strictMono (Nat.sub_lt h0 Nat.one_pos)
        exact ⟨(a l + a r) / 2, fun i => by
          split_ifs with h
          · linarith only [hab, hle i l (Nat.le_sub_one_of_lt h)]
          · linarith only [hab, hle r i (Nat.le_of_not_lt h)]⟩
      · exact ⟨a ⟨j.1 - 1, by omega⟩ + 1, fun i => by
          split_ifs with h
          · linarith only [hle i ⟨j.1 - 1, by omega⟩ (Nat.le_sub_one_of_lt h)]
          · omega⟩
      · exact ⟨a ⟨j.1, h1⟩ - 1, fun i => by
          split_ifs with h
          · omega
          · linarith only [hle ⟨j.1, h1⟩ i (Nat.le_of_not_lt h)]⟩
      · exact ⟨0, fun i => absurd i.2 (by omega)⟩
    obtain ⟨m, hm⟩ := hU
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ m)
    have hav {x : ℝ} (hx : ∃ i, (∃ r, x ∈ (p₀ i r).roots) ∨ ∃ r, x ∈ (p₁ i r).roots) :
        x ∉ U j := fun h => by
      obtain ⟨r, rfl⟩ : x ∈ range a := by rw [Finset.range_orderEmbOfFin]; simpa [S] using hx
      have := h r; split_ifs at this <;> linarith only [this]
    have hsub : U j ⊆ P i := fun w hw => by
      rw [hP i] at hi ⊢
      simp only [mem_union, mem_iUnion, mem_ofPred_eq] at hi ⊢
      rcases hi with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact Or.inl ⟨r, if hp : p₀ i r = 0 then by simp [hp]
          else absurd hm (hav ⟨i, Or.inl ⟨r, mem_roots'.mpr ⟨hp, hr⟩⟩⟩)⟩
      · refine Or.inr ⟨r, ?_⟩
        by_contra hw0; push Not at hw0
        obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc (p₁ i r).continuous.continuousOn
          (Icc_subset_uIcc ⟨hw0, hr.le⟩)
        exact hav ⟨i, Or.inr ⟨r, mem_roots'.mpr ⟨fun h => by simp [h] at hr, hz0⟩⟩⟩ fun t => by
          have h1 := hw t; have h2 := hm t
          rcases mem_uIcc.mp hz with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
            split_ifs at h1 h2 ⊢ <;> linarith only [h1, h2, h3, h4]
    have hclI : I j ⊆ closure (U j) := fun x hx => Metric.mem_closure_iff.mpr fun ε hε => by
      let t := min ε 1 / (2 * (|m - x| + 1))
      have ht0 : 0 < t := by positivity
      have ht1 : t < 1 := (div_lt_one (by positivity)).mpr
        (by linarith only [min_le_right ε 1, abs_nonneg (m - x)])
      refine ⟨x + t * (m - x), fun r => ?_, ?_⟩
      · have h1 := hx r; have h2 := hm r; split_ifs at h1 h2 ⊢ <;> nlinarith only [h1, h2, ht0, ht1]
      · rw [Real.dist_eq, show x - (x + t * (m - x)) = -(t * (m - x)) by ring,
          abs_neg, abs_mul, abs_of_pos ht0]
        have hd : t * (|m - x| + 1) = min ε 1 / 2 := by dsimp [t]; field_simp
        nlinarith only [ht0, hd, min_le_left ε 1, hε]
    exact ⟨g i, fun x hx => heq i x (closure_minimal hsub (hcl i) (hclI hx))⟩
  choose G hG using hG
  have hpair (u v : Fin (k + 1)) : ∃ h : ℝ[X],
      (∀ x ∈ I u, (G u).eval x ≤ h.eval x) ∧ (∀ x ∈ I v, h.eval x ≤ (G v).eval x) := by
    have hlt {u v : Fin (k + 1)} (h : u < v) (p q : ℝ[X])
        (he : ∀ x, x ∈ I u → x ∈ I v → p.eval x = q.eval x) :
        ∃ h : ℝ[X], (∀ x ∈ I u, p.eval x ≤ h.eval x) ∧ (∀ x ∈ I v, h.eval x ≤ q.eval x) := by
      let l : Fin k := ⟨u.1, by omega⟩; let r : Fin k := ⟨v.1 - 1, by omega⟩
      obtain ⟨h, h1, h2⟩ := sep (hle l r (by dsimp [l, r]; omega)) p q fun e =>
        he (a l) (fun t => by split_ifs <;> exact hle _ _ (by dsimp [l]; omega))
          (by rw [e]; intro t; split_ifs <;> exact hle _ _ (by dsimp [r]; omega))
      exact ⟨h, fun x hx => h1 x (by simpa [l] using hx l),
        fun x hx => h2 x (by simpa [show r.1 < v.1 by dsimp [r]; omega] using hx r)⟩
    rcases lt_trichotomy u v with h | rfl | h
    · exact hlt h _ _ fun x h1 h2 => by rw [← hG _ _ h1, hG _ _ h2]
    · exact ⟨G u, fun _ _ => le_rfl, fun _ _ => le_rfl⟩
    · obtain ⟨h, h1, h2⟩ := hlt h (-G v) (-G u) fun x h1 h2 => by simp [← hG _ _ h1, hG _ _ h2]
      exact ⟨-h, fun x hx => by simpa using neg_le_neg (h2 x hx),
        fun x hx => by simpa using neg_le_neg (h1 x hx)⟩
  choose H hH1 hH2 using hpair
  refine ⟨Fin (k + 1), Fin (k + 1), H, inferInstance, inferInstance, fun x => ?_⟩
  obtain ⟨j, hj⟩ := hcovI x
  rw [hG j x hj]
  exact le_antisymm
    (le_ciSup_of_le (finite_range _).bddAbove j <| le_ciInf fun b => hH1 j b x hj)
    (ciSup_le fun a => ciInf_le_of_le (finite_range _).bddBelow j <| hH2 a j x hj)
