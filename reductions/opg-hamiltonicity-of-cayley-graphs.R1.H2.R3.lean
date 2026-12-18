import OMAReductions.R_opg_hamiltonicity_of_cayley_graphs_R1

/-!
# Prime order translations and cycles of orbits

Use right cosets of any prime order subgroup, with no normality assumption
for the lifting argument. A path visiting the cosets once and returning
to the first coset either closes or gives a spanning cycle by translation.
Changing one edge and translating the entire remaining suffix then shows
that in a counterexample every such tour has exactly one matching between
each pair of successive cosets.

If there is no tour at all, induction on group order rules out every
normal subgroup of prime order by lifting a quotient cycle. A quotient
of order two uses the same edge in both directions.
-/

namespace OMA.R_opg_hamiltonicity_of_cayley_graphs_R1_H2_R3

open OMA.S_opg_hamiltonicity_of_cayley_graphs
open SimpleGraph

variable {G : Type} [Group G] {S : Set G} {N : Subgroup G} {m : ℕ} {b : ℕ → G}

/-- There are no normal subgroups of prime order and even the nonnormal
prime order subgroups have no tour of their right cosets. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], 3 ≤ Fintype.card G →
    ¬ (Fintype.card G).Prime → ∀ S : Set G, Subgroup.closure S = ⊤ →
    let tour (N : Subgroup G) (m : ℕ) (b : ℕ → G) :=
      ((Nat.card N).Prime ∧ Nat.card G = m * Nat.card N ∧
      (∀ i j, i < m → j < m → b i / b j ∈ N → i = j) ∧
      (∀ i, i < m → (cayley S).Adj (b i) (b (i+1))) ∧ b m / b 0 ∈ N)
    (∀ N : Subgroup G, (Nat.card N).Prime → ¬ N.Normal) →
    (∀ (N : Subgroup G) (m : ℕ) (b : ℕ → G), ¬ tour N m b) →
    (cayley S).IsHamiltonian

/-- At least one tour exists. Every tour closes and the edges between
successive orbits are precisely the translates of the selected edge. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], 3 ≤ Fintype.card G →
    ¬ (Fintype.card G).Prime → ∀ S : Set G, Subgroup.closure S = ⊤ →
    let tour (N : Subgroup G) (m : ℕ) (b : ℕ → G) :=
      ((Nat.card N).Prime ∧ Nat.card G = m * Nat.card N ∧
      (∀ i j, i < m → j < m → b i / b j ∈ N → i = j) ∧
      (∀ i, i < m → (cayley S).Adj (b i) (b (i+1))) ∧ b m / b 0 ∈ N)
    (∃ (N : Subgroup G) (m : ℕ) (b : ℕ → G), tour N m b) →
    (∀ (N : Subgroup G) (m : ℕ) (b : ℕ → G), tour N m b →
      b m = b 0 ∧ ∀ i, i < m → ∀ a d : N,
        (cayley S).Adj (a.val * b i) (d.val * b (i+1)) ↔ a = d) →
    (cayley S).IsHamiltonian

theorem translate (a : G) {x y : G} (h : (cayley S).Adj x y) :
    (cayley S).Adj (a*x) (a*y) := by
  simpa [cayley, fromRel_adj, mul_assoc] using h

private theorem spanning [Fintype G] [DecidableEq G] (hn : 3 ≤ Fintype.card G)
    (f : ℕ → G) (inj : ∀ i j, i < Fintype.card G → j < Fintype.card G → f i = f j → i = j)
    (step : ∀ i, i < Fintype.card G → (cayley S).Adj (f i) (f (i+1)))
    (close : f (Fintype.card G) = f 0) : (cayley S).IsHamiltonian := by
  let k := Fintype.card G - 2
  have hk : k + 2 = Fintype.card G := by omega
  let g : Fin (k+2) → G := fun i => f i.val
  have gi : Function.Injective g := fun i j h =>
    Fin.ext (inj i.val j.val (hk ▸ i.isLt) (hk ▸ j.isLt) h)
  have adj (i j : Fin (k+2)) (h : j - i = 1) : (cayley S).Adj (g i) (g j) := by
    rw [sub_eq_iff_eq_add'.mp h]
    have e := step i.val (by omega)
    unfold g
    rw [Fin.val_add_one]
    split
    · next hi =>
        have he : i.val + 1 = Fintype.card G := by rw [hi, Fin.val_last]; omega
        rwa [he, close] at e
    · exact e
  have copy : (cycleGraph (k+2)).IsContained (cayley S) :=
    ⟨⟨⟨g, fun {i j} h => (cycleGraph_adj.mp h).elim
      (fun t => (adj j i t).symm) (adj i j)⟩, gi⟩⟩
  obtain ⟨v, p, hc, hl⟩ := (cycleGraph_isContained_iff (by omega)).mp copy
  exact fun _ => ⟨v, p, Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    ⟨hc, hl.trans hk⟩⟩

/-- Repeat an open lift using successive powers of its displacement. -/
theorem spanning_of_ne [Fintype G] [DecidableEq G] (t : ((Nat.card N).Prime ∧ Nat.card G = m * Nat.card N ∧
      (∀ i j, i < m → j < m → b i / b j ∈ N → i = j) ∧
      (∀ i, i < m → (cayley S).Adj (b i) (b (i+1))) ∧ b m / b 0 ∈ N))
    (hn : 3 ≤ Fintype.card G) (hne : b m ≠ b 0) : (cayley S).IsHamiltonian := by
  let z : N := ⟨b m / b 0, t.2.2.2.2⟩
  have hz : z ≠ 1 := fun h => hne (div_eq_one.mp (congrArg Subtype.val h))
  have ho : orderOf z = Nat.card N :=
    (t.1.eq_one_or_self_of_dvd _ (orderOf_dvd_natCard z)).resolve_left
      (orderOf_eq_one_iff.not.mpr hz)
  have size : Fintype.card G = m * orderOf z := by rw [ho, ← t.2.1, Nat.card_eq_fintype_card]
  have hm : 0 < m := by by_contra! h; rw [show m = 0 by omega, zero_mul] at size; omega
  have back : b m = z.val * b 0 := (div_mul_cancel _ _).symm
  let f (i : ℕ) := (z ^ (i / m)).val * b (i % m)
  have block (r q : ℕ) (hr : r < m) : f (r+m*q) = (z ^ q).val * b r := by
    simp [f, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]
  apply spanning hn f
  · intro i j hi hj h
    have bound (k : ℕ) (hk : k < Fintype.card G) : k/m < orderOf z :=
      (Nat.div_lt_iff_lt_mul hm).mpr (by rwa [mul_comm, ← size])
    have eq : b (i%m) / b (j%m) = (z ^ (i/m)).val⁻¹ * (z ^ (j/m)).val := by
      rw [div_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq]
      exact h
    have rem := t.2.2.1 _ _ (Nat.mod_lt i hm) (Nat.mod_lt j hm)
      (eq.symm ▸ N.mul_mem (N.inv_mem (z ^ (i/m)).property) (z ^ (j/m)).property)
    unfold f at h
    rw [rem] at h
    have quo : i/m = j/m := pow_injOn_Iio_orderOf (bound i hi) (bound j hj)
      (Subtype.ext (mul_right_cancel h))
    calc
      i = i%m + m*(i/m) := (Nat.mod_add_div _ _).symm
      _ = j := by rw [quo, rem, Nat.mod_add_div]
  · intro i _
    let r := i % m
    let q := i / m
    have hr : r < m := Nat.mod_lt i hm
    have hi : r + m*q = i := Nat.mod_add_div _ _
    have edge := translate (z^q).val (t.2.2.2.1 r hr)
    change (cayley S).Adj ((z^q).val * b r) (f (i+1))
    by_cases h : r + 1 < m
    · rw [show i+1 = r+1+m*q by omega, block _ _ h]
      exact edge
    · rw [show i+1 = 0+m*(q+1) by rw [Nat.mul_succ]; omega, block _ _ hm, pow_succ,
        Subgroup.coe_mul, mul_assoc, ← back]
      rwa [show r+1=m by omega] at edge
  · rw [size, show m * orderOf z = 0 + m * orderOf z by simp, block _ _ hm,
      pow_orderOf_eq_one]
    simp [f]

/-- A second choice at a single step would give a different terminal vertex. -/
private theorem unique_step (t : ((Nat.card N).Prime ∧ Nat.card G = m * Nat.card N ∧
      (∀ i j, i < m → j < m → b i / b j ∈ N → i = j) ∧
      (∀ i, i < m → (cayley S).Adj (b i) (b (i+1))) ∧ b m / b 0 ∈ N))
    (closed : ∀ c : ℕ → G, ((Nat.card N).Prime ∧ Nat.card G = m * Nat.card N ∧
      (∀ i j, i < m → j < m → c i / c j ∈ N → i = j) ∧
      (∀ i, i < m → (cayley S).Adj (c i) (c (i+1))) ∧ c m / c 0 ∈ N) → c m = c 0) (i : ℕ) (hi : i < m)
    (a : N) (ha : (cayley S).Adj (b i) (a.val * b (i+1))) : a = 1 := by
  let u (j : ℕ) : N := if j ≤ i then 1 else a
  let c (j : ℕ) := (u j).val * b j
  have start : c 0 = b 0 := by simp [c, u]
  have finish : c m = a.val * b m := by simp [c, u, hi.not_ge]
  have tc : ((Nat.card N).Prime ∧ Nat.card G = m * Nat.card N ∧
      (∀ i j, i < m → j < m → c i / c j ∈ N → i = j) ∧
      (∀ i, i < m → (cayley S).Adj (c i) (c (i+1))) ∧ c m / c 0 ∈ N) := by
    refine ⟨t.1, t.2.1, ?_, ?_, ?_⟩
    · intro j k hj hk h
      apply t.2.2.1 j k hj hk
      have e : b j / b k = (u j).val⁻¹ * (c j / c k) * (u k).val := by
        simp [c, div_eq_mul_inv, mul_assoc]
      rw [e]
      exact N.mul_mem (N.mul_mem (N.inv_mem (u j).property) h) (u k).property
    · intro j hj
      rcases lt_trichotomy j i with h | h | h
      · simpa [c, u, h.le, Nat.succ_le_of_lt h] using t.2.2.2.1 j hj
      · subst j
        simpa [c, u] using ha
      · simpa [c, u, h.not_ge, show ¬ j+1 ≤ i by omega] using translate a.val (t.2.2.2.1 j hj)
    · rw [start, finish, mul_div_assoc]
      exact N.mul_mem a.property t.2.2.2.2
  have h := closed c tc
  rw [finish, start, closed b t] at h
  exact Subtype.ext (mul_right_cancel (h.trans (one_mul _).symm))

private theorem rigid [Fintype G] [DecidableEq G] (hn : 3 ≤ Fintype.card G)
    (bad : ¬ (cayley S).IsHamiltonian) (t : ((Nat.card N).Prime ∧ Nat.card G = m * Nat.card N ∧
      (∀ i j, i < m → j < m → b i / b j ∈ N → i = j) ∧
      (∀ i, i < m → (cayley S).Adj (b i) (b (i+1))) ∧ b m / b 0 ∈ N)) :
    b m = b 0 ∧ ∀ i, i < m → ∀ a d : N,
      (cayley S).Adj (a.val * b i) (d.val * b (i+1)) ↔ a = d := by
  have closed (c : ℕ → G) (tc : ((Nat.card N).Prime ∧ Nat.card G = m * Nat.card N ∧
      (∀ i j, i < m → j < m → c i / c j ∈ N → i = j) ∧
      (∀ i, i < m → (cayley S).Adj (c i) (c (i+1))) ∧ c m / c 0 ∈ N)) : c m = c 0 :=
    by_contra fun h => bad (spanning_of_ne tc hn h)
  refine ⟨closed b t, fun i hi a d => ⟨fun h => ?_, ?_⟩⟩
  · have e : a⁻¹ * d = 1 := unique_step t closed i hi _ (by
      simpa [mul_assoc] using translate a.val⁻¹ h)
    exact (inv_mul_eq_one.mp e)
  · rintro rfl
    exact translate _ (t.2.2.2.1 i hi)

private theorem generator [Fintype G] (hn : 2 ≤ Fintype.card G)
    (hs : Subgroup.closure S = ⊤) : ∃ x ∈ S, x ≠ 1 := by
  by_contra! h
  have he : Subgroup.closure S ≤ ⊥ :=
    by rw [Subgroup.closure_le]; exact fun x hx => Subgroup.mem_bot.mpr (h x hx)
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨x,hx⟩ := exists_ne (1 : G)
  exact hx (Subgroup.mem_bot.mp (he (by rw [hs]; trivial)))

private theorem first_edge {x : G} (hx : x ∈ S) (hne : x ≠ 1) :
    (cayley S).Adj 1 x :=
  by rw [cayley, fromRel_adj]; exact ⟨hne.symm, Or.inl (by simpa using hx)⟩

private theorem prime_case [Fintype G] [DecidableEq G] (hn : 3 ≤ Fintype.card G)
    (hp : (Fintype.card G).Prime) (hs : Subgroup.closure S = ⊤) :
    (cayley S).IsHamiltonian := by
  obtain ⟨x, hx, hne⟩ := generator (by omega) hs
  let c : ℕ → G := fun i => if i = 0 then 1 else x
  have t : ((Nat.card (⊤ : Subgroup G)).Prime ∧ Nat.card G = 1 * Nat.card (⊤ : Subgroup G) ∧
      (∀ i j, i < 1 → j < 1 → c i / c j ∈ (⊤ : Subgroup G) → i = j) ∧
      (∀ i, i < 1 → (cayley S).Adj (c i) (c (i+1))) ∧ c 1 / c 0 ∈ (⊤ : Subgroup G)) := by
    refine ⟨by simpa [Nat.card_eq_fintype_card] using hp, by simp, ?_, ?_, by simp⟩
    · intro i j hi hj _
      omega
    · intro i hi
      rw [show i = 0 by omega]
      exact first_edge hx hne
  exact spanning_of_ne t hn hne

/-- Lift a single edge of the image graph from a prescribed vertex. -/
private theorem edge_lift {Q : Type} [Group Q] (π : G →* Q) {x : G} {y : Q}
    (h : (cayley (π '' S)).Adj (π x) y) :
    ∃ w : G, (cayley S).Adj x w ∧ π w = y := by
  rw [cayley, fromRel_adj] at h
  obtain ⟨hne, ⟨s, hs, he⟩ | ⟨s, hs, he⟩⟩ := h
  · have eq : π (x*s) = y := by rw [map_mul, he, mul_inv_cancel_left]
    refine ⟨_, ?_, eq⟩
    rw [cayley, fromRel_adj]
    exact ⟨fun e => hne ((congrArg π e).trans eq),
      Or.inl (by rwa [inv_mul_cancel_left])⟩
  · have eq : π (x*s⁻¹) = y := by rw [map_mul, map_inv, he, mul_inv_rev,
      inv_inv, mul_inv_cancel_left]
    refine ⟨_, ?_, eq⟩
    rw [cayley, fromRel_adj]
    exact ⟨fun e => hne ((congrArg π e).trans eq),
      Or.inr (by simpa [mul_assoc] using hs)⟩

/-- A cyclic listing, also allowing the two-vertex closed walk. -/
private theorem listing [Fintype G] [DecidableEq G] (hn : 2 ≤ Fintype.card G)
    (hs : Subgroup.closure S = ⊤)
    (ham : 3 ≤ Fintype.card G → (cayley S).IsHamiltonian) :
    ∃ q : ℕ → G, q (Fintype.card G) = q 0 ∧
      (∀ i j, i < Fintype.card G → j < Fintype.card G → q i = q j → i = j) ∧
      ∀ i, i < Fintype.card G → (cayley S).Adj (q i) (q (i+1)) := by
  by_cases h : Fintype.card G = 2
  · obtain ⟨x, hx, hne⟩ := generator hn hs
    rw [h]
    refine ⟨fun i => if i = 1 then x else 1, rfl, ?_, ?_⟩
    · intro i j hi hj
      interval_cases i <;> interval_cases j <;> simp [hne, Ne.symm hne]
    · intro i hi
      interval_cases i
      · exact first_edge hx hne
      · exact (first_edge hx hne).symm
  obtain ⟨v, p, hp⟩ := ham (by omega) (by omega)
  obtain ⟨f⟩ : (cycleGraph (Fintype.card G)).IsContained (cayley S) :=
    (cycleGraph_isContained_iff (by omega)).mpr ⟨v, p, hp.isCycle, hp.length_eq⟩
  let n := Fintype.card G
  have hn' : 1 < n := hn
  have : NeZero n := ⟨by omega⟩
  let a (i : ℕ) : Fin n := ⟨i%n, Nat.mod_lt i (by omega)⟩
  refine ⟨fun i => f.toHom (a i), ?_, ?_, ?_⟩
  · simp [a, n]
  · intro i j hi hj e
    simpa [a, Nat.mod_eq_of_lt (show i < n from hi), Nat.mod_eq_of_lt (show j < n from hj)]
      using congrArg Fin.val (f.injective e)
  · intro i hi
    apply f.toHom.map_rel
    apply cycleGraph_adj'.mpr
    right
    have e : a (i+1) = a i + 1 := by
      apply Fin.ext
      simp only [a, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn', Nat.mod_add_mod]
    rw [e, add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt hn']

private theorem quotient_tour [Fintype G] [N.Normal] (hp : (Nat.card N).Prime)
    (q : ℕ → G ⧸ N) (close : q m = q 0)
    (inj : ∀ i j, i < m → j < m → q i = q j → i = j)
    (step : ∀ i, i < m → (cayley ((QuotientGroup.mk' N) '' S)).Adj (q i) (q (i+1)))
    (size : Nat.card G = m * Nat.card N) : ∃ b : ℕ → G, ((Nat.card N).Prime ∧ Nat.card G = m * Nat.card N ∧
      (∀ i j, i < m → j < m → b i / b j ∈ N → i = j) ∧
      (∀ i, i < m → (cayley S).Adj (b i) (b (i+1))) ∧ b m / b 0 ∈ N) := by
  classical
  let π := QuotientGroup.mk' N
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective N (q 0)
  have extend (i : ℕ) (y : G) : ∃ w : G, i < m → π y = q i →
      (cayley S).Adj y w ∧ π w = q (i+1) := by
    by_cases h : i < m ∧ π y = q i
    · have e := step i h.1
      rw [← h.2] at e
      obtain ⟨w, hw⟩ := edge_lift π e
      exact ⟨w, fun _ _ => hw⟩
    · exact ⟨y, fun hi he => (h ⟨hi, he⟩).elim⟩
  choose nextV hnext using extend
  let b : ℕ → G := Nat.rec x nextV
  have hb (i : ℕ) (hi : i ≤ m) : π (b i) = q i := by
    induction i with
    | zero => exact hx
    | succ j ih => exact (hnext j (b j) hi (ih (by omega))).2
  have same (i j : ℕ) : π (b i) = π (b j) ↔ b i / b j ∈ N :=
    QuotientGroup.eq_iff_div_mem
  refine ⟨b, hp, size, ?_, ?_, ?_⟩
  · intro i j hi hj h
    exact inj i j hi hj (by rw [← hb i hi.le, ← hb j hj.le]; exact (same i j).mpr h)
  · exact fun i hi => (hnext i (b i) hi (hb i hi.le)).1
  · exact (same m 0).mp (by rw [hb m le_rfl, hb 0 (by omega), close])

private theorem solve_order (h₁ : H1) (h₂ : H2) (n : ℕ) :
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], Fintype.card G = n →
      3 ≤ Fintype.card G → ∀ S : Set G, Subgroup.closure S = ⊤ →
      (cayley S).IsHamiltonian := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ _ hcard hn S hs
    by_cases hp : (Fintype.card G).Prime
    · exact prime_case hn hp hs
    by_cases has : ∃ (N : Subgroup G) (m : ℕ) (b : ℕ → G), ((Nat.card N).Prime ∧ Nat.card G = m * Nat.card N ∧
      (∀ i j, i < m → j < m → b i / b j ∈ N → i = j) ∧
      (∀ i, i < m → (cayley S).Adj (b i) (b (i+1))) ∧ b m / b 0 ∈ N)
    · by_contra bad
      exact bad (h₂ G hn hp S hs has (fun _ _ _ t => rigid hn bad t))
    apply h₁ G hn hp S hs _ (fun N m b t => has ⟨N, m, b, t⟩)
    intro N hN normal
    let π := QuotientGroup.mk' N
    let m := Fintype.card (G ⧸ N)
    have size : Nat.card G = m * Nat.card N := by
      rw [N.card_eq_card_quotient_mul_card_subgroup, Nat.card_eq_fintype_card (α := G ⧸ N)]
    have factor : Fintype.card G = m * Nat.card N := Nat.card_eq_fintype_card.symm.trans size
    have hm : 2 ≤ m := by
      have pos : 0 < m := Fintype.card_pos
      by_contra! h
      rw [show m = 1 by omega, one_mul] at factor
      exact hp (factor.symm ▸ hN)
    have lt : m < n := by
      rw [← hcard, factor]
      exact lt_mul_of_one_lt_right (by omega) hN.one_lt
    have gen : Subgroup.closure (π '' S) = ⊤ := by
      rw [← MonoidHom.map_closure, hs]
      exact Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective N)
    obtain ⟨q, hq, hi, he⟩ := listing hm gen (fun h => ih m lt (G ⧸ N) rfl h _ gen)
    obtain ⟨b, hb⟩ := quotient_tour hN q hq hi he size
    exact has ⟨N, m, b, hb⟩

theorem main : H1 → H2 → OMA.R_opg_hamiltonicity_of_cayley_graphs_R1.H2 := by
  intro h₁ h₂ G _ _ _ hn _ S hs
  exact solve_order h₁ h₂ _ G rfl hn S hs

end OMA.R_opg_hamiltonicity_of_cayley_graphs_R1_H2_R3

