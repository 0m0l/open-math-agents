import OMAStatements.S_mo_200762

namespace TrivializationCountProof

open OMA.S_mo_200762

variable {n : ℕ}

/-- The word `w₁ w̄₁ ⋯ w_k w̄_k` built from the blocks `w₁, …, w_k`. -/
def D (ws : List (List (Letter n))) : List (Letter n) :=
  (ws.map (fun w => w ++ bar w)).flatten

theorem D_cons (w : List (Letter n)) (ws : List (List (Letter n))) :
    D (w :: ws) = w ++ bar w ++ D ws := by
  simp [D]

theorem length_bar (w : List (Letter n)) : (bar w).length = w.length := by
  simp [bar]

theorem length_D (ws : List (List (Letter n))) :
    (D ws).length = 2 * (ws.map List.length).sum := by
  induction ws with
  | nil => simp [D]
  | cons w ws ih =>
    rw [D_cons]
    simp only [List.length_append, length_bar, ih, List.map_cons, List.sum_cons]
    omega

theorem mk_bar (w : List (Letter n)) : FreeGroup.mk (bar w) = (FreeGroup.mk w)⁻¹ := by
  rw [FreeGroup.inv_mk]
  rfl

theorem mk_D (ws : List (List (Letter n))) : FreeGroup.mk (D ws) = 1 := by
  induction ws with
  | nil => exact FreeGroup.one_eq_mk.symm
  | cons w ws ih =>
    rw [D_cons, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mk_bar, ih]
    group

/-- Cut a word into blocks of the given lengths, skipping the mirror half of each block. -/
def hsplit : List ℕ → List (Letter n) → List (List (Letter n))
  | [], _ => []
  | b :: bs, v => v.take b :: hsplit bs (v.drop (2 * b))

theorem hsplit_D (ws : List (List (Letter n))) : hsplit (ws.map List.length) (D ws) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [D_cons]
    simp only [List.map_cons, hsplit]
    have h1 : (w ++ bar w ++ D ws).take w.length = w := by
      simp [List.append_assoc]
    have h2 : (w ++ bar w ++ D ws).drop (2 * w.length) = D ws := by
      rw [List.drop_append_of_le_length (by simp [length_bar]; omega)]
      rw [List.drop_eq_nil_of_le (by simp [length_bar]; omega)]
      simp
    rw [h1, h2, ih]

/-- Every trivialization of a word of length `2N` is read off from a composition of `N`. -/
theorem triv_subset (t : List (Letter n)) (N : ℕ) (ht : t.length = 2 * N) :
    Trivializations t ⊆ Set.range (fun c : Composition N => hsplit c.blocks t) := by
  rintro ws ⟨h0, hD⟩
  have hD' : D ws = t := hD
  have hs : (ws.map List.length).sum = N := by
    have := length_D ws
    rw [hD', ht] at this
    omega
  refine ⟨⟨ws.map List.length, ?_, hs⟩, ?_⟩
  · intro i hi
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hi
    exact List.length_pos_of_ne_nil (h0 w hw)
  · show hsplit (ws.map List.length) t = ws
    rw [← hD', hsplit_D]

theorem triv_finite (t : List (Letter n)) (N : ℕ) (ht : t.length = 2 * N) :
    (Trivializations t).Finite :=
  (Set.finite_range _).subset (triv_subset t N ht)

theorem tau_le (t : List (Letter n)) (N : ℕ) (ht : t.length = 2 * N) :
    tau t ≤ 2 ^ (N - 1) := by
  unfold tau
  calc (Trivializations t).ncard
      ≤ (Set.range (fun c : Composition N => hsplit c.blocks t)).ncard :=
        Set.ncard_le_ncard (triv_subset t N ht) (Set.finite_range _)
    _ ≤ (Set.univ : Set (Composition N)).ncard := by
        rw [← Set.image_univ]
        exact Set.ncard_image_le (Set.finite_univ)
    _ = 2 ^ (N - 1) := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, composition_card]

/-! ### The alternating word `x X x X ⋯` -/

/-- The alternating word of length `j` in the generator `z`, starting with `z`. -/
def alt (z : Fin n) (j : ℕ) : List (Letter n) :=
  List.ofFn (fun i : Fin j => (z, decide (i.val % 2 = 0)))

theorem length_alt (z : Fin n) (j : ℕ) : (alt z j).length = j := by
  simp [alt]

theorem alt_bar (z : Fin n) (j : ℕ) : alt z j ++ bar (alt z j) = alt z (2 * j) := by
  apply List.ext_getElem
  · simp [length_alt, length_bar]
    omega
  · intro k h1 h2
    rw [List.getElem_append]
    split_ifs with hk
    · simp [alt]
    · simp only [bar, List.getElem_reverse, List.getElem_map, alt, List.getElem_ofFn,
        List.length_map, List.length_ofFn, Prod.mk.injEq, true_and]
      simp only [length_alt] at hk h1 h2
      rw [Bool.not_eq_eq_eq_not, ← decide_not, decide_eq_decide]
      omega

theorem alt_add (z : Fin n) (a b : ℕ) : alt z (2 * a) ++ alt z (2 * b) = alt z (2 * (a + b)) := by
  apply List.ext_getElem
  · simp [length_alt]
    omega
  · intro k h1 h2
    rw [List.getElem_append]
    split_ifs with hk
    · simp [alt]
    · simp only [alt, List.getElem_ofFn, List.length_ofFn, Prod.mk.injEq, true_and]
      simp only [length_alt] at hk
      rw [decide_eq_decide]
      omega

theorem D_alt (z : Fin n) (bs : List ℕ) : D (bs.map (alt z)) = alt z (2 * bs.sum) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons, D_cons, alt_bar, ih, alt_add, List.sum_cons]

/-! ### Splitting into blocks of given lengths -/

/-- Cut a word into consecutive blocks of the given lengths. -/
def split : List ℕ → List (Letter n) → List (List (Letter n))
  | [], _ => []
  | b :: bs, v => v.take b :: split bs (v.drop b)

theorem flatten_split : ∀ (bs : List ℕ) (v : List (Letter n)), bs.sum = v.length →
    (split bs v).flatten = v
  | [], v, h => by
    simp only [List.sum_nil] at h
    simp [split, List.eq_nil_of_length_eq_zero h.symm]
  | b :: bs, v, h => by
    simp only [List.sum_cons] at h
    simp only [split, List.flatten_cons]
    rw [flatten_split bs (v.drop b) (by simp; omega), List.take_append_drop]

theorem map_length_split : ∀ (bs : List ℕ) (v : List (Letter n)), bs.sum = v.length →
    (split bs v).map List.length = bs
  | [], _, _ => rfl
  | b :: bs, v, h => by
    simp only [List.sum_cons] at h
    simp only [split, List.map_cons, List.length_take]
    rw [map_length_split bs (v.drop b) (by simp; omega)]
    congr 1
    omega

theorem split_flatten : ∀ ws : List (List (Letter n)),
    split (ws.map List.length) ws.flatten = ws
  | [] => rfl
  | w :: ws => by
    simp only [List.map_cons, split, List.flatten_cons]
    rw [List.take_left' rfl, List.drop_left' rfl, split_flatten ws]

theorem exists_ofFn (v : List (Letter n)) (k : ℕ) (h : v.length = k) :
    ∃ f : Fin k → Letter n, List.ofFn f = v := by
  subst h
  exact ⟨fun i => v[i], List.ofFn_getElem⟩

/-- Pairs (word of length `N`, composition of `N`) parametrize the lists of nonempty
blocks of total length `N`. -/
def G (N : ℕ) (p : (Fin N → Letter n) × Composition N) : List (List (Letter n)) :=
  split p.2.blocks (List.ofFn p.1)

theorem G_injective (N : ℕ) : Function.Injective (G (n := n) N) := by
  rintro ⟨f, c⟩ ⟨f', c'⟩ h
  simp only [G] at h
  have hf : List.ofFn f = List.ofFn f' := by
    rw [← flatten_split c.blocks (List.ofFn f) (by simp), h,
      flatten_split c'.blocks (List.ofFn f') (by simp)]
  have hc : c.blocks = c'.blocks := by
    rw [← map_length_split c.blocks (List.ofFn f) (by simp), h,
      map_length_split c'.blocks (List.ofFn f') (by simp)]
  rw [List.ofFn_injective hf, Composition.ext hc]

theorem G_spec (N : ℕ) (p : (Fin N → Letter n) × Composition N) :
    (∀ w ∈ G N p, w ≠ []) ∧ ((G N p).map List.length).sum = N := by
  have hm : (G N p).map List.length = p.2.blocks :=
    map_length_split p.2.blocks (List.ofFn p.1) (by simp)
  refine ⟨?_, by rw [hm, p.2.blocks_sum]⟩
  intro w hw
  have : w.length ∈ p.2.blocks := by
    rw [← hm]
    exact List.mem_map_of_mem hw
  exact List.ne_nil_of_length_pos (p.2.blocks_pos this)

theorem mem_range_G (N : ℕ) (ws : List (List (Letter n))) (h0 : ∀ w ∈ ws, w ≠ [])
    (hs : (ws.map List.length).sum = N) : ∃ p, G N p = ws := by
  obtain ⟨f, hf⟩ := exists_ofFn ws.flatten N (by rw [List.length_flatten, hs])
  refine ⟨(f, ⟨ws.map List.length, ?_, hs⟩), ?_⟩
  · intro i hi
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hi
    exact List.length_pos_of_ne_nil (h0 w hw)
  · simp only [G]
    rw [hf, split_flatten]

theorem D_mem_T2N (N : ℕ) (ws : List (List (Letter n))) (hs : (ws.map List.length).sum = N) :
    D ws ∈ T2N n N := by
  unfold T2N
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨?_, mk_D ws⟩
  obtain ⟨f, hf⟩ := exists_ofFn (D ws) (2 * N) (by rw [length_D, hs])
  exact ⟨f, Finset.mem_univ _, hf⟩

theorem length_of_mem_T2N (N : ℕ) (t : List (Letter n)) (ht : t ∈ T2N n N) :
    t.length = 2 * N := by
  unfold T2N at ht
  rw [Finset.mem_filter, Finset.mem_image] at ht
  obtain ⟨⟨f, _, rfl⟩, _⟩ := ht
  simp

theorem sum_tau (N : ℕ) :
    ∑ t ∈ T2N n N, tau t = 2 ^ (N - 1) * (2 * n) ^ N := by
  classical
  set SF : Finset (List (List (Letter n))) := Finset.univ.image (G (n := n) N) with hSF
  have hmem : ∀ ws, ws ∈ SF ↔ (∀ w ∈ ws, w ≠ []) ∧ (ws.map List.length).sum = N := by
    intro ws
    rw [hSF, Finset.mem_image]
    constructor
    · rintro ⟨p, _, rfl⟩
      exact G_spec N p
    · rintro ⟨h0, hs⟩
      obtain ⟨p, hp⟩ := mem_range_G N ws h0 hs
      exact ⟨p, Finset.mem_univ _, hp⟩
  have hcard : SF.card = 2 ^ (N - 1) * (2 * n) ^ N := by
    rw [hSF, Finset.card_image_of_injective _ (G_injective N), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, composition_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  have hmaps : (SF : Set (List (List (Letter n)))).MapsTo D (T2N n N) := by
    intro ws hws
    exact D_mem_T2N N ws ((hmem ws).1 hws).2
  rw [← hcard, Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro t ht
  have hlen := length_of_mem_T2N N t ht
  unfold tau
  rw [← Set.ncard_coe_finset]
  congr 1
  ext ws
  simp only [Finset.coe_filter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, hD⟩
    have hD' : D ws = t := hD
    refine ⟨(hmem ws).2 ⟨h0, ?_⟩, hD'⟩
    have := length_D ws
    rw [hD', hlen] at this
    omega
  · rintro ⟨hws, hD⟩
    exact ⟨((hmem ws).1 hws).1, hD⟩

/-! ### A word with no trivialization -/

theorem no_triv (z : Fin n) :
    Trivializations ([(z, true), (z, true), (z, false), (z, true), (z, true), (z, false),
      (z, false), (z, false)] : List (Letter n)) = ∅ := by
  set t0 : List (Letter n) := [(z, true), (z, true), (z, false), (z, true), (z, true),
    (z, false), (z, false), (z, false)] with ht0
  apply Set.eq_empty_of_forall_notMem
  rintro ws ⟨h0, hD⟩
  have hD' : D ws = t0 := hD
  cases ws with
  | nil => simp [D, ht0] at hD'
  | cons w rest =>
    rw [D_cons] at hD'
    have hw0 : w ≠ [] := h0 w (List.mem_cons_self ..)
    have hlen : w.length + w.length + (D rest).length = 8 := by
      have := congrArg List.length hD'
      simp [length_bar, ht0] at this
      omega
    have hw : t0.take w.length = w := by
      rw [← hD']
      simp [List.append_assoc]
    have hb : (t0.drop w.length).take w.length = bar w := by
      rw [← hD']
      simp [List.append_assoc, length_bar]
    have hpos : 0 < w.length := List.length_pos_of_ne_nil hw0
    rw [← hw] at hb
    obtain h | h | h | h : w.length = 1 ∨ w.length = 2 ∨ w.length = 3 ∨ w.length = 4 := by
      omega
    all_goals
      rw [h] at hb
      have := congrArg (List.map Prod.snd) hb
      simp [ht0, bar] at this

theorem mk_t0 (z : Fin n) :
    FreeGroup.mk ([(z, true), (z, true), (z, false), (z, true), (z, true), (z, false),
      (z, false), (z, false)] : List (Letter n)) = 1 := by
  have e : ([(z, true), (z, true), (z, false), (z, true), (z, true), (z, false),
      (z, false), (z, false)] : List (Letter n)) =
      [(z, true)] ++ ([(z, true)] ++ bar [(z, true)]) ++
        ([(z, true)] ++ ([(z, true)] ++ bar [(z, true)]) ++ bar [(z, true)]) ++
          bar [(z, true)] := rfl
  rw [e]
  simp only [← FreeGroup.mul_mk, mk_bar]
  group

end TrivializationCountProof

open TrivializationCountProof in
theorem OMA.solution : type_of% @OMA.S_mo_200762.main := by
  intro n hn
  let z : Fin n := ⟨0, hn⟩
  refine ⟨⟨_, mk_t0 z, ?_⟩, ?_⟩
  · unfold OMA.S_mo_200762.tau
    rw [no_triv z, Set.ncard_empty]
  intro N hN
  refine ⟨fun t ht => tau_le t N ht, ?_, sum_tau N⟩
  refine ⟨alt z (2 * N), ?_, ?_⟩
  · have hD : D [alt z N] = alt z (2 * N) := by
      rw [D_cons]
      simp only [alt_bar]
      simp [D]
    unfold OMA.S_mo_200762.T2N
    rw [Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨_, Finset.mem_univ _, rfl⟩, by rw [← hD]; exact mk_D _⟩
  · apply le_antisymm (tau_le _ N (length_alt z _))
    unfold OMA.S_mo_200762.tau
    calc 2 ^ (N - 1) = (Set.univ : Set (Composition N)).ncard := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card, composition_card]
      _ ≤ (OMA.S_mo_200762.Trivializations (alt z (2 * N))).ncard := by
          refine Set.ncard_le_ncard_of_injOn (fun c => c.blocks.map (alt z)) ?_ ?_
            (triv_finite _ N (length_alt z _))
          · intro c _
            refine ⟨?_, ?_⟩
            · intro w hw
              obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hw
              have hb0 := c.blocks_pos hb
              intro h
              have := congrArg List.length h
              rw [length_alt] at this
              simp at this
              omega
            · show D (c.blocks.map (alt z)) = _
              rw [D_alt, c.blocks_sum]
          · intro c _ c' _ h
            have h' := congrArg (List.map List.length) h
            simp only [List.map_map] at h'
            have e : (List.length ∘ alt z) = id := by
              funext j
              simp [length_alt]
            rw [e, List.map_id, List.map_id] at h'
            exact Composition.ext h'
