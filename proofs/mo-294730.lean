import OMAStatements.S_mo_294730
import Mathlib

-- Problem: mo-294730
-- Upstream: https://mathoverflow.net/questions/294730
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.S_mo_294730.Aux

def Cyl {F : Type} (U : (ℕ → F) → Prop) : Prop :=
  ∀ b, U b → ∃ N : ℕ, ∀ b', (∀ k, k < N → b' k = b k) → U b'

theorem cyl_open {F : Type} [TopologicalSpace F] [DiscreteTopology F]
    (U : (ℕ → F) → Prop) (h : Cyl U) : IsOpen {b | U b} := by
  rw [isOpen_iff_mem_nhds]
  intro b hb
  obtain ⟨N, hN⟩ := h b hb
  have ho : IsOpen (Set.pi (Finset.range N : Set ℕ) (fun k => ({b k} : Set F))) :=
    isOpen_set_pi (Finset.finite_toSet _) (fun _ _ => isOpen_discrete _)
  refine Filter.mem_of_superset (ho.mem_nhds (fun k _ => rfl)) ?_
  intro b' hb'
  exact hN b' (fun k hk => hb' k (by simpa using hk))

theorem cyl_compact {F : Type} [Finite F] (P : (ℕ → F) → Prop) (hP : Cyl (fun b => ¬ P b))
    (C : ((ℕ → F) → Prop) → Prop) (hC : ∀ U, C U → Cyl U)
    (cov : ∀ x, P x → ∃ U, C U ∧ U x) :
    ∃ L : List ((ℕ → F) → Prop), (∀ U ∈ L, C U) ∧ (∀ x, P x → ∃ U ∈ L, U x) := by
  letI : TopologicalSpace F := ⊥
  haveI : DiscreteTopology F := ⟨rfl⟩
  have hc : _root_.IsCompact {b | P b} := by
    apply IsClosed.isCompact
    rw [← isOpen_compl_iff]
    exact cyl_open _ hP
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun U : {U // C U} => {b | U.1 b})
    (fun U => cyl_open _ (hC _ U.2)) (by
      intro x hx
      obtain ⟨U, hU, hx⟩ := cov x hx
      exact Set.mem_iUnion.2 ⟨⟨U, hU⟩, hx⟩)
  refine ⟨t.toList.map Subtype.val, ?_, ?_⟩
  · intro U hU
    obtain ⟨V, _, rfl⟩ := List.mem_map.1 hU
    exact V.2
  · intro x hx
    have := ht hx
    simp only [Set.mem_iUnion] at this
    obtain ⟨V, hV, hx⟩ := this
    exact ⟨V.1, List.mem_map.2 ⟨V, Finset.mem_toList.2 hV, rfl⟩, hx⟩

theorem agree_cyl {F : Type} (a : ℕ → F) (N : ℕ) : Cyl (fun b => ∀ k, k < N → b k = a k) :=
  fun _ hb => ⟨N, fun _ hb' k hk => (hb' k hk).trans (hb k hk)⟩

theorem cyl_haus {F : Type} (x y : ℕ → F) (h : x ≠ y) :
    ∃ U V : (ℕ → F) → Prop, Cyl U ∧ Cyl V ∧ U x ∧ V y ∧ ∀ z, ¬ (U z ∧ V z) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h
  refine ⟨_, _, agree_cyl x (k+1), agree_cyl y (k+1), fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  rintro z ⟨h1, h2⟩
  exact hk ((h1 k (by omega)).symm.trans (h2 k (by omega)))

theorem lc_of_compact {α : Type} (τ : TopSpace α) (h : IsCompact τ (fun _ => True)) :
    IsLocallyCompact τ :=
  fun _ => ⟨fun _ => True, fun _ => True, τ.isOpen_univ, trivial, fun _ _ => trivial, h⟩

theorem disc_haus (α : Type) : IsHausdorff (discreteTop α) :=
  fun x y h => ⟨fun z => z = x, fun z => z = y, trivial, trivial, rfl, rfl,
    fun _ hz => h (hz.1.symm.trans hz.2)⟩

theorem disc_lc (α : Type) : IsLocallyCompact (discreteTop α) := by
  intro x
  refine ⟨fun z => z = x, fun z => z = x, trivial, rfl, fun _ h => h, ?_⟩
  intro F _ hc
  obtain ⟨U, hU, hx⟩ := hc x rfl
  refine ⟨[U], ?_, ?_⟩
  · intro V hV
    rw [List.mem_singleton.1 hV]; exact hU
  · intro y hy
    exact ⟨U, List.mem_singleton.2 rfl, by rw [hy]; exact hx⟩

def discGrp {G : Type} (g : AbGroup G) : TopAbGroup G where
  grp := g
  top := discreteTop G
  continuous_add := fun U _ p hp => ⟨fun z => z = p.1, fun z => z = p.2, trivial, trivial, rfl, rfl,
    fun q h1 h2 => by
      change U (g.add q.1 q.2)
      rw [h1, h2]; exact hp⟩
  continuous_neg := fun _ _ => trivial

theorem part1 : Part1DiscreteTopologyAlwaysWorks := by
  intro G H gG gH f _
  exact ⟨discGrp gG, discGrp gH, rfl, rfl, disc_haus G, disc_lc G, disc_haus H, disc_lc H,
    fun _ _ => trivial, fun x => ⟨fun z => z = f x, trivial, rfl, fun _ h => h⟩⟩

def grpA : AbGroup SheafA where
  add := addA
  zero := ⟨fun _ => 0, 0, fun _ _ => rfl⟩
  neg := fun a => ⟨fun k => - a.val k, a.property.imp (fun _ h k hk => by
    change - _ = (0 : ℤ)
    rw [h k hk]; rfl)⟩
  add_assoc := fun a b c => Subtype.ext (funext fun k => Int.add_assoc _ _ _)
  add_comm := fun a b => Subtype.ext (funext fun k => Int.add_comm _ _)
  zero_add := fun a => Subtype.ext (funext fun k => Int.zero_add _)
  add_left_neg := fun a => Subtype.ext (funext fun k => Int.add_left_neg _)

def grpB : AbGroup SheafB where
  add := addB
  zero := zeroB
  neg := negB
  add_assoc := fun a b c => funext fun k =>
    (by decide +kernel : ∀ x y z : Fin 4, addZ4 (addZ4 x y) z = addZ4 x (addZ4 y z)) _ _ _
  add_comm := fun a b => funext fun k =>
    (by decide +kernel : ∀ x y : Fin 4, addZ4 x y = addZ4 y x) _ _
  zero_add := fun a => funext fun k =>
    (by decide +kernel : ∀ x : Fin 4, addZ4 zeroZ4 x = x) _
  add_left_neg := fun a => funext fun k =>
    (by decide +kernel : ∀ x : Fin 4, addZ4 (negZ4 x) x = zeroZ4) _

def tgB : TopAbGroup SheafB where
  grp := grpB
  top := topB
  continuous_add := by
    intro U hU p hp
    obtain ⟨N, hN⟩ := hU _ hp
    refine ⟨_, _, agree_cyl p.1 N, agree_cyl p.2 N, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    intro q h1 h2
    apply hN
    intro k hk
    change addZ4 (q.1 k) (q.2 k) = addZ4 (p.1 k) (p.2 k)
    rw [h1 k hk, h2 k hk]
  continuous_neg := by
    intro U hU b hb
    obtain ⟨N, hN⟩ := hU _ hb
    refine ⟨N, fun b' h => hN _ fun k hk => ?_⟩
    change negZ4 (b' k) = negZ4 (b k)
    rw [h k hk]

theorem compB : IsCompact topB (fun _ => True) := fun C hC cov =>
  cyl_compact (fun _ => True) (fun _ h => (h trivial).elim) C hC cov

theorem compC : IsCompact topCantor (fun _ => True) := fun C hC cov =>
  cyl_compact (fun _ => True) (fun _ h => (h trivial).elim) C hC cov

theorem compSub (P : SheafB → Prop) (hP : Cyl (fun b => ¬ P b)) :
    IsCompact (subtypeTop topB P) (fun _ => True) := by
  intro C hC cov
  obtain ⟨L, h1, h2⟩ := cyl_compact P hP
    (fun U => Cyl U ∧ C (fun x : {x // P x} => U x.val)) (fun _ h => h.1) (by
      intro x hx
      obtain ⟨V, hV, hVx⟩ := cov ⟨x, hx⟩ trivial
      obtain ⟨U, hU, he⟩ := hC V hV
      have : V = (fun x : {x // P x} => U x.val) := funext fun y => propext (he y)
      exact ⟨U, ⟨hU, this ▸ hV⟩, (he _).1 hVx⟩)
  refine ⟨L.map (fun U => fun x : {x // P x} => U x.val), ?_, ?_⟩
  · intro V hV
    obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hV
    exact (h1 U hU).2
  · intro x _
    obtain ⟨U, hU, hx⟩ := h2 x.val x.property
    exact ⟨_, List.mem_map.2 ⟨U, hU, rfl⟩, hx⟩

theorem neg_mod (z : ℤ) : negZ4 (intMod4 z) = intMod4 (-z) := by
  apply Fin.ext
  dsimp [negZ4, intMod4]
  omega

theorem phi_act (g : ProfiniteG) (a : SheafA) : actB g (phi a) = phi (actA g a) := by
  funext k
  change (if g k then negZ4 (intMod4 (a.val k)) else intMod4 (a.val k)) =
    intMod4 (if g k then -a.val k else a.val k)
  cases g k
  · rfl
  · exact neg_mod _

theorem inv_closed (H : OpenSubgroupG) :
    Cyl (fun b : SheafB => ¬ ∀ g, H.mem g → actB g b = b) := by
  intro b hb
  obtain ⟨g, hb⟩ := not_forall.1 hb
  obtain ⟨hg, hne⟩ := Classical.not_imp.1 hb
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
  refine ⟨k+1, fun b' hb' h => hk ?_⟩
  have := congrFun (h g hg) k
  dsimp only [actB] at this ⊢
  rw [hb' k (by omega)] at this
  exact this

theorem inv_supp (H : OpenSubgroupG) : ∃ N : ℕ, ∀ a : InvA H, ∀ k, N ≤ k → a.val.val k = 0 := by
  obtain ⟨N, hN⟩ := H.contains_cylinder
  refine ⟨N, fun a k hk => ?_⟩
  have hm : H.mem (basisG k) := hN _ (fun j hj => decide_eq_false (by omega))
  have := congrArg (fun a : SheafA => a.val k) (a.property _ hm)
  simp only [actA, basisG, decide_true, if_true] at this
  omega

theorem part2c (H : OpenSubgroupG) :
    ∃ phiH : InvA H → InvB H,
      (∀ x, (phiH x).val = phi x.val) ∧
      IsHausdorff (subtypeTop topB (fun b => ∀ g, H.mem g → actB g b = b)) ∧
      IsLocallyCompact (subtypeTop topB (fun b => ∀ g, H.mem g → actB g b = b)) ∧
      Continuous (discreteTop (InvA H))
        (subtypeTop topB (fun b => ∀ g, H.mem g → actB g b = b)) phiH ∧
      HasDiscreteImage (subtypeTop topB (fun b => ∀ g, H.mem g → actB g b = b)) phiH := by
  refine ⟨fun x => ⟨phi x.val, fun g hg => by rw [phi_act, x.property g hg]⟩, fun _ => rfl, ?_,
    lc_of_compact _ (compSub _ (inv_closed H)), fun _ _ => trivial, ?_⟩
  · intro x y hxy
    obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := cyl_haus x.val y.val (fun h => hxy (Subtype.ext h))
    exact ⟨fun z => U z.val, fun z => V z.val, ⟨U, hU, fun _ => Iff.rfl⟩,
      ⟨V, hV, fun _ => Iff.rfl⟩, hx, hy, fun z => hd z.val⟩
  · intro x
    obtain ⟨N, hN⟩ := inv_supp H
    refine ⟨fun z => ∀ k, k < N → z.val k = phi x.val k,
      ⟨_, agree_cyl (phi x.val) N, fun _ => Iff.rfl⟩, fun _ _ => rfl, ?_⟩
    intro y hy
    apply Subtype.ext
    funext k
    by_cases hk : k < N
    · exact hy k hk
    · change intMod4 (y.val.val k) = intMod4 (x.val.val k)
      rw [hN y k (by omega), hN x k (by omega)]

theorem coc_aux (a b c : Bool) : (if (a && xor b c) = true then (1 : ℤ) else 0) =
    (if (a && b) = true then (1 : ℤ) else 0) +
      (if b = true then -(if (a && c) = true then (1 : ℤ) else 0)
        else (if (a && c) = true then (1 : ℤ) else 0)) := by
  cases a <;> cases b <;> cases c <;> rfl

def coc (s : ProfiniteG) (hs : ∃ M : ℕ, ∀ k, M ≤ k → s k = false) : Z1ContA where
  fn := fun g => ⟨fun k => if (s k && g k) = true then 1 else 0,
    hs.imp (fun _ h k hk => by simp [h k hk])⟩
  cocycle := by
    intro g h
    apply Subtype.ext
    funext k
    exact coc_aux (s k) (g k) (h k)
  locally_const := by
    obtain ⟨M, hM⟩ := hs
    refine ⟨M, fun g g' h => Subtype.ext (funext fun k => ?_)⟩
    dsimp only
    by_cases hk : k < M
    · rw [h k hk]
    · rw [hM k (by omega)]; rfl

theorem ev_coc (s : ProfiniteG) (hs) : evalH1B (phiToH1B (coc s hs)) = s := by
  funext k
  change decide ((intMod4 (if (s k && decide (k = k)) = true then 1 else 0)).val % 2 = 1) = s k
  rw [decide_eq_true (rfl : k = k)]
  cases s k <;> rfl

theorem basis_fin (n : ℕ) : ∃ M : ℕ, ∀ k, M ≤ k → basisG n k = false :=
  ⟨n+1, fun k hk => decide_eq_false (by omega)⟩

theorem ev_zero : evalH1B zeroH1B = zeroG := rfl

theorem basis_ne (n : ℕ) : basisG n ≠ zeroG := by
  intro h
  have := congrFun h n
  simp [basisG, zeroG] at this

def z0 : Z1ContA := coc zeroG ⟨0, fun _ _ => rfl⟩

theorem z0_zero : phiToH1B z0 = zeroH1B := by
  apply Quot.sound
  refine ⟨zeroB, fun g => funext fun k => ?_⟩
  change intMod4 0 = addZ4 zeroZ4 (addZ4 (if g k then negZ4 zeroZ4 else zeroZ4) (negZ4 zeroZ4))
  cases g k <;> rfl

theorem seq_ne (n : ℕ) : phiToH1B (coc (basisG n) (basis_fin n)) ≠ zeroH1B := by
  intro h
  have := congrArg evalH1B h
  rw [ev_coc, ev_zero] at this
  exact basis_ne n this

theorem seq_conv (V : H1B → Prop) (hV : quotTopH1B.IsOpen V) (h0 : V zeroH1B) :
    ∃ N, ∀ n, N ≤ n → V (phiToH1B (coc (basisG n) (basis_fin n))) := by
  obtain ⟨N, hN⟩ := hV zeroZ1B h0
  refine ⟨N, fun n hn => hN _ fun g k hk => ?_⟩
  change intMod4 (if (decide (k = n) && g k) = true then 1 else 0) = zeroZ4
  rw [decide_eq_false (by omega : ¬ k = n)]
  rfl

theorem part2 : Part2CanonicalProfiniteCounterexample := by
  refine ⟨⟨discGrp grpA, rfl, disc_haus _, disc_lc _⟩,
    ⟨tgB, rfl, fun x y h => cyl_haus x y h, compB, lc_of_compact _ compB⟩, part2c,
    ⟨_, seq_ne, seq_conv⟩, ?_⟩
  intro h
  obtain ⟨V, hV, h0, hd⟩ := h z0
  rw [z0_zero] at h0 hd
  obtain ⟨N, hN⟩ := seq_conv V hV h0
  exact seq_ne N (hd _ (hN N le_rfl))

theorem part3 : Part3DenseInCompactHausdorffQuotient := by
  refine ⟨fun x y h => cyl_haus x y h, compC, lc_of_compact _ compC, ?_, ?_, ?_⟩
  · intro U hU c hc
    obtain ⟨N, hN⟩ := hU _ hc
    refine ⟨N, fun c' h => hN _ fun k hk => ?_⟩
    change decide ((c'.fn (basisG k) k).val % 2 = 1) = decide ((c.fn (basisG k) k).val % 2 = 1)
    rw [h _ k hk]
  · rintro U hU ⟨y, hy⟩
    obtain ⟨N, hN⟩ := hU y hy
    refine ⟨coc (fun k => decide (k < N) && y k)
      ⟨N, fun k hk => by simp [Nat.not_lt.2 hk]⟩, ?_⟩
    dsimp only
    rw [ev_coc]
    exact hN _ (fun k hk => by simp [hk])
  · intro h
    obtain ⟨V, hV, h0, hd⟩ := h z0
    dsimp only at h0 hd
    rw [z0_zero, ev_zero] at h0 hd
    obtain ⟨N, hN⟩ := hV _ h0
    have := hd (coc (basisG N) (basis_fin N)) (by
      rw [ev_coc]
      exact hN _ (fun k hk => decide_eq_false (by omega)))
    rw [ev_coc] at this
    exact basis_ne N this

end OMA.S_mo_294730.Aux

theorem OMA.solution : type_of% @OMA.S_mo_294730.main := by
  exact ⟨OMA.S_mo_294730.Aux.part1, OMA.S_mo_294730.Aux.part2, OMA.S_mo_294730.Aux.part3⟩
