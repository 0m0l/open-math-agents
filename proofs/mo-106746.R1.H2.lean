import OMAReductions.R_mo_106746_R1

/-!
# Step mo-106746.R1.H2: darts of Johnson graphs and the Euler face bound

* Every vertex `S` of `johnson n k` has degree `k*(n-k)`: its neighbours are obtained by
  exchanging one element of `S` for one element outside `S`. Summing degrees counts darts.
* A rotation system exists: rotate each fibre of `Dart.fst` cyclically.
* If every degree is at least two, no face has one or two darts, so `3 * faces <= darts`.
* For every permutation, the number of its cycles (fixed points included) has the parity
  given by its sign (proved with cycle factors). Applied to a rotation, to the reversal of
  darts and to the face permutation, this gives `faces = V + E (mod 2)`.
* For Johnson graphs of degree at least two, `3V <= E + 6`. Hence every rotation gives an
  element of the genus set, and the least element satisfies the stated bound.
-/

open OMA.S_mo_106746

namespace OMA.Sol106746H2

/-! ### Permutations -/

theorem pow_apply_invariant {α β : Type*} (f : Equiv.Perm α) (g : α → β)
    (hg : ∀ x, g (f x) = g x) (i : ℕ) (x : α) : g ((f ^ i) x) = g x := by
  induction i with
  | zero => rw [pow_zero, Equiv.Perm.one_apply]
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hg, ih]

theorem sameCycle_invariant {α β : Type*} [Finite α] (f : Equiv.Perm α) (g : α → β)
    (hg : ∀ x, g (f x) = g x) {x y : α} (h : f.SameCycle x y) : g x = g y := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  exact (pow_apply_invariant f g hg i x).symm

theorem conj_pow_apply {α γ : Type*} (e : α ≃ γ) (σ : Equiv.Perm γ) (i : ℕ) (x : α) :
    ((e.trans (σ.trans e.symm) : Equiv.Perm α) ^ i) x = e.symm ((σ ^ i) (e x)) := by
  induction i with
  | zero => simp only [pow_zero, Equiv.Perm.one_apply, Equiv.symm_apply_apply]
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ' σ, Equiv.Perm.mul_apply]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]

/-- Rotate every fibre of a sigma type. -/
def rotSigma {β : Type*} (m : β → ℕ) : Equiv.Perm (Σ b : β, Fin (m b)) :=
  Equiv.sigmaCongrRight (fun b => finRotate (m b))

theorem rotSigma_pow_apply {β : Type*} (m : β → ℕ) (i : ℕ) (b : β) (x : Fin (m b)) :
    ((rotSigma m) ^ i) ⟨b, x⟩ = ⟨b, ((finRotate (m b)) ^ i) x⟩ := by
  induction i with
  | zero => simp only [pow_zero, Equiv.Perm.one_apply]
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ' (finRotate (m b)), Equiv.Perm.mul_apply]
    rfl

theorem finRotate_exists_pow (m : ℕ) (x y : Fin m) : ∃ i : ℕ, ((finRotate m) ^ i) x = y := by
  by_cases hm : 2 ≤ m
  · have hx : finRotate m x ≠ x := Equiv.Perm.mem_support.1
      (by rw [support_finRotate_of_le hm]; exact Finset.mem_univ x)
    have hy : finRotate m y ≠ y := Equiv.Perm.mem_support.1
      (by rw [support_finRotate_of_le hm]; exact Finset.mem_univ y)
    exact ((isCycle_finRotate_of_le hm).sameCycle hx hy).exists_nat_pow_eq
  · refine ⟨0, ?_⟩
    rw [pow_zero, Equiv.Perm.one_apply]
    apply Fin.ext
    have hx := x.isLt
    have hy := y.isLt
    omega

theorem rotSigma_exists_pow {β : Type*} (m : β → ℕ) (p q : Σ b : β, Fin (m b))
    (h : p.1 = q.1) : ∃ i : ℕ, ((rotSigma m) ^ i) p = q := by
  obtain ⟨b, x⟩ := p
  obtain ⟨b', y⟩ := q
  obtain rfl : b = b' := h
  obtain ⟨i, hi⟩ := finRotate_exists_pow (m b) x y
  exact ⟨i, by rw [rotSigma_pow_apply, hi]⟩

/-- The fibres of `f`, each one enumerated. -/
noncomputable def fibreEquiv {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) :
    α ≃ Σ b : β, Fin (Fintype.card {x // f x = b}) :=
  (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight (fun b => Fintype.equivFin {x // f x = b}))

theorem fibreEquiv_fst {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) (x : α) :
    (fibreEquiv f x).1 = f x := rfl

theorem fibreEquiv_symm {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β)
    (p : Σ b : β, Fin (Fintype.card {x // f x = b})) : f ((fibreEquiv f).symm p) = p.1 :=
  ((Fintype.equivFin {x // f x = p.1}).symm p.2).2

theorem exists_perm_sameCycle_iff {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) :
    ∃ r : Equiv.Perm α, ∀ x y, r.SameCycle x y ↔ f x = f y := by
  refine ⟨(fibreEquiv f).trans ((rotSigma (fun b => Fintype.card {x // f x = b})).trans
    (fibreEquiv f).symm), fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine sameCycle_invariant _ f (fun z => ?_) h
    exact (fibreEquiv_symm f
      ((rotSigma (fun b => Fintype.card {x // f x = b})) (fibreEquiv f z))).trans
      (fibreEquiv_fst f z)
  · obtain ⟨i, hi⟩ := rotSigma_exists_pow (fun b => Fintype.card {x // f x = b})
      (fibreEquiv f x) (fibreEquiv f y) h
    refine ⟨(i : ℤ), ?_⟩
    rw [zpow_natCast, conj_pow_apply, hi, Equiv.symm_apply_apply]

theorem three_mul_card_quot_le {X : Type*} [Finite X] (φ : Equiv.Perm X)
    (h1 : ∀ d, φ d ≠ d) (h2 : ∀ d, φ (φ d) ≠ d) :
    3 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid φ)) ≤ Nat.card X := by
  have key : ∀ (x : X) (a b : ℕ), a < 3 → b < 3 → (φ ^ a) x = (φ ^ b) x → a = b := by
    intro x a b ha hb h
    have h1' : φ (φ x) ≠ φ x := fun h' => h1 x (φ.injective h')
    have e0 : (φ ^ 0) x = x := by rw [pow_zero, Equiv.Perm.one_apply]
    have e1 : (φ ^ 1) x = φ x := by rw [pow_one]
    have e2 : (φ ^ 2) x = φ (φ x) := by rw [sq, Equiv.Perm.mul_apply]
    obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    all_goals obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    · rfl
    · rw [e0, e1] at h; exact absurd h.symm (h1 x)
    · rw [e0, e2] at h; exact absurd h.symm (h2 x)
    · rw [e1, e0] at h; exact absurd h (h1 x)
    · rfl
    · rw [e1, e2] at h; exact absurd h.symm h1'
    · rw [e2, e0] at h; exact absurd h (h2 x)
    · rw [e2, e1] at h; exact absurd h h1'
    · rfl
  have hsc : ∀ (x : X) (a : ℕ),
      Quotient.mk (Equiv.Perm.SameCycle.setoid φ) ((φ ^ a) x) = Quotient.mk _ x :=
    fun x _ => Quotient.sound (Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl φ x))
  have hg : Function.Injective
      (fun p : Quotient (Equiv.Perm.SameCycle.setoid φ) × Fin 3 => (φ ^ (p.2 : ℕ)) p.1.out) := by
    rintro ⟨c, a⟩ ⟨c', b⟩ h
    have h' : (φ ^ (a : ℕ)) c.out = (φ ^ (b : ℕ)) c'.out := h
    have hc : c = c' := by
      rw [← Quotient.out_eq c, ← Quotient.out_eq c', ← hsc c.out a, ← hsc c'.out b, h']
    subst hc
    exact Prod.ext rfl (Fin.ext (key c.out a b a.isLt b.isLt h'))
  have hcard := Nat.card_le_card_of_injective _ hg
  rw [Nat.card_prod, Nat.card_fin] at hcard
  omega

/-- A chosen point in the support of a cycle factor. -/
noncomputable def cyclePt {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X)
    (c : {c // c ∈ σ.cycleFactorsFinset}) : X :=
  Classical.choose (Equiv.Perm.mem_cycleFactorsFinset_iff.1 c.2).1.nonempty_support

theorem cyclePt_mem {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X)
    (c : {c // c ∈ σ.cycleFactorsFinset}) : cyclePt σ c ∈ (c.1 : Equiv.Perm X).support :=
  Classical.choose_spec (Equiv.Perm.mem_cycleFactorsFinset_iff.1 c.2).1.nonempty_support

/-- Fixed points and cycle factors give the cycles of `σ`. -/
noncomputable def classMap {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) :
    {x // x ∈ σ.supportᶜ} ⊕ {c // c ∈ σ.cycleFactorsFinset} →
      Quotient (Equiv.Perm.SameCycle.setoid σ) :=
  Sum.elim (fun x => Quotient.mk _ x.1) (fun c => Quotient.mk _ (cyclePt σ c))

theorem card_quot_add_card_support {X : Type*} [Fintype X] [DecidableEq X]
    (σ : Equiv.Perm X) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) + σ.support.card =
      Fintype.card X + σ.cycleFactorsFinset.card := by
  have hfix : ∀ x : {x // x ∈ σ.supportᶜ}, σ x.1 = x.1 := fun x => by
    by_contra h
    exact (Finset.mem_compl.1 x.2) (Equiv.Perm.mem_support.2 h)
  have hmem : ∀ c : {c // c ∈ σ.cycleFactorsFinset}, cyclePt σ c ∈ σ.support := fun c =>
    Equiv.Perm.mem_cycleFactorsFinset_support_le c.2 (cyclePt_mem σ c)
  have hf : Function.Injective (classMap σ) := by
    rintro (x | c) (y | c') h
    · have h1 : σ.SameCycle x.1 y.1 := Quotient.exact h
      exact congrArg Sum.inl (Subtype.ext (h1.eq_of_left (hfix x)))
    · exfalso
      have h1 : σ.SameCycle x.1 (cyclePt σ c') := Quotient.exact h
      have h2 := hmem c'
      rw [← h1.eq_of_left (hfix x), Equiv.Perm.mem_support] at h2
      exact h2 (hfix x)
    · exfalso
      have h1 : σ.SameCycle y.1 (cyclePt σ c) := Quotient.exact h.symm
      have h2 := hmem c
      rw [← h1.eq_of_left (hfix y), Equiv.Perm.mem_support] at h2
      exact h2 (hfix y)
    · have h1 : σ.SameCycle (cyclePt σ c) (cyclePt σ c') := Quotient.exact h
      have e1 := Equiv.Perm.cycle_is_cycleOf (cyclePt_mem σ c) c.2
      have e2 := Equiv.Perm.cycle_is_cycleOf (cyclePt_mem σ c') c'.2
      exact congrArg Sum.inr (Subtype.ext (e1.trans (h1.cycleOf_eq.trans e2.symm)))
  have hs : Function.Surjective (classMap σ) := by
    intro q
    refine Quotient.inductionOn q (fun x => ?_)
    by_cases hx : σ x = x
    · exact ⟨Sum.inl ⟨x, Finset.mem_compl.2 (fun h => (Equiv.Perm.mem_support.1 h) hx)⟩, rfl⟩
    · have hc : σ.cycleOf x ∈ σ.cycleFactorsFinset :=
        Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Equiv.Perm.mem_support.2 hx)
      refine ⟨Sum.inr ⟨σ.cycleOf x, hc⟩, ?_⟩
      have h1 := (Equiv.Perm.mem_support_cycleOf_iff.1 (cyclePt_mem σ ⟨σ.cycleOf x, hc⟩)).1
      exact Quotient.sound h1.symm
  have hcard := Nat.card_congr (Equiv.ofBijective (classMap σ) ⟨hf, hs⟩)
  rw [Nat.card_sum, Nat.card_eq_finsetCard, Nat.card_eq_finsetCard, Finset.card_compl] at hcard
  have hle := σ.support.card_le_univ
  omega

theorem units_neg_one_pow_mod (a : ℕ) : ((-1 : ℤˣ) ^ a) = (-1) ^ (a % 2) := by
  conv_lhs => rw [← Nat.div_add_mod a 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

theorem units_one_ne_neg_one : (1 : ℤˣ) ≠ -1 := by
  intro h
  have h' := congrArg Units.val h
  rw [Units.val_one, Units.val_neg, Units.val_one] at h'
  omega

theorem mod_two_eq_of_neg_one_pow_eq {a b : ℕ} (h : ((-1 : ℤˣ) ^ a) = (-1) ^ b) :
    a % 2 = b % 2 := by
  rw [units_neg_one_pow_mod a, units_neg_one_pow_mod b] at h
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · omega
  · rw [ha, hb, pow_zero, pow_one] at h
    exact absurd h units_one_ne_neg_one
  · rw [ha, hb, pow_zero, pow_one] at h
    exact absurd h.symm units_one_ne_neg_one
  · omega

/-- The sign of a permutation determines the parity of its number of cycles. -/
theorem sign_eq_neg_one_pow {X : Type*} [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) :
    Equiv.Perm.sign σ =
      (-1) ^ (Fintype.card X + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))) := by
  rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sum_cycleType]
  have h1 : Multiset.card σ.cycleType = σ.cycleFactorsFinset.card := Multiset.card_map _ _
  have h2 := card_quot_add_card_support σ
  have h3 := σ.support.card_le_univ
  rw [h1, units_neg_one_pow_mod, units_neg_one_pow_mod (Fintype.card X + _)]
  congr 1
  omega

/-! ### Rotation systems -/

section Graph

variable {V : Type*}

theorem symm_fst' {G : SimpleGraph V} (d : G.Dart) : d.symm.fst = d.snd := rfl

theorem rot_fst {G : SimpleGraph V} {r : Equiv.Perm G.Dart} (hr : isRotation G r)
    (d : G.Dart) : (r d).fst = d.fst :=
  ((hr d (r d)).1 (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl r d))).symm

theorem phi_apply {G : SimpleGraph V} (r : Equiv.Perm G.Dart) (d : G.Dart) :
    (r * reverseDart G) d = r d.symm := rfl

theorem phi_ne {G : SimpleGraph V} {r : Equiv.Perm G.Dart} (hr : isRotation G r)
    (d : G.Dart) : (r * reverseDart G) d ≠ d := by
  intro h
  have h1 : ((r * reverseDart G) d).fst = d.snd := by
    rw [phi_apply, rot_fst hr, symm_fst']
  rw [h] at h1
  exact d.fst_ne_snd h1

theorem phi_phi_ne [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : Equiv.Perm G.Dart} (hr : isRotation G r) (hdeg : ∀ v, 2 ≤ G.degree v)
    (d : G.Dart) : (r * reverseDart G) ((r * reverseDart G) d) ≠ d := by
  intro h
  rw [phi_apply, phi_apply] at h
  have h2 : (r d.symm).snd = d.fst := by
    have h' : (r (r d.symm).symm).fst = d.fst := congrArg (fun x : G.Dart => x.fst) h
    rwa [rot_fst hr, symm_fst'] at h'
  have h1 : (r d.symm).fst = d.snd := by rw [rot_fst hr, symm_fst']
  have hfix : r d.symm = d.symm := SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
  have hall : ∀ x : G.Dart, x.fst = d.snd → x = d.symm := by
    intro x hx
    have hsc : r.SameCycle d.symm x := (hr d.symm x).2 (by rw [symm_fst', hx])
    exact (hsc.eq_of_left hfix).symm
  have hsub : (Finset.univ.filter fun x : G.Dart => x.fst = d.snd) ⊆ {d.symm} := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_singleton]
    exact hall x hx.2
  have hcard := Finset.card_le_card hsub
  rw [SimpleGraph.dart_fst_fiber_card_eq_degree, Finset.card_singleton] at hcard
  have h3 := hdeg d.snd
  omega

theorem three_mul_faces_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : Equiv.Perm G.Dart} (hr : isRotation G r)
    (hdeg : ∀ v, 2 ≤ G.degree v) : 3 * faces G r ≤ Nat.card G.Dart :=
  three_mul_card_quot_le (r * reverseDart G) (phi_ne hr) (phi_phi_ne hr hdeg)

theorem exists_rotation [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ r : Equiv.Perm G.Dart, isRotation G r := by
  obtain ⟨r, hr⟩ := exists_perm_sameCycle_iff (fun d : G.Dart => d.fst)
  exact ⟨r, hr⟩

theorem card_quot_rotation {G : SimpleGraph V} {r : Equiv.Perm G.Dart}
    (hr : isRotation G r) (hex : ∀ v, ∃ d : G.Dart, d.fst = v) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid r)) = Nat.card V := by
  apply Nat.card_congr
  refine Equiv.ofBijective (Quotient.lift (fun d : G.Dart => d.fst) (fun a b h => (hr a b).1 h))
    ⟨?_, ?_⟩
  · intro q q'
    refine Quotient.inductionOn₂ q q' (fun a b h => ?_)
    exact Quotient.sound ((hr a b).2 h)
  · intro v
    obtain ⟨d, hd⟩ := hex v
    exact ⟨Quotient.mk _ d, hd⟩

theorem card_quot_reverse [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (reverseDart G))) = G.edgeFinset.card := by
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine Equiv.ofBijective (Quotient.lift (fun d : G.Dart => (⟨d.edge, d.edge_mem⟩ : G.edgeSet))
    (fun a b h => Subtype.ext (sameCycle_invariant (reverseDart G) (fun d : G.Dart => d.edge)
      (fun d => d.edge_symm) h))) ⟨?_, ?_⟩
  · intro q q'
    refine Quotient.inductionOn₂ q q' (fun a b h => ?_)
    have h' : a.edge = b.edge := congrArg Subtype.val h
    rcases (SimpleGraph.dart_edge_eq_iff a b).1 h' with rfl | rfl
    · rfl
    · exact Quotient.sound (show (reverseDart G).SameCycle b.symm b from
        ⟨1, by rw [zpow_one]; exact SimpleGraph.Dart.symm_symm b⟩)
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h u w => exact ⟨Quotient.mk _ ⟨(u, w), by simpa using he⟩, rfl⟩

theorem faces_parity [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : Equiv.Perm G.Dart} (hr : isRotation G r) (hex : ∀ v, ∃ d : G.Dart, d.fst = v) :
    (faces G r + Nat.card V + Nat.card G.Dart / 2) % 2 = 0 := by
  have h1 := sign_eq_neg_one_pow (r * reverseDart G)
  rw [Equiv.Perm.sign_mul, sign_eq_neg_one_pow r, sign_eq_neg_one_pow (reverseDart G),
    ← pow_add] at h1
  have h4 := mod_two_eq_of_neg_one_pow_eq h1
  rw [card_quot_rotation hr hex, card_quot_reverse G] at h4
  have h5 := G.dart_card_eq_twice_card_edges
  have h6 : faces G r = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (r * reverseDart G))) :=
    rfl
  rw [h6, Nat.card_eq_fintype_card (α := G.Dart)]
  omega

theorem sInf_le_bound {S : Set ℕ} {P : ℕ → Prop} (hne : S.Nonempty) (hP : ∀ g ∈ S, P g) :
    P (sInf S) :=
  hP _ (Nat.sInf_mem hne)

theorem genus_bound [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, 2 ≤ G.degree v) (hV : 3 * Nat.card V ≤ Nat.card G.Dart / 2 + 6)
    (hD : Nat.card G.Dart ≠ 0) :
    12 + Nat.card G.Dart ≤ 12 * orientableGenus G + 6 * Nat.card V := by
  have hex : ∀ v, ∃ d : G.Dart, d.fst = v := fun v => by
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).1 (by have h0 := hdeg v; omega)
    exact ⟨⟨(v, w), hw⟩, rfl⟩
  have heven : Nat.card G.Dart % 2 = 0 := by
    rw [Nat.card_eq_fintype_card, G.dart_card_eq_twice_card_edges]
    omega
  obtain ⟨r0, hr0⟩ := exists_rotation G
  have hF0 := three_mul_faces_le hr0 hdeg
  have hP0 := faces_parity hr0 hex
  unfold orientableGenus
  rw [if_neg hD]
  refine sInf_le_bound (P := fun g => 12 + Nat.card G.Dart ≤ 12 * g + 6 * Nat.card V) ?_ ?_
  · exact ⟨(2 + Nat.card G.Dart / 2 - Nat.card V - faces G r0) / 2, r0, hr0, by omega⟩
  · rintro g ⟨r, hr, hg⟩
    have hF := three_mul_faces_le hr hdeg
    show 12 + Nat.card G.Dart ≤ 12 * g + 6 * Nat.card V
    omega

end Graph

/-! ### Johnson graphs -/

section Exchange

variable {α : Type*} [DecidableEq α]

theorem exch_inj {S : Finset α} {a b a' b' : α} (ha : a ∈ S) (hb : b ∉ S)
    (h : insert b (S.erase a) = insert b' (S.erase a')) : a = a' ∧ b = b' := by
  have h1 : b ∈ insert b' (S.erase a') := by
    rw [← h]
    exact Finset.mem_insert_self b _
  have h2 : a ∉ insert b' (S.erase a') := by
    rw [← h]
    intro hmem
    rcases Finset.mem_insert.1 hmem with hab | hmem'
    · exact hb (by rw [← hab]; exact ha)
    · exact (Finset.mem_erase.1 hmem').1 rfl
  constructor
  · by_contra hne
    exact h2 (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, ha⟩))
  · rcases Finset.mem_insert.1 h1 with h3 | h3
    · exact h3
    · exact absurd (Finset.mem_erase.1 h3).2 hb

theorem exch_surj {S T : Finset α} {k : ℕ} (hS : S.card = k) (hT : T.card = k)
    (hST : (S ∩ T).card + 1 = k) : ∃ a ∈ S, ∃ b, b ∉ S ∧ T = insert b (S.erase a) := by
  have e1 := Finset.card_sdiff_add_card_inter S T
  have e2 := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm] at e2
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show (S \ T).card = 1 by omega)
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (show (T \ S).card = 1 by omega)
  have haST : a ∈ S \ T := by
    rw [ha]
    exact Finset.mem_singleton_self a
  have hbTS : b ∈ T \ S := by
    rw [hb]
    exact Finset.mem_singleton_self b
  rw [Finset.mem_sdiff] at haST hbTS
  refine ⟨a, haST.1, b, hbTS.2, ?_⟩
  ext x
  rw [Finset.mem_insert, Finset.mem_erase]
  constructor
  · intro hx
    by_cases hxS : x ∈ S
    · exact Or.inr ⟨fun hxa => haST.2 (by rw [← hxa]; exact hx), hxS⟩
    · left
      have hx' : x ∈ T \ S := Finset.mem_sdiff.2 ⟨hx, hxS⟩
      rw [hb] at hx'
      exact Finset.mem_singleton.1 hx'
  · rintro (rfl | ⟨hxa, hxS⟩)
    · exact hbTS.1
    · by_contra hxT
      have hx' : x ∈ S \ T := Finset.mem_sdiff.2 ⟨hxS, hxT⟩
      rw [ha] at hx'
      exact hxa (Finset.mem_singleton.1 hx')

end Exchange

instance johnsonDecAdj (n k : ℕ) : DecidableRel (johnson n k).Adj := fun S T =>
  inferInstanceAs (Decidable (S ≠ T ∧ (S.val ∩ T.val).card + 1 = k))

/-- Exchange `a ∈ S` for `b ∉ S`. -/
def exchV {n k : ℕ} (S : Vertex n k) (a b : Fin n) (ha : a ∈ S.val) (hb : b ∉ S.val) :
    Vertex n k :=
  ⟨insert b (S.val.erase a), by
    have h1 : 0 < S.val.card := Finset.card_pos.2 ⟨a, ha⟩
    have h2 := S.prop
    rw [Finset.card_insert_of_notMem (show b ∉ S.val.erase a from
      fun h => hb (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem ha]
    omega⟩

theorem exchV_adj {n k : ℕ} (S : Vertex n k) (a b : Fin n) (ha : a ∈ S.val) (hb : b ∉ S.val) :
    (johnson n k).Adj S (exchV S a b ha hb) := by
  show S ≠ exchV S a b ha hb ∧ (S.val ∩ (exchV S a b ha hb).val).card + 1 = k
  refine ⟨fun h => hb ?_, ?_⟩
  · rw [h]
    exact Finset.mem_insert_self b _
  · show (S.val ∩ insert b (S.val.erase a)).card + 1 = k
    rw [Finset.inter_insert_of_notMem hb, Finset.inter_eq_right.2 (Finset.erase_subset a S.val),
      Finset.card_erase_of_mem ha]
    have h1 : 0 < S.val.card := Finset.card_pos.2 ⟨a, ha⟩
    have h2 := S.prop
    omega

theorem johnson_degree (n k : ℕ) (S : Vertex n k) : (johnson n k).degree S = k * (n - k) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hS : (S.val ×ˢ S.valᶜ).card = k * (n - k) := by
    rw [Finset.card_product, Finset.card_compl, S.prop, Fintype.card_fin]
  rw [← hS]
  symm
  refine Finset.card_bij (fun p hp => exchV S p.1 p.2 (Finset.mem_product.1 hp).1
    (Finset.mem_compl.1 (Finset.mem_product.1 hp).2)) ?_ ?_ ?_
  · intro p hp
    rw [SimpleGraph.mem_neighborFinset]
    exact exchV_adj S _ _ _ _
  · intro p hp q hq h
    have h' : insert p.2 (S.val.erase p.1) = insert q.2 (S.val.erase q.1) :=
      congrArg Subtype.val h
    obtain ⟨e1, e2⟩ := exch_inj (Finset.mem_product.1 hp).1
      (Finset.mem_compl.1 (Finset.mem_product.1 hp).2) h'
    exact Prod.ext e1 e2
  · intro T hT
    rw [SimpleGraph.mem_neighborFinset] at hT
    obtain ⟨-, hcard⟩ := hT
    obtain ⟨a, ha, b, hb, hTeq⟩ := exch_surj S.prop T.prop hcard
    exact ⟨(a, b), Finset.mem_product.2 ⟨ha, Finset.mem_compl.2 hb⟩, Subtype.ext hTeq.symm⟩

theorem johnson_vertex_card (n k : ℕ) : Nat.card (Vertex n k) = n.choose k := by
  rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin]

theorem johnson_dart_card (n k : ℕ) :
    Nat.card (johnson n k).Dart = n.choose k * (k * (n - k)) := by
  rw [Nat.card_eq_fintype_card, SimpleGraph.dart_card_eq_sum_degrees]
  simp only [johnson_degree, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, johnson_vertex_card]

theorem johnson_count_bound (n k : ℕ) (h : 2 ≤ k * (n - k)) :
    6 * n.choose k ≤ n.choose k * (k * (n - k)) + 12 := by
  rcases Nat.lt_or_ge (k * (n - k)) 6 with h6 | h6
  · have hm : 0 < n - k := by
      rcases Nat.eq_zero_or_pos (n - k) with h0 | h0
      · rw [h0, Nat.mul_zero] at h
        omega
      · exact h0
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, Nat.zero_mul] at h
        omega
      · exact h0
    obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
    rw [Nat.add_sub_cancel_left] at h h6 hm ⊢
    have hk5 : k ≤ 5 := by
      have h7 := Nat.le_mul_of_pos_right k hm
      omega
    have hm5 : m ≤ 5 := by
      have h7 := Nat.le_mul_of_pos_left m hk
      omega
    interval_cases k <;> interval_cases m <;> first | omega | decide
  · have h7 := Nat.mul_le_mul_left (n.choose k) h6
    omega

end OMA.Sol106746H2

theorem OMA.solution : OMA.R_mo_106746_R1.H2 := by
  intro n k
  refine ⟨OMA.Sol106746H2.johnson_dart_card n k, fun h => ?_⟩
  have hV := OMA.Sol106746H2.johnson_vertex_card n k
  have hD := OMA.Sol106746H2.johnson_dart_card n k
  have hb := OMA.Sol106746H2.johnson_count_bound n k h
  have hkn : k ≤ n := by
    by_contra hkn
    have h0 : n - k = 0 := by omega
    rw [h0, Nat.mul_zero] at h
    omega
  have hpos : 0 < n.choose k := Nat.choose_pos hkn
  have hd2 : 2 ≤ n.choose k * (k * (n - k)) := le_trans h (Nat.le_mul_of_pos_left _ hpos)
  have key := OMA.Sol106746H2.genus_bound (johnson n k)
    (fun v => by rw [OMA.Sol106746H2.johnson_degree]; exact h)
    (by rw [hD, hV]; omega) (by rw [hD]; omega)
  rw [hD, hV] at key
  rw [hD]
  exact key
