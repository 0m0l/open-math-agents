import OMAReductions.R_mo_106746_R1

/-!
Glue a copy of the complete graph for each common core of size t-1.
Keep track of both facial and vertex orbits and splice the vertex cycles
until each vertex carries only one. Complementation deals with large k.

The helper lemmas in OMA.Sol106746H2 are from moopmopper's proof
proofs/mo-106746.R1.H2.lean (PR 226833), used here for rotation parity,
Euler feasibility, and Johnson degrees. The construction follows the
clique decomposition of evstki's reduction (PR 193916). See also
sunidhiashtekar's note on the problem page describing this splice bound.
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

open OMA.S_mo_106746 OMA.Sol106746H2 Equiv Equiv.Perm
open scoped Classical
noncomputable section
namespace JohnsonGlue

private theorem swap_invariant_map {X Y : Type} (f : X → Y) {a b : X} (h : f a = f b)
    (x : X) : f (Equiv.swap a b x) = f x := by
  by_cases ha : x = a
  · rw [ha, Equiv.swap_apply_left, h]
  by_cases hb : x = b
  · rw [hb, Equiv.swap_apply_right, h]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

/-- Merging the two old classes gives a label constant along each new cycle.
One extra label recovers the possibly missing old class. -/
theorem swap_loss {X : Type} [Finite X] (σ : Perm X) (a b : X) :
    Nat.card (Quotient (SameCycle.setoid σ)) ≤
      Nat.card (Quotient (SameCycle.setoid (Equiv.swap a b * σ))) + 1 := by
  let τ := Equiv.swap a b * σ
  let q := Quotient.mk (SameCycle.setoid σ)
  let f := fun x : X => if q x = q b then q a else q x
  have he : f a = f b := by simp [f]
  have hi : ∀ x, f (τ x) = f x := by
    intro x
    have hc : q (σ x) = q x := Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl σ x))
    change f (Equiv.swap a b (σ x)) = f x
    rw [swap_invariant_map f he]
    simp only [f,hc]
  let F : Quotient (SameCycle.setoid τ) → Quotient (SameCycle.setoid σ) :=
    Quotient.lift f (fun _ _ h => sameCycle_invariant τ f hi h)
  let G := fun o : Option (Quotient (SameCycle.setoid τ)) => o.elim (q b) F
  have hG : Function.Surjective G := by
    intro y
    refine Quotient.inductionOn y (fun x => ?_)
    by_cases h : q x = q b
    · exact ⟨none, h.symm⟩
    · refine ⟨some (Quotient.mk _ x), ?_⟩
      change f x = q x
      exact if_neg h
  rw [← Finite.card_option]
  exact Nat.card_le_card_of_surjective G hG

/-- Starting at a, the swapped permutation follows the old orbit until the
return edge, which now leads to b. -/
theorem swap_joins {X : Type} [Finite X] (σ : Perm X) (a b : X)
    (hne : ¬σ.SameCycle a b) : (Equiv.swap a b * σ).SameCycle a b := by
  let τ := Equiv.swap a b * σ
  have walk : ∀ n : ℕ, τ.SameCycle a ((σ ^ n) a) := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_apply]
    | succ n ih =>
      rw [pow_succ', mul_apply]
      by_cases ha : σ ((σ ^ n) a) = a
      · rw [ha]
      have hb : σ ((σ ^ n) a) ≠ b := by
        intro h
        apply hne
        rw [← h, sameCycle_apply_right, sameCycle_pow_right]
      have h := ih.apply_right
      change τ.SameCycle a (Equiv.swap a b (σ ((σ ^ n) a))) at h
      rw [Equiv.swap_apply_of_ne_of_ne ha hb] at h
      exact h
  have hpre : σ.SameCycle a (σ.symm a) := sameCycle_symm_apply_right.mpr SameCycle.rfl
  obtain ⟨n,hn⟩ := hpre.exists_nat_pow_eq
  have h := (walk n).apply_right
  change τ.SameCycle a (Equiv.swap a b (σ ((σ ^ n) a))) at h
  rw [hn, Equiv.apply_symm_apply, Equiv.swap_apply_left] at h
  exact h

theorem swap_gain {X : Type} [Finite X] (σ : Perm X) (a b : X)
    (hne : ¬σ.SameCycle a b) :
    Nat.card (Quotient (SameCycle.setoid (Equiv.swap a b * σ))) <
      Nat.card (Quotient (SameCycle.setoid σ)) := by
  let τ := Equiv.swap a b * σ
  let q := Quotient.mk (SameCycle.setoid τ)
  have he : q a = q b := Quotient.sound (swap_joins σ a b hne)
  have hi : ∀ x, q (σ x) = q x := by
    intro x
    rw [← swap_invariant_map q he (σ x)]
    exact Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl τ x))
  let F : Quotient (SameCycle.setoid σ) → Quotient (SameCycle.setoid τ) :=
    Quotient.lift q (fun _ _ h => sameCycle_invariant σ q hi h)
  have hF : Function.Surjective F := by
    intro y
    exact Quotient.inductionOn y (fun x => ⟨Quotient.mk _ x, rfl⟩)
  by_contra! h
  have inj := (hF.bijective_of_nat_card_le h).1
  apply hne
  exact Quotient.exact (inj (a₁ := Quotient.mk _ a) (a₂ := Quotient.mk _ b) he)

/-- Splice two cycles at the same vertex until each vertex supports just
one cycle. Each splice decreases the number of faces by at most one. -/
theorem splice {V : Type} [Finite V] (G : SimpleGraph V)
    (hex : ∀ v, ∃ d : G.Dart, d.fst = v) (r : Perm G.Dart)
    (hf : ∀ d, (r d).fst = d.fst) :
    ∃ ρ : Perm G.Dart, isRotation G ρ ∧
      faces G r + Nat.card V ≤ faces G ρ + Nat.card (Quotient (SameCycle.setoid r)) := by
  let := Fintype.ofFinite V
  generalize hn : Nat.card (Quotient (SameCycle.setoid r)) = n
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    by_cases h : ∀ a b : G.Dart, a.fst = b.fst → r.SameCycle a b
    · have hrot : isRotation G r := fun a b =>
        ⟨fun hab => sameCycle_invariant r (fun d => d.fst) hf hab, h a b⟩
      exact ⟨r,hrot,by rw [← hn, card_quot_rotation hrot hex]⟩
    push Not at h
    obtain ⟨a,b,he,hne⟩ := h
    let r' := @Equiv.swap G.Dart (Classical.typeDecidableEq _) a b * r
    have hg : Nat.card (Quotient (SameCycle.setoid r')) < n := by
      rw [← hn]
      exact swap_gain r a b hne
    have hf' : ∀ d, (r' d).fst = d.fst := fun d =>
      (swap_invariant_map (fun x : G.Dart => x.fst) he (r d)).trans (hf d)
    obtain ⟨ρ,hρ,hbound⟩ := ih _ hg r' hf' rfl
    have hl : faces G r ≤ faces G r' + 1 := by
      have hl' := swap_loss (r * reverseDart G) a b
      rw [← mul_assoc] at hl'
      exact hl'
    exact ⟨ρ,hρ,by omega⟩

/-! Each oriented edge of a Johnson graph belongs to the unique clique
whose base is the intersection of its two endpoints. -/

private def labelComplement {n t : ℕ} (ht : 0 < t) (htn : t < n) (b : Vertex n (t-1)) :
    Fin (n-t+1) ≃ ↥(b.valᶜ) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_compl, Fintype.card_fin, b.prop]
    omega)

private def cliquePoint {n t : ℕ} (ht : 0 < t) (htn : t < n) (b : Vertex n (t-1))
    (i : Fin (n-t+1)) : Vertex n t :=
  ⟨insert (labelComplement ht htn b i).val b.val, by
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp (labelComplement ht htn b i).prop),
      b.prop]
    omega⟩

private theorem cliquePoint_inj {n t : ℕ} (ht : 0 < t) (htn : t < n)
    (b : Vertex n (t-1)) : Function.Injective (cliquePoint ht htn b) := by
  intro i j h
  have eq : insert (labelComplement ht htn b i).val b.val =
      insert (labelComplement ht htn b j).val b.val := congrArg Subtype.val h
  have hmem := Finset.mem_insert_self (labelComplement ht htn b i).val b.val
  rw [eq] at hmem
  apply (labelComplement ht htn b).injective
  exact Subtype.ext ((Finset.mem_insert.mp hmem).resolve_right
    (Finset.mem_compl.mp (labelComplement ht htn b i).prop))

private theorem cliquePoint_inter {n t : ℕ} (ht : 0 < t) (htn : t < n)
    (b : Vertex n (t-1)) {i j : Fin (n-t+1)} (hne : i ≠ j) :
    (cliquePoint ht htn b i).val ∩ (cliquePoint ht htn b j).val = b.val := by
  have ne : (labelComplement ht htn b i).val ≠ (labelComplement ht htn b j).val :=
    fun h => hne ((labelComplement ht htn b).injective (Subtype.ext h))
  have miss : (labelComplement ht htn b i).val ∉ insert (labelComplement ht htn b j).val b.val :=
    fun h => (Finset.mem_compl.mp (labelComplement ht htn b i).prop)
      ((Finset.mem_insert.mp h).resolve_left ne)
  dsimp only [cliquePoint]
  rw [Finset.insert_inter_of_notMem miss,
    Finset.inter_insert_of_notMem (Finset.mem_compl.mp (labelComplement ht htn b j).prop),
    Finset.inter_self]

private def coverDart {n t : ℕ} (ht : 0 < t) (htn : t < n)
    (x : Vertex n (t-1) × (⊤ : SimpleGraph (Fin (n-t+1))).Dart) :
    (johnson n t).Dart :=
  ⟨(cliquePoint ht htn x.1 x.2.fst, cliquePoint ht htn x.1 x.2.snd),
    (cliquePoint_inj ht htn x.1).ne x.2.fst_ne_snd, by
      change ((cliquePoint ht htn x.1 x.2.fst).val ∩
        (cliquePoint ht htn x.1 x.2.snd).val).card + 1 = t
      rw [cliquePoint_inter ht htn x.1 x.2.fst_ne_snd, x.1.prop]
      omega⟩

private theorem coverDart_inj {n t : ℕ} (ht : 0 < t) (htn : t < n) :
    Function.Injective (coverDart ht htn) := by
  rintro ⟨b,d⟩ ⟨b',d'⟩ eq
  have h₁ : cliquePoint ht htn b d.fst = cliquePoint ht htn b' d'.fst :=
    congrArg (fun x : (johnson n t).Dart => x.fst) eq
  have h₂ : cliquePoint ht htn b d.snd = cliquePoint ht htn b' d'.snd :=
    congrArg (fun x : (johnson n t).Dart => x.snd) eq
  have hb : b = b' := by
    apply Subtype.ext
    rw [← cliquePoint_inter ht htn b d.fst_ne_snd,
      ← cliquePoint_inter ht htn b' d'.fst_ne_snd, h₁,h₂]
  subst b'
  exact Prod.ext rfl (SimpleGraph.Dart.ext d d' (Prod.ext (cliquePoint_inj ht htn b h₁)
    (cliquePoint_inj ht htn b h₂)))

private theorem cliqueDart_count (m : ℕ) :
    Nat.card (⊤ : SimpleGraph (Fin m)).Dart = m*(m-1) := by
  rw [Nat.card_eq_fintype_card, SimpleGraph.dart_card_eq_sum_degrees]
  have deg (i : Fin m) : (⊤ : SimpleGraph (Fin m)).degree i = m-1 := by
    have e : (⊤ : SimpleGraph (Fin m)).neighborFinset i = Finset.univ.erase i := by
      ext j
      simp [ne_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree,e, Finset.card_erase_of_mem
      (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  simp only [deg,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

theorem clique_cover (n t : ℕ) (ht : 0 < t) (htn : t < n) :
    ∃ e : (Vertex n (t-1) × (⊤ : SimpleGraph (Fin (n-t+1))).Dart) ≃ (johnson n t).Dart,
      (∀ b (d : (⊤ : SimpleGraph (Fin (n-t+1))).Dart), e (b,d.symm) = (e (b,d)).symm) ∧
      (∀ b (d d' : (⊤ : SimpleGraph (Fin (n-t+1))).Dart), d.fst = d'.fst →
        (e (b,d)).fst = (e (b,d')).fst) := by
  have hb : Function.Bijective (coverDart ht htn) := by
    refine (Nat.bijective_iff_injective_and_card _).mpr ⟨coverDart_inj ht htn,?_⟩
    rw [Nat.card_prod, johnson_vertex_card, cliqueDart_count, johnson_dart_card]
    have h := Nat.choose_succ_right_eq n (t-1)
    rw [show t-1+1 = t by omega, show n-(t-1) = n-t+1 by omega] at h
    rw [Nat.add_sub_cancel,← mul_assoc,← h,mul_assoc]
  refine ⟨Equiv.ofBijective _ hb, ?_, ?_⟩
  · intro b d
    rfl
  · intro b d d' e
    exact congrArg (cliquePoint ht htn b) e

/-- The count bound forces the Euler deficit to be nonnegative and parity makes
it even. The two-dart case uses parity and the quotient map alone. -/
private theorem euler_value {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : Perm G.Dart} (hr : isRotation G r)
    (n t : ℕ) (ht : 0 < t) (htn : t < n) (hV : Nat.card V = n.choose t)
    (hd : ∀ v, G.degree v = t * (n - t)) :
    ∃ g : ℕ, 2 + Nat.card G.Dart / 2 = 2*g + Nat.card V + faces G r := by
  have hD : Nat.card G.Dart = n.choose t * (t * (n - t)) := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.dart_card_eq_sum_degrees]
    simp only [hd, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, hV]
  have hpos : 0 < t * (n - t) := Nat.mul_pos ht (Nat.sub_pos_of_lt htn)
  have hex : ∀ v, ∃ d : G.Dart, d.fst = v := by
    intro v
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).1 ((hd v).symm ▸ hpos)
    exact ⟨⟨(v, w), hw⟩, rfl⟩
  have hpar := faces_parity hr hex
  refine ⟨(2 + Nat.card G.Dart / 2 - Nat.card V - faces G r) / 2, ?_⟩
  by_cases h : 2 ≤ t * (n - t)
  · have hF := three_mul_faces_le hr (fun v => (hd v).symm ▸ h)
    have hcount := johnson_count_bound n t h
    omega
  · have hF : faces G r ≤ Nat.card G.Dart :=
      Nat.card_le_card_of_surjective (Quotient.mk (SameCycle.setoid (r * reverseDart G)))
        Quotient.mk_surjective
    have ht1 : t = 1 := by
      have := Nat.le_mul_of_pos_right t (Nat.sub_pos_of_lt htn)
      omega
    have hn2 : n = 2 := by
      have := Nat.le_mul_of_pos_left (n - t) ht
      omega
    rw [hn2, ht1] at hV hD
    have hv2 : Nat.card V = 2 := hV.trans (by decide)
    have hd2 : Nat.card G.Dart = 2 := hD.trans (by decide)
    omega

theorem complete_best (s : ℕ) (hs : 2 ≤ s) :
    ∃ r : Perm (⊤ : SimpleGraph (Fin s)).Dart, isRotation (⊤ : SimpleGraph (Fin s)) r ∧
      2 + Nat.card (⊤ : SimpleGraph (Fin s)).Dart / 2 =
        2*orientableGenus (⊤ : SimpleGraph (Fin s)) + s + faces (⊤ : SimpleGraph (Fin s)) r := by
  let G : SimpleGraph (Fin s) := ⊤
  have hd : ∀ v, G.degree v = 1 * (s - 1) := by
    intro v
    simpa only [Fintype.card_fin, one_mul] using SimpleGraph.complete_graph_degree v
  obtain ⟨r, hr⟩ := exists_rotation G
  obtain ⟨g, hg⟩ := euler_value hr s 1 (by decide) hs (by simp) hd
  have hD : Nat.card G.Dart ≠ 0 := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.dart_card_eq_sum_degrees]
    simp only [hd, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin]
    exact (Nat.mul_pos (by omega) (by omega)).ne'
  let S := {g : ℕ | ∃ r : Perm G.Dart, isRotation G r ∧
      2 + Nat.card G.Dart / 2 = 2*g + Nat.card (Fin s) + faces G r}
  obtain ⟨p, hp, he⟩ := Nat.sInf_mem (show S.Nonempty from ⟨g, r, hr, hg⟩)
  refine ⟨p, hp, ?_⟩
  rw [Nat.card_fin] at he
  change 2 + Nat.card G.Dart / 2 = 2*orientableGenus G + s + faces G p
  rw [orientableGenus, if_neg hD]
  exact he

theorem johnson_compare (n t : ℕ) (ht : 0 < t) (htn : t < n)
    (r : Perm (johnson n t).Dart) (hr : isRotation (johnson n t) r) :
    2 * genus n t + Nat.card (Vertex n t) + faces (johnson n t) r ≤
      2 + Nat.card (johnson n t).Dart / 2 := by
  obtain ⟨g, hg⟩ := euler_value hr n t ht htn (johnson_vertex_card n t) (johnson_degree n t)
  have hgen : genus n t ≤ g := by
    unfold genus orientableGenus
    split
    · exact Nat.zero_le _
    · exact Nat.sInf_le ⟨r, hr, hg⟩
  omega

/- Complementing the vertex sets leaves the entire rotation problem unchanged. -/

private theorem compl_sameCycle {X Y : Type} (e : X ≃ Y) (r : Perm X) (x y : X) :
    (e.permCongrHom r).SameCycle (e x) (e y) ↔ r.SameCycle x y := by
  unfold SameCycle
  apply exists_congr
  intro i
  rw [← map_zpow]
  simp only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.apply_eq_iff_eq]

private theorem compl_cycles {X Y : Type} (e : X ≃ Y) (r : Perm X) :
    Nat.card (Quotient (SameCycle.setoid r)) =
      Nat.card (Quotient (SameCycle.setoid (e.permCongrHom r))) := by
  apply Nat.card_congr
  refine Equiv.ofBijective (Quotient.lift
    (fun x : X => Quotient.mk (SameCycle.setoid (e.permCongrHom r)) (e x))
    (fun x y h => Quotient.sound ((compl_sameCycle e r x y).mpr h))) ⟨?_, ?_⟩
  · intro q q'
    refine Quotient.inductionOn₂ q q' (fun x y h => ?_)
    exact Quotient.sound ((compl_sameCycle e r x y).mp (Quotient.exact h))
  · intro q
    refine Quotient.inductionOn q (fun y => ?_)
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨Quotient.mk _ x, rfl⟩

private def compl_darts {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (e : V ≃ W) (h : ∀ a b, G.Adj a b ↔ H.Adj (e a) (e b)) : G.Dart ≃ H.Dart where
  toFun d := ⟨(e d.fst, e d.snd), (h _ _).mp d.adj⟩
  invFun d := ⟨(e.symm d.fst, e.symm d.snd), (h _ _).mpr (by simp)⟩
  left_inv d := SimpleGraph.Dart.ext _ _ (Prod.ext (e.symm_apply_apply d.fst)
    (e.symm_apply_apply d.snd))
  right_inv d := SimpleGraph.Dart.ext _ _ (Prod.ext (e.apply_symm_apply d.fst)
    (e.apply_symm_apply d.snd))

private theorem compl_genus_iso {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (e : V ≃ W) (h : ∀ a b, G.Adj a b ↔ H.Adj (e a) (e b)) :
    orientableGenus G = orientableGenus H := by
  let D := compl_darts G H e h
  have rev : D.permCongrHom (reverseDart G) = reverseDart H := by
    ext d : 1
    obtain ⟨x, rfl⟩ := D.surjective d
    rw [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl
  have hr (r : Perm G.Dart) : isRotation H (D.permCongrHom r) ↔ isRotation G r := by
    unfold isRotation
    rw [D.surjective.forall]
    apply forall_congr'
    intro x
    rw [D.surjective.forall]
    apply forall_congr'
    intro y
    rw [compl_sameCycle]
    change (r.SameCycle x y ↔ e x.fst = e y.fst) ↔ _
    rw [e.apply_eq_iff_eq]
  have hf (r : Perm G.Dart) : faces G r = faces H (D.permCongrHom r) := by
    unfold faces
    rw [compl_cycles D (r * reverseDart G), map_mul, rev]
  unfold orientableGenus
  rw [Nat.card_congr D, Nat.card_congr e]
  congr 2
  ext g
  simp only [Set.mem_ofPred_eq]
  rw [D.permCongrHom.surjective.exists]
  simp only [hr, hf]

private def compl_vertices (n k : ℕ) (hk : k ≤ n) : Vertex n k ≃ Vertex n (n-k) where
  toFun S := ⟨S.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.property]⟩
  invFun S := ⟨S.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.property]; omega⟩
  left_inv S := Subtype.ext (compl_compl S.val)
  right_inv S := Subtype.ext (compl_compl S.val)

theorem genus_compl (n k : ℕ) (hk : k ≤ n) : genus n k = genus n (n-k) := by
  apply compl_genus_iso (johnson n k) (johnson n (n-k)) (compl_vertices n k hk)
  intro S T
  change (S ≠ T ∧ (S.val ∩ T.val).card + 1 = k) ↔
    (compl_vertices n k hk S ≠ compl_vertices n k hk T ∧
      (S.valᶜ ∩ T.valᶜ).card + 1 = n-k)
  rw [(compl_vertices n k hk).injective.ne_iff, ← Finset.compl_union,
    Finset.card_compl, Fintype.card_fin]
  have hu := Finset.card_union_add_card_inter S.val T.val
  have hle := Finset.card_le_univ (S.val ∪ T.val)
  rw [Fintype.card_fin] at hle
  rw [S.property, T.property] at hu
  exact and_congr_right (fun _ => by omega)

/- A disjoint union of identical maps. The same calculation counts
   both vertex cycles and facial cycles before the vertex identifications. -/
private def copies {B X Y : Type} (e : (B × X) ≃ Y) (σ : Perm X) : Perm Y :=
  e.symm.trans ((Equiv.prodCongr (Equiv.refl B) σ).trans e)

private theorem copies_apply {B X Y : Type} (e : (B × X) ≃ Y) (σ : Perm X) (b : B) (x : X) :
    copies e σ (e (b,x)) = e (b,σ x) := by
  simp [copies]

private theorem copies_pow {B X Y : Type} (e : (B × X) ≃ Y) (σ : Perm X) (b : B) (x : X)
    (k : ℕ) : (copies e σ ^ k) (e (b,x)) = e (b,(σ^k) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,copies_apply,pow_succ',Equiv.Perm.mul_apply]

private theorem copies_card {B X Y : Type} [Finite B] [Finite X] [Finite Y]
    (e : (B × X) ≃ Y) (σ : Perm X) :
    Nat.card (Quotient (SameCycle.setoid (copies e σ))) =
      Nat.card B * Nat.card (Quotient (SameCycle.setoid σ)) := by
  let f : Y → B × Quotient (SameCycle.setoid σ) :=
    fun y => ((e.symm y).1,Quotient.mk _ (e.symm y).2)
  have he (b : B) (x : X) : f (e (b,x)) = (b,Quotient.mk _ x) := by simp [f]
  have hi (y : Y) : f (copies e σ y) = f y := by
    obtain ⟨⟨b,x⟩,rfl⟩ := e.surjective y
    rw [copies_apply,he,he]
    exact Prod.ext rfl (Quotient.sound (SameCycle.symm (SameCycle.apply_right (SameCycle.refl σ x))))
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine Equiv.ofBijective (Quotient.lift f (fun _ _ h => sameCycle_invariant _ f hi h)) ⟨?_,?_⟩
  · intro q q'
    refine Quotient.inductionOn₂ q q' (fun y z h => ?_)
    change f y = f z at h
    obtain ⟨⟨b,x⟩,rfl⟩ := e.surjective y
    obtain ⟨⟨c,w⟩,rfl⟩ := e.surjective z
    rw [he,he,Prod.mk.injEq] at h
    obtain ⟨rfl,hx⟩ := h
    have hc : σ.SameCycle x w := Quotient.exact hx
    obtain ⟨k,rfl⟩ := hc.exists_nat_pow_eq
    apply Quotient.sound
    exact ⟨(k:ℤ), by rw [zpow_natCast, copies_pow]⟩
  · rintro ⟨b,q⟩
    refine Quotient.inductionOn q (fun x => ?_)
    exact ⟨Quotient.mk _ (e (b,x)),he b x⟩

/-- First take optimal rotations separately in each clique. The clique
decomposition preserves reversal of darts and hence all the facial orbits. -/
theorem glue_bound (n t : ℕ) (ht : 0 < t) (htn : t < n) :
    genus n t + n.choose (t-1) ≤
      n.choose (t-1) * orientableGenus (⊤ : SimpleGraph (Fin (n-t+1))) + (t-1)*n.choose t + 1 := by
  let s := n-t+1
  let B := Vertex n (t-1)
  let K : SimpleGraph (Fin s) := ⊤
  let J := johnson n t
  have hs : 2 ≤ s := by unfold s; omega
  obtain ⟨e,he,hf⟩ := clique_cover n t ht htn
  obtain ⟨σ,hσ,hE⟩ := complete_best s hs
  let r := copies e σ
  have hfst : ∀ d : J.Dart, (r d).fst = d.fst := by
    intro d
    obtain ⟨⟨b,x⟩,rfl⟩ := e.surjective d
    rw [show r = copies e σ from rfl, copies_apply]
    exact hf b _ _ (rot_fst hσ x)
  have hfac : r * reverseDart J = copies e (σ * reverseDart K) := by
    apply Equiv.ext
    intro d
    obtain ⟨⟨b,x⟩,rfl⟩ := e.surjective d
    rw [phi_apply, ← he, copies_apply, copies_apply, phi_apply]
  have hF : faces J r = Nat.card B * faces K σ := by
    unfold faces
    rw [hfac, copies_card]
  have hexK : ∀ v, ∃ d : K.Dart, d.fst = v := by
    intro v
    have hd : K.degree v = s-1 := by
      simpa only [Fintype.card_fin] using SimpleGraph.complete_graph_degree v
    obtain ⟨w, hw⟩ := (K.degree_pos_iff_exists_adj v).1 (by omega)
    exact ⟨⟨(v, w), hw⟩, rfl⟩
  have hexJ : ∀ v, ∃ d : J.Dart, d.fst = v := by
    intro v
    obtain ⟨w, hw⟩ := (J.degree_pos_iff_exists_adj v).1 (by
      change 0 < (johnson n t).degree v
      rw [johnson_degree]
      exact Nat.mul_pos ht (Nat.sub_pos_of_lt htn))
    exact ⟨⟨(v, w), hw⟩, rfl⟩
  have hR : Nat.card (Quotient (SameCycle.setoid r)) = Nat.card B * s := by
    rw [show r = copies e σ from rfl, copies_card, card_quot_rotation hσ hexK, Nat.card_fin]
  obtain ⟨ρ,hρ,hh⟩ := splice J hexJ r hfst
  rw [hF, hR] at hh
  have hJ := johnson_compare n t ht htn ρ hρ
  have hD : Nat.card J.Dart = Nat.card B * Nat.card K.Dart := by
    rw [← Nat.card_prod]
    exact Nat.card_congr e.symm
  have hhalf : Nat.card J.Dart / 2 = Nat.card B * (Nat.card K.Dart / 2) := by
    have hd : Nat.card K.Dart / 2 * 2 = Nat.card K.Dart := by
      rw [Nat.card_eq_fintype_card, K.dart_card_eq_twice_card_edges]
      omega
    rw [hD, ← Nat.mul_div_assoc _ (show 2 ∣ Nat.card K.Dart from ⟨_, by rw [mul_comm]; exact hd.symm⟩)]
  have heq := congrArg (fun z : ℕ => Nat.card B * z) hE
  have hi : Nat.card B * s = (t-1) * Nat.card (Vertex n t) + Nat.card (Vertex n t) := by
    have h := Nat.choose_succ_right_eq n (t-1)
    rw [show t-1+1 = t by omega, show n-(t-1) = n-t+1 by omega] at h
    unfold B s
    rw [johnson_vertex_card, johnson_vertex_card, ← h, ← Nat.succ_mul, show (t-1).succ = t by omega, mul_comm]
  change 2 * genus n t + Nat.card (Vertex n t) + faces J ρ ≤ 2 + Nat.card J.Dart / 2 at hJ
  rw [hhalf] at hJ
  rw [← johnson_vertex_card, ← johnson_vertex_card]
  change genus n t + Nat.card B ≤ Nat.card B * orientableGenus K + (t-1) * Nat.card (Vertex n t) + 1
  change Nat.card B * (2 + Nat.card K.Dart / 2) =
    Nat.card B * (2 * orientableGenus K + s + faces K σ) at heq
  linarith only [hh, hJ, heq, hi]

theorem glue (n k : ℕ) (hk : k ≤ n) :
    let t := min k (n-k)
    0 < t → genus n k + n.choose (t-1) ≤
      n.choose (t-1) * orientableGenus (⊤ : SimpleGraph (Fin (n-t+1))) + (t-1)*n.choose t + 1 := by
  intro t ht
  have he : genus n k = genus n t := by
    rcases le_total k (n-k) with h|h
    · simp [t, Nat.min_eq_left h]
    · simpa only [t, Nat.min_eq_right h] using genus_compl n k hk
  rw [he]
  exact glue_bound n t ht (by unfold t at *; omega)

end JohnsonGlue
end

theorem OMA.solution : OMA.R_mo_106746_R1.H3 := JohnsonGlue.glue
