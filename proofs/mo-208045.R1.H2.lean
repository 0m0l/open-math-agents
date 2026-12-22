import OMAReductions.R_mo_208045_R1
import Mathlib

-- R208 draft for step mo-208045.R1.H2 (11 pts). H2 (reductions/mo-208045.R1.lean) is a three-conjunct
-- Prop on the statement file's own definitions (namespace OMA.S_mo_208045):
--   (A) ∀ G, IsPerfect (perfectRadical G) ∧ ∀ q : QuillenPi1 G, (perfectRadical (QuillenPi1 G)).mem q → q = 1
--   (B) ∀ Q M α, IsNilpotentAction α ↔ HasCentralFiltration α
--   (C) ∀ P, IsPerfect (topSubgroup P) → ∀ M α, IsNilpotentAction α → ∀ p m, α.act p m = m
-- Proof plan (definition level; scratch/r207/p2/P2_notes.md):
--   (A) the perfect radical P(G) is perfect (GenClosure induction + commutator monotonicity). Quillen lift:
--       for a perfect K ⊆ G/P(G), the preimage K' of K is perfect, because K' = [K',K']·P and P ⊆ [K',K'];
--       a perfect K' lies in P(G), so K = 1. Then P(G/P(G)) = 1 by GenClosure induction.
--   (B) forward: the levels F i := modLCS α i form a central filtration; backward: induction on the levels.
--   (C) Berrick rigidity (→): every α g x − x lies in modLCS k for all k (induction on k; commutators land one
--       level up; perfectness puts every element in the generated closure of the commutators).
-- Helper lemmas are vendored in this file (the only non-Mathlib import is the reduction import on line 1).

open OMA.S_mo_208045

/-! ### Generic closure helpers -/

theorem h2_gen_mono {G : Type} [Group G] {S T : G → Prop}
    (hST : ∀ y, S y → T y) {x : G} (hx : GenClosure S x) : GenClosure T x := by
  induction hx with
  | of h => exact GenClosure.of (hST _ h)
  | one => exact GenClosure.one
  | mul _ _ ha hb => exact GenClosure.mul ha hb
  | inv _ ha => exact GenClosure.inv ha

theorem h2_addgen_mono {M : Type} [AddCommGroup M] {S T : M → Prop}
    (hST : ∀ y, S y → T y) {x : M} (hx : AddGenClosure S x) : AddGenClosure T x := by
  induction hx with
  | of h => exact AddGenClosure.of (hST _ h)
  | zero => exact AddGenClosure.zero
  | add _ _ ha hb => exact AddGenClosure.add ha hb
  | neg _ ha => exact AddGenClosure.neg ha

/-! ### (A) The perfect radical is perfect, and P(G/P(G)) is trivial -/

theorem h2_radical_perfect (G : Type) [Group G] : IsPerfect (perfectRadical G) := by
  intro h hh
  change GenClosure (fun x : G => ∃ H : Subgroup' G, IsPerfect H ∧ H.mem x) h at hh
  change GenClosure (fun z : G => ∃ a b : G, (perfectRadical G).mem a ∧
    (perfectRadical G).mem b ∧ z = a * b * a⁻¹ * b⁻¹) h
  induction hh with
  | @of x hH =>
    obtain ⟨H, hHp, hHx⟩ := hH
    have hHd : GenClosure (fun z : G => ∃ a b : G, H.mem a ∧ H.mem b ∧ z = a * b * a⁻¹ * b⁻¹) x :=
      hHp x hHx
    exact h2_gen_mono
      (S := fun z : G => ∃ a b : G, H.mem a ∧ H.mem b ∧ z = a * b * a⁻¹ * b⁻¹)
      (T := fun z : G => ∃ a b : G, (perfectRadical G).mem a ∧ (perfectRadical G).mem b ∧
        z = a * b * a⁻¹ * b⁻¹)
      (fun y hy => by
        obtain ⟨a, b, ha, hb, rfl⟩ := hy
        exact ⟨a, b, GenClosure.of ⟨H, hHp, ha⟩, GenClosure.of ⟨H, hHp, hb⟩, rfl⟩) hHd
  | one => exact GenClosure.one
  | mul _ _ ha hb => exact GenClosure.mul ha hb
  | inv _ ha => exact GenClosure.inv ha

def h2_qmk {G : Type} [Group G] (g : G) : QuillenPi1 G :=
  Quotient.mk (cosetSetoid (perfectRadical G)) g

theorem h2_qmk_mul {G : Type} [Group G] (x y : G) : h2_qmk (x * y) = h2_qmk x * h2_qmk y := rfl

theorem h2_qmk_inv {G : Type} [Group G] (x : G) : h2_qmk x⁻¹ = (h2_qmk x)⁻¹ := rfl

theorem h2_qmk_one {G : Type} [Group G] : h2_qmk (1 : G) = 1 := rfl

theorem h2_qmk_eq_one {G : Type} [Group G] {g : G} (h : (perfectRadical G).mem g) :
    h2_qmk g = 1 := by
  change Quotient.mk (cosetSetoid (perfectRadical G)) g =
    Quotient.mk (cosetSetoid (perfectRadical G)) 1
  apply Quotient.sound
  show (perfectRadical G).mem (g⁻¹ * 1)
  rw [mul_one]
  exact (perfectRadical G).inv_mem h

theorem h2_qmk_surj {G : Type} [Group G] (q : QuillenPi1 G) : ∃ g : G, h2_qmk g = q := by
  refine Quotient.inductionOn q ?_
  intro g
  exact ⟨g, rfl⟩

-- The preimage of a subgroup K of G/P(G) in G.
def h2_pre {G : Type} [Group G] (K : Subgroup' (QuillenPi1 G)) : Subgroup' G where
  mem g := K.mem (h2_qmk g)
  one_mem := by
    show K.mem (h2_qmk 1)
    rw [h2_qmk_one]
    exact K.one_mem
  mul_mem := fun {a b} ha hb => by
    show K.mem (h2_qmk (a * b))
    rw [h2_qmk_mul]
    exact K.mul_mem ha hb
  inv_mem := fun {a} ha => by
    show K.mem (h2_qmk a⁻¹)
    rw [h2_qmk_inv]
    exact K.inv_mem ha

-- Every element of the commutator closure of K lifts to the derived subgroup of the preimage.
theorem h2_S1 {G : Type} [Group G] (K : Subgroup' (QuillenPi1 G)) (q : QuillenPi1 G)
    (hq : GenClosure (fun z : QuillenPi1 G => ∃ a b : QuillenPi1 G,
      K.mem a ∧ K.mem b ∧ z = a * b * a⁻¹ * b⁻¹) q) :
    ∃ d : G, (derivedSubgroup (h2_pre K)).mem d ∧ h2_qmk d = q := by
  induction hq with
  | @of x hx =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hx
    obtain ⟨a', rfl⟩ := h2_qmk_surj a
    obtain ⟨b', rfl⟩ := h2_qmk_surj b
    refine ⟨a' * b' * a'⁻¹ * b'⁻¹, GenClosure.of ⟨a', b', ha, hb, rfl⟩, ?_⟩
    simp only [h2_qmk_mul, h2_qmk_inv]
  | one => exact ⟨1, (derivedSubgroup (h2_pre K)).one_mem, h2_qmk_one⟩
  | mul _ _ ha hb =>
    obtain ⟨d1, hd1, e1⟩ := ha
    obtain ⟨d2, hd2, e2⟩ := hb
    refine ⟨d1 * d2, (derivedSubgroup (h2_pre K)).mul_mem hd1 hd2, ?_⟩
    rw [h2_qmk_mul, e1, e2]
  | inv _ ha =>
    obtain ⟨d, hd, e⟩ := ha
    refine ⟨d⁻¹, (derivedSubgroup (h2_pre K)).inv_mem hd, ?_⟩
    rw [h2_qmk_inv, e]

-- A preimage element comes from a commutator closure of the preimage, up to P(G).
theorem h2_S2 {G : Type} [Group G] (K : Subgroup' (QuillenPi1 G)) (hK : IsPerfect K) (g : G)
    (hg : (h2_pre K).mem g) :
    ∃ d : G, (derivedSubgroup (h2_pre K)).mem d ∧ (perfectRadical G).mem (d⁻¹ * g) := by
  have hKg : GenClosure (fun z : QuillenPi1 G => ∃ a b : QuillenPi1 G,
      K.mem a ∧ K.mem b ∧ z = a * b * a⁻¹ * b⁻¹) (h2_qmk g) := hK (h2_qmk g) hg
  obtain ⟨d, hd, e⟩ := h2_S1 K (h2_qmk g) hKg
  refine ⟨d, hd, ?_⟩
  have e2 : Quotient.mk (cosetSetoid (perfectRadical G)) d =
      Quotient.mk (cosetSetoid (perfectRadical G)) g := e
  have e3 := Quotient.exact e2
  exact e3

-- P(G) lies in the preimage of the trivial group.
theorem h2_S3 {G : Type} [Group G] (K : Subgroup' (QuillenPi1 G)) {p : G}
    (hp : (perfectRadical G).mem p) : (h2_pre K).mem p := by
  show K.mem (h2_qmk p)
  rw [h2_qmk_eq_one hp]
  exact K.one_mem

-- P(G) is contained in the derived subgroup of any preimage (P(G) is perfect).
theorem h2_S4 {G : Type} [Group G] (K : Subgroup' (QuillenPi1 G)) {p : G}
    (hp : (perfectRadical G).mem p) : (derivedSubgroup (h2_pre K)).mem p := by
  have hd : GenClosure (fun z : G => ∃ a b : G, (perfectRadical G).mem a ∧
      (perfectRadical G).mem b ∧ z = a * b * a⁻¹ * b⁻¹) p :=
    h2_radical_perfect G p hp
  exact h2_gen_mono
    (S := fun z : G => ∃ a b : G, (perfectRadical G).mem a ∧ (perfectRadical G).mem b ∧
      z = a * b * a⁻¹ * b⁻¹)
    (T := fun z : G => ∃ a b : G, (h2_pre K).mem a ∧ (h2_pre K).mem b ∧
      z = a * b * a⁻¹ * b⁻¹)
    (fun y hy => by
      obtain ⟨a, b, ha, hb, rfl⟩ := hy
      exact ⟨a, b, h2_S3 K ha, h2_S3 K hb, rfl⟩) hd

-- The preimage of a perfect subgroup of G/P(G) is perfect.
theorem h2_S5 {G : Type} [Group G] (K : Subgroup' (QuillenPi1 G)) (hK : IsPerfect K) :
    IsPerfect (h2_pre K) := by
  intro g hg
  obtain ⟨d, hd, hdp⟩ := h2_S2 K hK g hg
  have h := (derivedSubgroup (h2_pre K)).mul_mem hd (h2_S4 K hdp)
  rwa [mul_inv_cancel_left] at h

-- A perfect subgroup of G/P(G) is trivial.
theorem h2_quot_trivial {G : Type} [Group G] (K : Subgroup' (QuillenPi1 G)) (hK : IsPerfect K)
    (k : QuillenPi1 G) (hk : K.mem k) : k = 1 := by
  obtain ⟨g, rfl⟩ := h2_qmk_surj k
  have hg : (h2_pre K).mem g := hk
  have hP : (perfectRadical G).mem g := GenClosure.of ⟨h2_pre K, h2_S5 K hK, hg⟩
  exact h2_qmk_eq_one hP

-- The perfect radical of G/P(G) is trivial.
theorem h2_radical_quot_trivial {G : Type} [Group G] (q : QuillenPi1 G)
    (hq : (perfectRadical (QuillenPi1 G)).mem q) : q = 1 := by
  change GenClosure (fun x : QuillenPi1 G => ∃ H : Subgroup' (QuillenPi1 G),
    IsPerfect H ∧ H.mem x) q at hq
  induction hq with
  | @of x hH =>
    obtain ⟨H, hHp, hHx⟩ := hH
    exact h2_quot_trivial H hHp x hHx
  | one => rfl
  | mul _ _ ha hb => rw [ha, hb, one_mul]
  | inv _ ha => rw [ha, inv_one]

/-! ### (B) Nilpotent action ⇔ central filtration -/

theorem h2_modLCS_succ_le {Q : Type} [Group Q] {M : Type} [AddCommGroup M]
    (α : AddActionGroup Q M) : ∀ (n : Nat) (m : M), (modLCS α (n + 1)).mem m → (modLCS α n).mem m := by
  intro n
  induction n with
  | zero =>
    intro m _
    exact trivial
  | succ n ih =>
    intro m hm
    exact h2_addgen_mono
      (S := fun x => ∃ (q : Q) (z : M), (modLCS α (n + 1)).mem z ∧ x = α.act q z - z)
      (T := fun x => ∃ (q : Q) (z : M), (modLCS α n).mem z ∧ x = α.act q z - z)
      (fun y hy => by
        obtain ⟨q, z, hz, rfl⟩ := hy
        exact ⟨q, z, ih z hz, rfl⟩) hm

theorem h2_modLCS_act {Q : Type} [Group Q] {M : Type} [AddCommGroup M]
    (α : AddActionGroup Q M) (n : Nat) (q : Q) (m : M) (hm : (modLCS α n).mem m) :
    (modLCS α n).mem (α.act q m) := by
  cases n with
  | zero => exact trivial
  | succ n =>
    have h1 : (modLCS α n).mem m := h2_modLCS_succ_le α n m hm
    have h2 : (modLCS α (n + 1)).mem (α.act q m - m) := AddGenClosure.of ⟨q, m, h1, rfl⟩
    have h4 : (modLCS α (n + 1)).mem (m + (α.act q m - m)) := (modLCS α (n + 1)).add_mem hm h2
    have e : m + (α.act q m - m) = α.act q m := by abel
    rw [e] at h4
    exact h4

theorem h2_nilp_to_filt {Q : Type} [Group Q] {M : Type} [AddCommGroup M]
    (α : AddActionGroup Q M) (h : IsNilpotentAction α) : HasCentralFiltration α := by
  obtain ⟨c, hc⟩ := h
  unfold HasCentralFiltration
  refine ⟨c, fun i => modLCS α i.val, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    exact trivial
  · intro m hm
    exact hc m hm
  · intro k _ m hm
    exact h2_modLCS_succ_le α k m hm
  · intro i q m hm
    exact h2_modLCS_act α i.val q m hm
  · intro k _ q m hm
    exact AddGenClosure.of ⟨q, m, hm, rfl⟩

theorem h2_filt_to_nilp {Q : Type} [Group Q] {M : Type} [AddCommGroup M]
    (α : AddActionGroup Q M) (h : HasCentralFiltration α) : IsNilpotentAction α := by
  obtain ⟨c, F, h1, h2, -, -, h5⟩ := h
  have key : ∀ (k : Nat) (hk : k < c + 1) (m : M), (modLCS α k).mem m → (F ⟨k, hk⟩).mem m := by
    intro k
    induction k with
    | zero =>
      intro hk m _
      exact h1 m
    | succ k ih =>
      intro hk m hm
      have hkc : k < c := by omega
      have hk' : k < c + 1 := by omega
      change AddGenClosure (fun z : M => ∃ (q : Q) (y : M), (modLCS α k).mem y ∧
        z = α.act q y - y) m at hm
      induction hm with
      | of hz =>
        obtain ⟨q, y, hy, rfl⟩ := hz
        exact h5 k hkc q y (ih hk' y hy)
      | zero => exact (F ⟨k + 1, hk⟩).zero_mem
      | add _ _ ha hb => exact (F ⟨k + 1, hk⟩).add_mem ha hb
      | neg _ ha => exact (F ⟨k + 1, hk⟩).neg_mem ha
  exact ⟨c, fun m hm => h2 m (key c (by omega) m hm)⟩

theorem h2_B (Q : Type) [Group Q] (M : Type) [AddCommGroup M] (α : AddActionGroup Q M) :
    IsNilpotentAction α ↔ HasCentralFiltration α :=
  ⟨h2_nilp_to_filt α, h2_filt_to_nilp α⟩

/-! ### (C) Berrick rigidity (→): a nilpotent action of a perfect group is trivial -/

theorem h2_act_sub {P : Type} [Group P] {M : Type} [AddCommGroup M]
    (α : AddActionGroup P M) (g : P) (x y : M) :
    α.act g (x - y) = α.act g x - α.act g y := by
  have hzero : α.act g 0 = 0 := by
    have h : α.act g 0 + α.act g 0 = α.act g 0 + 0 := by
      rw [add_zero, ← α.act_add, add_zero]
    exact add_left_cancel h
  have hneg : α.act g (-y) = -(α.act g y) := by
    have h : α.act g y + α.act g (-y) = 0 := by
      rw [← α.act_add, add_neg_cancel, hzero]
    exact eq_neg_of_add_eq_zero_right h
  rw [sub_eq_add_neg, sub_eq_add_neg, α.act_add, hneg]

theorem h2_sub_mem {M : Type} [AddCommGroup M] (H : AddSubgroup' M) {x y : M}
    (hx : H.mem x) (hy : H.mem y) : H.mem (x - y) := by
  rw [sub_eq_add_neg]
  exact H.add_mem hx (H.neg_mem hy)

theorem h2_gen_step {P : Type} [Group P] {M : Type} [AddCommGroup M]
    (α : AddActionGroup P M) (j : Nat) (g : P) {m : M} (hm : (modLCS α j).mem m) :
    (modLCS α (j + 1)).mem (α.act g m - m) :=
  AddGenClosure.of ⟨g, m, hm, rfl⟩

theorem h2_qstab_mul {P : Type} [Group P] {M : Type} [AddCommGroup M]
    (α : AddActionGroup P M) (j : Nat) (x y : P)
    (hx : ∀ m : M, (modLCS α j).mem (α.act x m - m))
    (hy : ∀ m : M, (modLCS α j).mem (α.act y m - m)) :
    ∀ m : M, (modLCS α j).mem (α.act (x * y) m - m) := by
  intro m
  obtain ⟨u, hu⟩ : ∃ u : M, u = α.act y m - m := ⟨_, rfl⟩
  have hu_mem : (modLCS α j).mem u := by
    rw [hu]
    exact hy m
  have hxu : (modLCS α j).mem (α.act x u - u) := hx u
  have e : α.act (x * y) m - m = (α.act x m - m) + ((α.act x u - u) + u) := by
    rw [α.act_mul, hu, sub_add_cancel, h2_act_sub α x]
    abel
  rw [e]
  exact (modLCS α j).add_mem (hx m) ((modLCS α j).add_mem hxu hu_mem)

theorem h2_qstab_inv {P : Type} [Group P] {M : Type} [AddCommGroup M]
    (α : AddActionGroup P M) (j : Nat) (x : P)
    (hx : ∀ m : M, (modLCS α j).mem (α.act x m - m)) :
    ∀ m : M, (modLCS α j).mem (α.act x⁻¹ m - m) := by
  intro m
  have hw : α.act x (α.act x⁻¹ m) = m := by
    rw [← α.act_mul, mul_inv_cancel, α.act_one]
  have h := (modLCS α j).neg_mem (hx (α.act x⁻¹ m))
  rw [hw, neg_sub] at h
  exact h

theorem h2_comm_level {P : Type} [Group P] {M : Type} [AddCommGroup M]
    (α : AddActionGroup P M) (k : Nat)
    (hS : ∀ g : P, ∀ x : M, (modLCS α k).mem (α.act g x - x)) (a b : P) :
    ∀ m : M, (modLCS α (k + 1)).mem (α.act (a * b * a⁻¹ * b⁻¹) m - m) := by
  intro m
  obtain ⟨x, hx⟩ : ∃ x : M, x = α.act a⁻¹ (α.act b⁻¹ m) := ⟨_, rfl⟩
  have hA : α.act a x = α.act b⁻¹ m := by
    rw [hx, ← α.act_mul, mul_inv_cancel, α.act_one]
  have hB : α.act b (α.act b⁻¹ m) = m := by
    rw [← α.act_mul, mul_inv_cancel, α.act_one]
  have hBA : α.act b (α.act a x) = m := by
    rw [hA, hB]
  have hgoal : α.act (a * b * a⁻¹ * b⁻¹) m = α.act a (α.act b x) := by
    rw [hx, α.act_mul, α.act_mul, α.act_mul]
  have key : α.act a (α.act b x) - α.act b (α.act a x) =
      (α.act a (α.act b x - x) - (α.act b x - x)) -
        (α.act b (α.act a x - x) - (α.act a x - x)) := by
    rw [h2_act_sub α a, h2_act_sub α b]
    abel
  have h1 : (modLCS α (k + 1)).mem (α.act a (α.act b x - x) - (α.act b x - x)) :=
    h2_gen_step α k a (hS b x)
  have h2 : (modLCS α (k + 1)).mem (α.act b (α.act a x - x) - (α.act a x - x)) :=
    h2_gen_step α k b (hS a x)
  rw [hgoal, ← hBA, key]
  exact h2_sub_mem (modLCS α (k + 1)) h1 h2

theorem h2_gen_levels {P : Type} [Group P] (hperf : IsPerfect (topSubgroup P))
    {M : Type} [AddCommGroup M] (α : AddActionGroup P M) (k : Nat)
    (ih : ∀ g : P, ∀ x : M, (modLCS α k).mem (α.act g x - x)) :
    ∀ g : P, ∀ x : M, (modLCS α (k + 1)).mem (α.act g x - x) := by
  intro g
  have hg : GenClosure (fun z : P => ∃ a b : P, (topSubgroup P).mem a ∧ (topSubgroup P).mem b ∧
      z = a * b * a⁻¹ * b⁻¹) g := hperf g trivial
  induction hg with
  | @of z hz =>
    obtain ⟨a, b, -, -, rfl⟩ := hz
    exact h2_comm_level α k ih a b
  | one =>
    intro x
    rw [α.act_one, sub_self]
    exact (modLCS α (k + 1)).zero_mem
  | mul _ _ ha hb => exact h2_qstab_mul α (k + 1) _ _ ha hb
  | inv _ ha => exact h2_qstab_inv α (k + 1) _ ha

theorem h2_C_all_levels {P : Type} [Group P] (hperf : IsPerfect (topSubgroup P))
    {M : Type} [AddCommGroup M] (α : AddActionGroup P M) :
    ∀ (k : Nat) (g : P) (x : M), (modLCS α k).mem (α.act g x - x) := by
  intro k
  induction k with
  | zero =>
    intro g x
    exact trivial
  | succ k ih => exact h2_gen_levels hperf α k ih

theorem h2_C (P : Type) [Group P] (hperf : IsPerfect (topSubgroup P)) (M : Type) [AddCommGroup M]
    (α : AddActionGroup P M) (hnil : IsNilpotentAction α) (p : P) (m : M) :
    α.act p m = m := by
  obtain ⟨c, hc⟩ := hnil
  have h := h2_C_all_levels hperf α c p m
  exact sub_eq_zero.mp (hc _ h)

/-! ### Assembly -/

theorem OMA.solution : OMA.R_mo_208045_R1.H2 := by
  unfold OMA.R_mo_208045_R1.H2
  refine ⟨?_, ?_, ?_⟩
  · intro G _
    exact ⟨h2_radical_perfect G, h2_radical_quot_trivial⟩
  · intro Q _ M _ α
    exact h2_B Q M α
  · intro P _ hperf M _ α hnil p m
    exact h2_C P hperf M α hnil p m
