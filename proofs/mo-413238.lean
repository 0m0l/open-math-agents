import OMAStatements.S_mo_413238

namespace OMA.S_mo_413238.Aux
open OMA.S_mo_413238
open scoped BigOperators

theorem degree_eq {n : ℕ} (m : Multiplicity n) (v : Fin n) :
    degree m v = (m s(v, v) : ℕ) + ∑ w, (m s(v, w) : ℕ) := by
  classical
  unfold degree incidence
  have h1 : ∀ e : Edge n, (m e : ℕ) * (if e = s(v, v) then 2 else if v ∈ e then 1 else 0)
      = (if e = s(v, v) then (m e : ℕ) else 0) + (if v ∈ e then (m e : ℕ) else 0) := by
    intro e
    by_cases h : e = s(v, v)
    · subst h; simp; ring
    · simp only [h, if_false, zero_add]
      split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun e _ => h1 e), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, add_right_inj]
  rw [← Finset.sum_filter]
  have : (Finset.univ.filter (fun e : Edge n => v ∈ e)) =
      Finset.univ.image (fun w => s(v, w)) := by
    ext e
    simp [Sym2.mem_iff_exists, eq_comm]
  rw [this, Finset.sum_image]
  intro a _ b _ h
  exact Sym2.congr_right.mp h

def act {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Multiplicity n) : Multiplicity n :=
  fun e => m (Sym2.map σ.symm e)

def Regular {n : ℕ} (m : Multiplicity n) : Prop := ∀ v, degree m v = 4

theorem act_one {n : ℕ} (m : Multiplicity n) : act 1 m = m := by
  funext e; exact congrArg m (congrFun Sym2.map_id' e)

theorem act_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (m : Multiplicity n) :
    act (σ * τ) m = act σ (act τ m) := by
  funext e; simp [act, Sym2.map_map, Equiv.Perm.mul_def]

theorem degree_act {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Multiplicity n) (v : Fin n) :
    degree (act σ m) v = degree m (σ.symm v) := by
  rw [degree_eq, degree_eq]
  simp only [act, Sym2.map_mk]
  congr 1
  exact (Equiv.sum_comp σ.symm (fun w => (m s(σ.symm v, w) : ℕ)))

theorem regular_act {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Multiplicity n) (h : Regular m) :
    Regular (act σ m) := fun v => by rw [degree_act]; exact h _

def RegG (n : ℕ) := {m : Multiplicity n // Regular m}

noncomputable instance (n : ℕ) : Fintype (RegG n) := by
  classical
  unfold RegG; infer_instance

instance (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (RegG n) where
  smul σ m := ⟨act σ m.1, regular_act σ m.1 m.2⟩
  one_smul m := Subtype.ext (act_one m.1)
  mul_smul σ τ m := Subtype.ext (act_mul σ τ m.1)

noncomputable def orb {n : ℕ} (m : Multiplicity n) : Finset (Multiplicity n) := by
  classical
  exact (Finset.univ : Finset (Equiv.Perm (Fin n))).image fun σ e => m (Sym2.map σ.symm e)

noncomputable def Dset (n : ℕ) : Finset (Finset (Multiplicity n)) := by
  classical
  exact ((Finset.univ : Finset (Multiplicity n)).filter Regular).image orb

theorem mem_orb {n : ℕ} (m m' : Multiplicity n) : m' ∈ orb m ↔ ∃ σ, act σ m = m' := by
  classical
  unfold orb act; simp

theorem orb_act {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Multiplicity n) :
    orb (act σ m) = orb m := by
  ext x
  rw [mem_orb, mem_orb]
  constructor
  · rintro ⟨τ, rfl⟩; exact ⟨τ * σ, act_mul _ _ _⟩
  · rintro ⟨τ, rfl⟩; exact ⟨τ * σ⁻¹, by rw [act_mul, ← act_mul σ⁻¹, inv_mul_cancel, act_one]⟩

theorem orb_eq_iff {n : ℕ} (m m' : Multiplicity n) : orb m = orb m' ↔ ∃ σ, act σ m = m' := by
  constructor
  · intro h
    have : m' ∈ orb m := by rw [h, mem_orb]; exact ⟨1, act_one _⟩
    exact (mem_orb _ _).mp this
  · rintro ⟨σ, rfl⟩; rw [orb_act]

noncomputable def fixSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Multiplicity n) := by
  classical
  exact (Finset.univ : Finset (Multiplicity n)).filter (fun m => Regular m ∧ act σ m = m)

theorem partA (n : ℕ) :
    ∑ σ : Equiv.Perm (Fin n), (fixSet σ).card
      = (Dset n).card * n.factorial := by
  classical
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (Fin n)) (RegG n)
  rw [Fintype.card_perm, Fintype.card_fin] at hB
  refine Eq.trans ?_ (hB.trans ?_)
  · apply Finset.sum_congr rfl
    intro σ _
    unfold fixSet
    rw [← Fintype.card_subtype]
    apply Fintype.card_congr
    exact
      { toFun := fun x => ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩
        invFun := fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl }
  · congr 1
    let f : Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (RegG n)) → Finset (Multiplicity n) :=
      Quotient.lift (fun x : RegG n => orb x.1) (by
        rintro a b ⟨σ, hσ⟩
        rw [← hσ]; exact orb_act σ b.1)
    have hinj : Function.Injective f := by
      intro a b hab
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      rename_i a b
      apply Quotient.sound
      obtain ⟨σ, hσ⟩ := (orb_eq_iff _ _).mp hab
      exact ⟨σ⁻¹, Subtype.ext (by
        show act σ⁻¹ b.1 = a.1
        rw [← hσ, ← act_mul, inv_mul_cancel, act_one])⟩
    rw [← Finset.card_univ, ← Finset.card_image_of_injective _ hinj]
    congr 1
    ext O
    simp only [Dset, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨q, rfl⟩
      induction q using Quotient.inductionOn
      rename_i a
      exact ⟨a.1, a.2, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨Quotient.mk _ ⟨m, hm⟩, rfl⟩


noncomputable def orbE {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) : Finset (Edge n) := by
  classical
  exact (Finset.range (orderOf σ)).image fun j => Sym2.map (⇑(σ ^ j)) e

theorem edgeCycles_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    edgeCycles σ = (Finset.univ.image (orbE σ)) := rfl

theorem map_pow_map {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : ℕ) (e : Edge n) :
    Sym2.map (⇑(σ ^ a)) (Sym2.map (⇑(σ ^ b)) e) = Sym2.map (⇑(σ ^ (a + b))) e := by
  rw [Sym2.map_map, pow_add, Equiv.Perm.coe_mul]

theorem mem_orbE {n : ℕ} (σ : Equiv.Perm (Fin n)) (e x : Edge n) :
    x ∈ orbE σ e ↔ ∃ k : ℕ, x = Sym2.map (⇑(σ ^ k)) e := by
  classical
  unfold orbE
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, _, rfl⟩; exact ⟨j, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k % orderOf σ, Nat.mod_lt _ (orderOf_pos σ), by rw [pow_mod_orderOf]⟩

theorem self_mem_orbE {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) : e ∈ orbE σ e :=
  (mem_orbE σ e e).mpr ⟨0, by simp⟩

theorem orbE_eq_of_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) {e x : Edge n} (h : x ∈ orbE σ e) :
    orbE σ x = orbE σ e := by
  obtain ⟨j, rfl⟩ := (mem_orbE σ e x).mp h
  have he : e = Sym2.map (⇑(σ ^ (j * (orderOf σ - 1)))) (Sym2.map (⇑(σ ^ j)) e) := by
    rw [map_pow_map]
    have : j * (orderOf σ - 1) + j = orderOf σ * j := by
      have := orderOf_pos σ
      rcases Nat.exists_eq_add_of_lt this with ⟨k, hk⟩
      rw [hk]; simp; ring
    rw [this, pow_mul, pow_orderOf_eq_one, one_pow]
    simp
  ext y
  rw [mem_orbE, mem_orbE]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k + j, map_pow_map _ _ _ _⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k + j * (orderOf σ - 1), ?_⟩
    conv_lhs => rw [he]
    rw [map_pow_map]

theorem orbE_map {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) :
    orbE σ (Sym2.map σ e) = orbE σ e :=
  orbE_eq_of_mem σ ((mem_orbE σ e _).mpr ⟨1, by simp⟩)

theorem act_eq_self_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Multiplicity n) :
    act σ m = m ↔ ∀ e, m (Sym2.map σ e) = m e := by
  constructor
  · intro h e
    have := congrFun h (Sym2.map σ e)
    simp only [act, Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id', id] at this
    exact this.symm
  · intro h
    funext e
    have := h (Sym2.map σ.symm e)
    simp only [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id', id] at this
    exact this.symm

theorem fixed_const {n : ℕ} (σ : Equiv.Perm (Fin n)) (m : Multiplicity n) (h : act σ m = m)
    (e x : Edge n) (hx : x ∈ orbE σ e) : m x = m e := by
  rw [act_eq_self_iff] at h
  obtain ⟨k, rfl⟩ := (mem_orbE σ e x).mp hx
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih ((mem_orbE σ e _).mpr ⟨k, rfl⟩), pow_succ', Equiv.Perm.coe_mul,
      ← Sym2.map_map]
    exact h _

theorem sum_edges_split {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Edge n → ℕ) :
    ∑ e, f e = ∑ A : edgeCycles σ, ∑ e ∈ A.1, f e := by
  classical
  rw [Finset.sum_coe_sort (edgeCycles σ) (fun A => ∑ e ∈ A, f e)]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := edgeCycles σ) (g := orbE σ)
    (fun e _ => by rw [edgeCycles_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ e))]
  apply Finset.sum_congr rfl
  intro A hA
  rw [edgeCycles_eq, Finset.mem_image] at hA
  obtain ⟨e0, _, rfl⟩ := hA
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx; rw [← hx]; exact self_mem_orbE σ x
  · intro hx; exact orbE_eq_of_mem σ hx

def toF5 (k : ℕ) : Fin 5 := ⟨k % 5, Nat.mod_lt _ (by norm_num)⟩

theorem fixedCount_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) : fixedCount σ = (fixSet σ).card := by
  classical
  set EC := edgeCycles σ with hEC
  let d : EC → Fin n → ℕ := fun A v => ∑ e ∈ A.1, incidence v e
  have hpoly : fixedCount σ = ((Fintype.piFinset fun _ : EC => Finset.range 5).filter
      (fun x : EC → ℕ => ∀ v, ∑ A, x A * d A v = 4)).card := by
    unfold fixedCount
    rw [← Finset.prod_coe_sort]
    unfold cyclePolynomial
    rw [Finset.prod_univ_sum]
    simp_rw [← MvPolynomial.monomial_sum_one]
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    apply propext
    rw [eq_comm, DFunLike.ext_iff]
    apply forall_congr'
    intro v
    simp [Finsupp.finsetSum_apply, d]
    exact eq_comm
  rw [hpoly]
  have hdeg : ∀ (m : Multiplicity n) v,
      degree m v = ∑ A : EC, ∑ e ∈ A.1, (m e : ℕ) * incidence v e :=
    fun m v => sum_edges_split σ _
  have hEmem : ∀ e, orbE σ e ∈ EC := fun e => by
    rw [hEC, edgeCycles_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ e)
  have hAmem : ∀ A : EC, ∀ e ∈ A.1, orbE σ e = A.1 := by
    intro A e he
    have h2 : (A : Finset (Edge n)) ∈ Finset.univ.image (orbE σ) := A.2
    rw [Finset.mem_image] at h2
    obtain ⟨e0, _, h0⟩ := h2
    rw [← h0] at he ⊢; exact orbE_eq_of_mem σ he
  have hAne : ∀ A : EC, ∃ e, e ∈ A.1 := by
    intro A
    have h2 : (A : Finset (Edge n)) ∈ Finset.univ.image (orbE σ) := A.2
    rw [Finset.mem_image] at h2
    obtain ⟨e0, _, h0⟩ := h2
    exact ⟨e0, h0 ▸ self_mem_orbE σ e0⟩
  have hsup : ∀ (A : EC) (f : Edge n → ℕ) (c : ℕ), (∀ e ∈ A.1, f e = c) → A.1.sup f = c := by
    intro A f c hf
    obtain ⟨e0, he0⟩ := hAne A
    apply le_antisymm
    · exact Finset.sup_le (fun e he => (hf e he).le)
    · rw [← hf e0 he0]; exact Finset.le_sup he0
  let i : (EC → ℕ) → Multiplicity n := fun x e => toF5 (x ⟨orbE σ e, hEmem e⟩)
  let j : Multiplicity n → (EC → ℕ) := fun m A => A.1.sup (fun e => (m e : ℕ))
  have hiA : ∀ x (A : EC) e, e ∈ A.1 → i x e = toF5 (x A) := by
    intro x A e he
    have : (⟨orbE σ e, hEmem e⟩ : EC) = A := Subtype.ext (hAmem A e he)
    simp only [i, this]
  have hjA : ∀ m, act σ m = m → ∀ (A : EC) e, e ∈ A.1 → j m A = (m e : ℕ) := by
    intro m hm A e he
    apply hsup
    intro x hx
    rw [fixed_const σ m hm e x (by rw [hAmem A e he]; exact hx)]
  have hlt : ∀ k : ℕ, k < 5 → ((toF5 k : Fin 5) : ℕ) = k := fun k hk => by
    show k % 5 = k; exact Nat.mod_eq_of_lt hk
  apply Finset.card_nbij' i j
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset,
      Finset.mem_range] at hx
    simp only [fixSet, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨fun v => ?_, ?_⟩
    · rw [hdeg, ← hx.2 v]
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      rw [hiA x A e he, hlt _ (hx.1 A)]
    · rw [act_eq_self_iff]
      intro e
      simp only [i, orbE_map]
  · intro m hm
    simp only [fixSet, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hm
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun A => ?_, fun v => ?_⟩
    · obtain ⟨e0, he0⟩ := hAne A
      rw [hjA m hm.2 A e0 he0]; exact (m e0).2
    · rw [← hm.1 v, hdeg]
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      rw [hjA m hm.2 A e he]
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset,
      Finset.mem_range] at hx
    funext A
    apply hsup
    intro e he
    rw [hiA x A e he, hlt _ (hx.1 A)]
  · intro m hm
    simp only [fixSet, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hm
    funext e
    show toF5 (j m ⟨orbE σ e, hEmem e⟩) = m e
    rw [hjA m hm.2 ⟨orbE σ e, hEmem e⟩ e (self_mem_orbE σ e)]
    exact Fin.ext (Nat.mod_eq_of_lt (m e).2)


/-! ## General multigraphs -/

abbrev Gr (α : Type) := Sym2 α → Fin 5

def Adj {α : Type} (g : Gr α) (i j : α) : Prop := i ≠ j ∧ 0 < (g s(i, j) : ℕ)

def Reach {α : Type} (g : Gr α) : α → α → Prop := Relation.ReflTransGen (Adj g)

def Conn {α : Type} (g : Gr α) : Prop := ∀ u v, Reach g u v

def GIso {α β : Type} (g : Gr α) (h : Gr β) : Prop := ∃ e : α ≃ β, ∀ x, h (Sym2.map e x) = g x

def tr {α β : Type} (e : α ≃ β) (g : Gr α) : Gr β := fun x => g (Sym2.map e.symm x)

def restrictP {α : Type} (g : Gr α) (p : α → Prop) : Gr {x // p x} :=
  fun x => g (Sym2.map Subtype.val x)

theorem adj_symm {α : Type} {g : Gr α} {i j : α} (h : Adj g i j) : Adj g j i :=
  ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩

theorem reach_symm {α : Type} {g : Gr α} {i j : α} (h : Reach g i j) : Reach g j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hyz ih => exact Relation.ReflTransGen.head (adj_symm hyz) ih

theorem reach_trans {α : Type} {g : Gr α} {i j k : α} (h : Reach g i j) (h' : Reach g j k) :
    Reach g i k := Relation.ReflTransGen.trans h h'

theorem reach_lift {α β : Type} {g : Gr α} {h : Gr β} (f : α → β)
    (hf : ∀ a a', Adj g a a' → Adj h (f a) (f a')) {a a' : α} (r : Reach g a a') :
    Reach h (f a) (f a') := by
  induction r with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hyz ih => exact ih.tail (hf _ _ hyz)

theorem reach_cover {α β : Type} {g : Gr α} {h : Gr β} (f : α → β)
    (hf : ∀ a y, Adj h (f a) y → ∃ a', y = f a' ∧ Adj g a a') {a : α} {z : β}
    (r : Reach h (f a) z) : ∃ a', z = f a' ∧ Reach g a a' := by
  induction r with
  | refl => exact ⟨a, rfl, Relation.ReflTransGen.refl⟩
  | tail _ hyz ih =>
    obtain ⟨a', rfl, ha'⟩ := ih
    obtain ⟨a'', rfl, h2⟩ := hf a' _ hyz
    exact ⟨a'', rfl, ha'.tail h2⟩

theorem giso_refl {α : Type} (g : Gr α) : GIso g g :=
  ⟨Equiv.refl _, fun x => by simp⟩

theorem giso_symm {α β : Type} {g : Gr α} {h : Gr β} (H : GIso g h) : GIso h g := by
  obtain ⟨e, he⟩ := H
  refine ⟨e.symm, fun y => ?_⟩
  rw [← he]; simp [Sym2.map_map]

theorem giso_trans {α β γ : Type} {g : Gr α} {h : Gr β} {k : Gr γ} (H : GIso g h)
    (H' : GIso h k) : GIso g k := by
  obtain ⟨e, he⟩ := H
  obtain ⟨e', he'⟩ := H'
  refine ⟨e.trans e', fun x => ?_⟩
  rw [← he, ← he', Sym2.map_map]; rfl

theorem giso_tr {α β : Type} (e : α ≃ β) (g : Gr α) : GIso g (tr e g) :=
  ⟨e, fun x => by simp [tr, Sym2.map_map]⟩

theorem adj_iso {α β : Type} {g : Gr α} {h : Gr β} {e : α ≃ β} (he : ∀ x, h (Sym2.map e x) = g x)
    (a a' : α) : Adj h (e a) (e a') ↔ Adj g a a' := by
  unfold Adj
  rw [← he s(a, a'), Sym2.map_mk, e.injective.ne_iff]

theorem reach_iso {α β : Type} {g : Gr α} {h : Gr β} {e : α ≃ β}
    (he : ∀ x, h (Sym2.map e x) = g x) (a a' : α) : Reach h (e a) (e a') ↔ Reach g a a' := by
  constructor
  · intro r
    have he' : ∀ y, g (Sym2.map e.symm y) = h y := fun y => by
      rw [← he]; simp [Sym2.map_map]
    have := reach_lift (g := h) (h := g) e.symm (fun b b' hb => by
      rw [← adj_iso he]; simpa using hb) r
    simpa using this
  · exact reach_lift e (fun b b' hb => (adj_iso he b b').mpr hb)

theorem conn_iso {α β : Type} {g : Gr α} {h : Gr β} (H : GIso g h) (hc : Conn g) : Conn h := by
  obtain ⟨e, he⟩ := H
  intro u v
  have := (reach_iso he (e.symm u) (e.symm v)).mpr (hc _ _)
  simpa using this

/-- restriction along an injective edge-preserving map -/
theorem restrict_emb {α β : Type} {g : Gr α} {h : Gr β} (f : α → β) (finj : Function.Injective f)
    (hf : ∀ x, h (Sym2.map f x) = g x) (p : α → Prop) (q : β → Prop)
    (hpq : ∀ a, p a ↔ q (f a)) (hq : ∀ b, q b → ∃ a, f a = b) :
    GIso (restrictP g p) (restrictP h q) := by
  let E : {a // p a} → {b // q b} := fun a => ⟨f a.1, (hpq a.1).mp a.2⟩
  have hbij : Function.Bijective E := by
    constructor
    · intro a a' haa
      exact Subtype.ext (finj (congrArg Subtype.val haa))
    · intro b
      obtain ⟨a, ha⟩ := hq b.1 b.2
      exact ⟨⟨a, (hpq a).mpr (ha ▸ b.2)⟩, Subtype.ext ha⟩
  refine ⟨Equiv.ofBijective E hbij, fun x => ?_⟩
  unfold restrictP
  rw [Sym2.map_map, ← hf, Sym2.map_map]
  rfl

theorem restrict_univ {α : Type} (g : Gr α) (p : α → Prop) (hp : ∀ a, p a) :
    GIso (restrictP g p) g :=
  ⟨Equiv.subtypeUnivEquiv hp, fun _ => rfl⟩

/-! ## classes -/

abbrev Cls := Σ k : ℕ, Finset (Multiplicity k)

noncomputable def cls {α : Type} [Finite α] (g : Gr α) : Cls :=
  ⟨Nat.card α, orb (tr (Finite.equivFin α) g)⟩

theorem orb_eq_iff_giso {k : ℕ} (t t' : Multiplicity k) : orb t = orb t' ↔ GIso t t' := by
  rw [orb_eq_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨σ, fun x => by simp [act, Sym2.map_map]⟩
  · rintro ⟨e, he⟩
    refine ⟨e, funext fun y => ?_⟩
    simp only [act]
    rw [← he]; simp [Sym2.map_map]

theorem cls_mk_eq_iff {k k' : ℕ} (t : Multiplicity k) (t' : Multiplicity k') :
    (⟨k, orb t⟩ : Cls) = ⟨k', orb t'⟩ ↔ GIso t t' := by
  constructor
  · intro h
    obtain ⟨hk, hh⟩ := Sigma.mk.inj_iff.mp h
    subst hk
    exact (orb_eq_iff_giso t t').mp (eq_of_heq hh)
  · intro h
    have hk : k = k' := by
      obtain ⟨e, _⟩ := h
      simpa using Fintype.card_congr e
    subst hk
    rw [(orb_eq_iff_giso t t').mpr h]

theorem cls_eq_iff {α β : Type} [Finite α] [Finite β] (g : Gr α) (h : Gr β) :
    cls g = cls h ↔ GIso g h := by
  unfold cls
  rw [cls_mk_eq_iff]
  constructor
  · intro H
    exact giso_trans (giso_tr _ g) (giso_trans H (giso_symm (giso_tr _ h)))
  · intro H
    exact giso_trans (giso_symm (giso_tr _ g)) (giso_trans H (giso_tr _ h))

theorem cls_fin {k : ℕ} (t : Multiplicity k) : cls t = ⟨k, orb t⟩ := by
  unfold cls
  rw [cls_mk_eq_iff]
  exact giso_symm (giso_tr _ t)

theorem cls_fst {α : Type} [Finite α] (g : Gr α) : (cls g).1 = Nat.card α := rfl


/-! ## components -/

noncomputable def comp {α : Type} [Fintype α] (g : Gr α) (v : α) : Finset α := by
  classical
  exact Finset.univ.filter (Reach g v)

theorem mem_comp {α : Type} [Fintype α] (g : Gr α) (v w : α) : w ∈ comp g v ↔ Reach g v w := by
  classical
  unfold comp; simp

noncomputable def V {α : Type} [Fintype α] (g : Gr α) : Multiset Cls :=
  (Finset.univ : Finset α).val.map (fun v => cls (restrictP g (· ∈ comp g v)))

theorem V_iso {α β : Type} [Fintype α] [Fintype β] {g : Gr α} {h : Gr β} (H : GIso g h) :
    V g = V h := by
  obtain ⟨e, he⟩ := H
  unfold V
  rw [← Finset.map_univ_equiv e, Finset.map_val, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro v _
  simp only [Function.comp, Equiv.coe_toEmbedding]
  rw [cls_eq_iff]
  apply restrict_emb e e.injective he
  · intro a
    rw [mem_comp, mem_comp, reach_iso he]
  · intro b _; exact ⟨e.symm b, by simp⟩

noncomputable def gsum {α β : Type} (g : Gr α) (h : Gr β) : Gr (α ⊕ β) :=
  Sym2.lift ⟨fun p q => match p, q with
    | Sum.inl a, Sum.inl a' => g s(a, a')
    | Sum.inr b, Sum.inr b' => h s(b, b')
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr _, Sum.inl _ => 0, by
      intro p q
      cases p <;> cases q <;> simp [Sym2.eq_swap]⟩

section gsum
variable {α β : Type} (g : Gr α) (h : Gr β)

@[simp] theorem gsum_ll (a a' : α) : gsum g h s(Sum.inl a, Sum.inl a') = g s(a, a') := rfl
@[simp] theorem gsum_rr (b b' : β) : gsum g h s(Sum.inr b, Sum.inr b') = h s(b, b') := rfl
@[simp] theorem gsum_lr (a : α) (b : β) : gsum g h s(Sum.inl a, Sum.inr b) = 0 := rfl
@[simp] theorem gsum_rl (a : α) (b : β) : gsum g h s(Sum.inr b, Sum.inl a) = 0 := rfl

theorem gsum_map_inl (x : Sym2 α) : gsum g h (Sym2.map Sum.inl x) = g x := by
  induction x using Sym2.ind; simp
theorem gsum_map_inr (x : Sym2 β) : gsum g h (Sym2.map Sum.inr x) = h x := by
  induction x using Sym2.ind; simp

theorem adj_gsum_inl (a : α) (y : α ⊕ β) (hy : Adj (gsum g h) (Sum.inl a) y) :
    ∃ a', y = Sum.inl a' ∧ Adj g a a' := by
  cases y with
  | inl a' => exact ⟨a', rfl, ⟨fun hh => hy.1 (by rw [hh]), hy.2⟩⟩
  | inr b => exact absurd hy.2 (by simp)

theorem adj_gsum_inr (b : β) (y : α ⊕ β) (hy : Adj (gsum g h) (Sum.inr b) y) :
    ∃ b', y = Sum.inr b' ∧ Adj h b b' := by
  cases y with
  | inl a => exact absurd hy.2 (by simp)
  | inr b' => exact ⟨b', rfl, ⟨fun hh => hy.1 (by rw [hh]), hy.2⟩⟩

end gsum

theorem gsum_congr {α β α' β' : Type} {g : Gr α} {h : Gr β} {g' : Gr α'} {h' : Gr β'}
    (H1 : GIso g g') (H2 : GIso h h') : GIso (gsum g h) (gsum g' h') := by
  obtain ⟨e1, he1⟩ := H1
  obtain ⟨e2, he2⟩ := H2
  refine ⟨e1.sumCongr e2, fun x => ?_⟩
  induction x using Sym2.ind with
  | h p q =>
    rcases p with a | b <;> rcases q with a' | b'
    · simpa [Sym2.map_mk] using he1 s(a, a')
    · simp [Sym2.map_mk]
    · simp [Sym2.map_mk]
    · simpa [Sym2.map_mk] using he2 s(b, b')

theorem decomp {α : Type} (g : Gr α) (p : α → Prop) [DecidablePred p]
    (hp : ∀ i j, Adj g i j → p i → p j) :
    GIso (gsum (restrictP g p) (restrictP g (fun x => ¬ p x))) g := by
  refine ⟨Equiv.sumCompl p, fun x => ?_⟩
  have hz : ∀ (a : {x // p x}) (b : {x // ¬ p x}), g s(a.1, b.1) = 0 := by
    intro a b
    by_contra hne
    have hadj : Adj g a.1 b.1 := ⟨fun hh => b.2 (hh ▸ a.2), by
      rcases Nat.eq_zero_or_pos (g s(a.1, b.1) : ℕ) with h0 | h0
      · exact absurd (Fin.ext h0) hne
      · exact h0⟩
    exact b.2 (hp _ _ hadj a.2)
  induction x using Sym2.ind with
  | h p q =>
    cases p <;> cases q <;> simp [Sym2.map_mk, restrictP]
    · exact hz _ _
    · rw [Sym2.eq_swap]; exact hz _ _

theorem V_gsum {α β : Type} [Fintype α] [Fintype β] (g : Gr α) (h : Gr β) :
    V (gsum g h) = V g + V h := by
  unfold V
  rw [← Finset.univ_disjSum_univ, Finset.val_disjSum]
  unfold Multiset.disjSum
  rw [Multiset.map_add, Multiset.map_map, Multiset.map_map]
  congr 1
  · apply Multiset.map_congr rfl
    intro a _
    simp only [Function.comp]
    rw [cls_eq_iff]
    apply giso_symm
    apply restrict_emb Sum.inl Sum.inl_injective (gsum_map_inl g h)
    · intro a'
      rw [mem_comp, mem_comp]
      constructor
      · exact reach_lift Sum.inl (fun x y hxy => ⟨fun hh => hxy.1 (Sum.inl_injective hh), hxy.2⟩)
      · intro r
        obtain ⟨a'', ha'', r'⟩ := reach_cover Sum.inl (adj_gsum_inl g h) r
        rw [Sum.inl_injective ha'']; exact r'
    · intro b hb
      rw [mem_comp] at hb
      obtain ⟨a'', ha'', _⟩ := reach_cover Sum.inl (adj_gsum_inl g h) hb
      exact ⟨a'', ha''.symm⟩
  · apply Multiset.map_congr rfl
    intro a _
    simp only [Function.comp]
    rw [cls_eq_iff]
    apply giso_symm
    apply restrict_emb Sum.inr Sum.inr_injective (gsum_map_inr g h)
    · intro a'
      rw [mem_comp, mem_comp]
      constructor
      · exact reach_lift Sum.inr (fun x y hxy => ⟨fun hh => hxy.1 (Sum.inr_injective hh), hxy.2⟩)
      · intro r
        obtain ⟨a'', ha'', r'⟩ := reach_cover Sum.inr (adj_gsum_inr g h) r
        rw [Sum.inr_injective ha'']; exact r'
    · intro b hb
      rw [mem_comp] at hb
      obtain ⟨a'', ha'', _⟩ := reach_cover Sum.inr (adj_gsum_inr g h) hb
      exact ⟨a'', ha''.symm⟩

theorem V_conn {α : Type} [Fintype α] (g : Gr α) (hc : Conn g) :
    V g = Multiset.replicate (Nat.card α) (cls g) := by
  apply Multiset.eq_replicate.mpr
  constructor
  · simp [V, Nat.card_eq_fintype_card]
  · intro c hc'
    simp only [V, Multiset.mem_map] at hc'
    obtain ⟨v, _, rfl⟩ := hc'
    rw [cls_eq_iff]
    exact restrict_univ g _ (fun a => (mem_comp g v a).mpr (hc v a))

theorem V_empty {α : Type} [Fintype α] [IsEmpty α] (g : Gr α) : V g = 0 := by
  simp [V]

theorem card_V {α : Type} [Fintype α] (g : Gr α) : Multiset.card (V g) = Fintype.card α := by
  simp [V]

/-- the component of `v` is closed -/
theorem comp_closed {α : Type} [Fintype α] (g : Gr α) (v : α) :
    ∀ i j, Adj g i j → i ∈ comp g v → j ∈ comp g v := by
  intro i j hij hi
  rw [mem_comp] at hi ⊢
  exact hi.tail hij

theorem conn_comp {α : Type} [Fintype α] (g : Gr α) (v : α) :
    Conn (restrictP g (· ∈ comp g v)) := by
  intro a b
  have ha := (mem_comp g v a.1).mp a.2
  have hb := (mem_comp g v b.1).mp b.2
  have hab : Reach g a.1 b.1 := reach_trans (reach_symm ha) hb
  obtain ⟨b', hb', r⟩ := reach_cover (h := g) (g := restrictP g (· ∈ comp g v)) Subtype.val
    (fun a y hy => ⟨⟨y, comp_closed g v _ _ hy a.2⟩, rfl,
      ⟨fun hh => hy.1 (congrArg Subtype.val hh), hy.2⟩⟩) hab
  rw [Subtype.ext hb']; exact r


/-! ## regularity -/

def RegA {α : Type} [Fintype α] (g : Gr α) : Prop :=
  ∀ v, (g s(v, v) : ℕ) + ∑ w, (g s(v, w) : ℕ) = 4

theorem regular_iff {n : ℕ} (m : Multiplicity n) : Regular m ↔ RegA m := by
  unfold Regular RegA; simp only [degree_eq]

theorem regA_iso {α β : Type} [Fintype α] [Fintype β] {g : Gr α} {h : Gr β} (H : GIso g h)
    (hg : RegA g) : RegA h := by
  obtain ⟨e, he⟩ := H
  intro v
  obtain ⟨u, rfl⟩ := e.surjective v
  rw [← Equiv.sum_comp e (fun w => (h s(e u, w) : ℕ))]
  have : ∀ w, h s(e u, e w) = g s(u, w) := fun w => by rw [← he, Sym2.map_mk]
  simp only [this]; exact hg u

theorem regA_gsum {α β : Type} [Fintype α] [Fintype β] (g : Gr α) (h : Gr β) :
    RegA (gsum g h) ↔ RegA g ∧ RegA h := by
  unfold RegA
  rw [Sum.forall]
  simp [Fintype.sum_sum_type]

theorem card_comp_pos {α : Type} [Fintype α] (g : Gr α) (v : α) :
    Nat.card {x // x ∈ comp g v} ≠ 0 :=
  Nat.card_ne_zero.mpr ⟨⟨⟨v, (mem_comp g v v).mpr Relation.ReflTransGen.refl⟩⟩, inferInstance⟩

theorem V_split {α : Type} [Fintype α] [DecidableEq α] (g : Gr α) (v : α) :
    V g = Multiset.replicate (Nat.card {x // x ∈ comp g v}) (cls (restrictP g (· ∈ comp g v)))
      + V (restrictP g (fun x => ¬ x ∈ comp g v)) := by
  rw [← V_iso (decomp g (· ∈ comp g v) (comp_closed g v)), V_gsum, V_conn _ (conn_comp g v)]

theorem card_rest_lt {α : Type} [Fintype α] [DecidableEq α] (g : Gr α) (v : α) :
    Fintype.card {x // ¬ x ∈ comp g v} < Fintype.card α :=
  Fintype.card_subtype_lt (x := v) (by
    simp only [not_not]; exact (mem_comp g v v).mpr Relation.ReflTransGen.refl)

theorem V_inj_aux (k : ℕ) : ∀ (α β : Type) [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (g : Gr α) (h : Gr β), Fintype.card α = k → V g = V h → GIso g h := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro α β _ _ _ _ g h hk hV
  by_cases hα : IsEmpty α
  · have hβ : IsEmpty β := by
      have := card_V h
      rw [← hV, V_empty, Multiset.card_zero] at this
      exact Fintype.card_eq_zero_iff.mp this.symm
    refine ⟨Equiv.equivOfIsEmpty α β, fun x => ?_⟩
    induction x using Sym2.ind with | h a _ => exact isEmptyElim a
  · obtain ⟨v⟩ := not_isEmpty_iff.mp hα
    have hsplit := V_split g v
    have hmem : cls (restrictP g (· ∈ comp g v)) ∈ V h := by
      rw [← hV, hsplit]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨card_comp_pos g v, rfl⟩))
    simp only [V, Multiset.mem_map] at hmem
    obtain ⟨w, _, hw⟩ := hmem
    have hsplit' := V_split h w
    have hcard : Nat.card {x // x ∈ comp h w} = Nat.card {x // x ∈ comp g v} :=
      congrArg Sigma.fst hw
    rw [hw, hcard] at hsplit'
    rw [hsplit, hsplit'] at hV
    have hrest := add_left_cancel hV
    have hlt : Fintype.card {x // ¬ x ∈ comp g v} < k := hk ▸ card_rest_lt g v
    have I1 := ih _ hlt _ _ (restrictP g _) (restrictP h _) rfl hrest
    have I2 : GIso (restrictP g (· ∈ comp g v)) (restrictP h (· ∈ comp h w)) :=
      (cls_eq_iff _ _).mp hw.symm
    exact giso_trans (giso_symm (decomp g _ (comp_closed g v)))
      (giso_trans (gsum_congr I2 I1) (decomp h _ (comp_closed h w)))

def ValidC (c : Cls) : Prop :=
  ∃ (j : ℕ) (m : Multiplicity j), 1 ≤ j ∧ RegA m ∧ Conn m ∧ c = ⟨j, orb m⟩

def weighted (s : Multiset Cls) : Multiset Cls := s.bind (fun c => Multiset.replicate c.1 c)

theorem exists_decomp_aux (k : ℕ) : ∀ (α : Type) [Fintype α] [DecidableEq α] (g : Gr α),
    Fintype.card α = k → RegA g → ∃ s : Multiset Cls, (∀ c ∈ s, ValidC c) ∧ weighted s = V g := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro α _ _ g hk hg
  by_cases hα : IsEmpty α
  · exact ⟨0, by simp, by simp [weighted, V_empty]⟩
  · obtain ⟨v⟩ := not_isEmpty_iff.mp hα
    have hD := decomp g (· ∈ comp g v) (comp_closed g v)
    have hreg := (regA_gsum _ _).mp (regA_iso (giso_symm hD) hg)
    have hlt : Fintype.card {x // ¬ x ∈ comp g v} < k := hk ▸ card_rest_lt g v
    obtain ⟨s, hs, hsV⟩ := ih _ hlt _ (restrictP g (fun x => ¬ x ∈ comp g v)) rfl hreg.2
    refine ⟨cls (restrictP g (· ∈ comp g v)) ::ₘ s, ?_, ?_⟩
    · intro c hc
      rcases Multiset.mem_cons.mp hc with rfl | hc
      · exact ⟨_, tr (Finite.equivFin _) (restrictP g (· ∈ comp g v)),
          Nat.one_le_iff_ne_zero.mpr (card_comp_pos g v), regA_iso (giso_tr _ _) hreg.1,
          conn_iso (giso_tr _ _) (conn_comp g v), rfl⟩
      · exact hs c hc
    · rw [V_split g v, ← hsV]
      simp only [weighted, Multiset.cons_bind]
      rfl

theorem exists_graph (s : Multiset Cls) (hs : ∀ c ∈ s, ValidC c) :
    ∃ G : Multiplicity (s.map Sigma.fst).sum, RegA G ∧ V G = weighted s := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun v => absurd v.2 (by simp), ?_⟩
    apply Multiset.card_eq_zero.mp
    rw [card_V]; exact Fintype.card_eq_zero_iff.mpr ⟨fun v => absurd v.2 (by simp)⟩
  | cons c s ih =>
    obtain ⟨G, hG, hGV⟩ := ih (fun c' hc' => hs c' (Multiset.mem_cons_of_mem hc'))
    obtain ⟨j, m, _, hm, hmc, rfl⟩ := hs c (Multiset.mem_cons_self _ _)
    have hsum : ((⟨j, orb m⟩ ::ₘ s).map Sigma.fst).sum = j + (s.map Sigma.fst).sum := by simp
    let e : Fin j ⊕ Fin (s.map Sigma.fst).sum ≃ Fin ((⟨j, orb m⟩ ::ₘ s).map Sigma.fst).sum :=
      finSumFinEquiv.trans (finCongr hsum.symm)
    refine ⟨tr e (gsum m G), regA_iso (giso_tr _ _) ((regA_gsum _ _).mpr ⟨hm, hG⟩), ?_⟩
    rw [← V_iso (giso_tr e _), V_gsum, hGV, V_conn _ hmc, cls_fin]
    simp [weighted, Multiset.cons_bind]

theorem count_weighted (s : Multiset Cls) (c : Cls) :
    (weighted s).count c = c.1 * s.count c := by
  induction s using Multiset.induction_on with
  | empty => simp [weighted]
  | cons b s ih =>
    have : weighted (b ::ₘ s) = Multiset.replicate b.1 b + weighted s := by
      simp [weighted, Multiset.cons_bind]
    rw [this, Multiset.count_add, ih, Multiset.count_replicate, Multiset.count_cons]
    by_cases hb : b = c
    · subst hb; simp; ring
    · simp [hb, Ne.symm hb]

theorem weighted_inj {s s' : Multiset Cls} (hs : ∀ c ∈ s, 1 ≤ c.1) (hs' : ∀ c ∈ s', 1 ≤ c.1)
    (h : weighted s = weighted s') : s = s' := by
  rw [Multiset.ext]
  intro c
  have := congrArg (Multiset.count c) h
  rw [count_weighted, count_weighted] at this
  by_cases hc : c.1 = 0
  · rw [Multiset.count_eq_zero.mpr (fun hm => by have := hs c hm; omega),
      Multiset.count_eq_zero.mpr (fun hm => by have := hs' c hm; omega)]
  · exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hc) this


/-! ## multiset splitting by weight -/

section msplit
variable {γ : Type} [DecidableEq γ] (w : γ → ℕ)

theorem sum_filter_eq (n : ℕ) (s : Multiset γ) (hs : ∀ x ∈ s, 1 ≤ w x ∧ w x ≤ n) :
    ∑ i : Fin n, s.filter (fun x => w x = i.1 + 1) = s := by
  ext a
  rw [Multiset.count_sum']
  simp only [Multiset.count_filter]
  by_cases ha : a ∈ s
  · have hb := hs a ha
    let i0 : Fin n := ⟨w a - 1, by omega⟩
    have hiff : ∀ i : Fin n, (w a = i.1 + 1) ↔ i0 = i := by
      intro i; simp only [i0, Fin.ext_iff]; omega
    simp only [hiff]
    rw [Finset.sum_ite_eq]; simp
  · rw [Multiset.count_eq_zero.mpr ha]; simp

theorem filter_sum_eq (n : ℕ) (p : Fin n → Multiset γ) (hp : ∀ i, ∀ x ∈ p i, w x = i.1 + 1)
    (k : Fin n) : (∑ i, p i).filter (fun x => w x = k.1 + 1) = p k := by
  ext a
  rw [Multiset.count_filter, Multiset.count_sum']
  split_ifs with h
  · rw [Finset.sum_eq_single k]
    · intro i _ hik
      apply Multiset.count_eq_zero.mpr
      intro ha
      have := hp i a ha
      apply hik; ext; omega
    · simp
  · symm
    apply Multiset.count_eq_zero.mpr
    intro ha
    exact h (hp k a ha)

omit [DecidableEq γ] in
theorem weight_sum (n : ℕ) (p : Fin n → Multiset γ) (hp : ∀ i, ∀ x ∈ p i, w x = i.1 + 1) :
    ((∑ i, p i).map w).sum = ∑ i : Fin n, (i.1 + 1) * Multiset.card (p i) := by
  have h1 := map_sum (Multiset.mapAddMonoidHom w) p Finset.univ
  simp only [Multiset.mapAddMonoidHom_apply] at h1
  have h2 := map_sum Multiset.sumAddMonoidHom (fun i => (p i).map w) Finset.univ
  simp only [Multiset.coe_sumAddMonoidHom] at h2
  rw [h1, h2]
  apply Finset.sum_congr rfl
  intro i _
  rw [Multiset.map_congr rfl (hp i), Multiset.map_const', Multiset.sum_replicate, smul_eq_mul,
    mul_comm]

end msplit


/-! ## connected classes and the generating function -/

noncomputable def Cj (j : ℕ) : Finset (Finset (Multiplicity j)) := by
  classical
  exact ((Finset.univ : Finset (Multiplicity j)).filter
    (fun m => (∀ v, degree m v = 4) ∧ IsConnected m)).image orb

theorem connectedCount_eq (j : ℕ) : connectedCount j = (Cj j).card := rfl

noncomputable def Tj (j : ℕ) : Finset Cls := (Cj j).map ⟨Sigma.mk j, sigma_mk_injective⟩

theorem card_Tj (j : ℕ) : (Tj j).card = connectedCount j := by
  simp [Tj, connectedCount_eq]

theorem mem_Tj (j : ℕ) (c : Cls) :
    c ∈ Tj j ↔ ∃ m : Multiplicity j, RegA m ∧ Conn m ∧ c = ⟨j, orb m⟩ := by
  classical
  simp only [Tj, Cj, Finset.mem_map, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨O, ⟨m, ⟨hm, hc⟩, rfl⟩, rfl⟩
    exact ⟨m, (regular_iff m).mp hm, hc, rfl⟩
  · rintro ⟨m, hm, hc, rfl⟩
    exact ⟨orb m, ⟨m, ⟨(regular_iff m).mpr hm, hc⟩, rfl⟩, rfl⟩

theorem fst_of_mem_Tj {j : ℕ} {c : Cls} (h : c ∈ Tj j) : c.1 = j := by
  obtain ⟨m, _, _, rfl⟩ := (mem_Tj j c).mp h; rfl

theorem validC_iff (c : Cls) : ValidC c ↔ 1 ≤ c.1 ∧ c ∈ Tj c.1 := by
  constructor
  · rintro ⟨j, m, hj, hm, hc, rfl⟩
    exact ⟨hj, (mem_Tj _ _).mpr ⟨m, hm, hc, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨m, hm, hc, he⟩ := (mem_Tj _ _).mp h2
    exact ⟨c.1, m, h1, hm, hc, he⟩

noncomputable def Vs (j i : ℕ) : Finset (Multiset Cls) := by
  classical
  exact (Finset.univ : Finset (Sym (Tj j) i)).image
    (fun t : Sym (Tj j) i => t.1.map Subtype.val)

theorem mem_Vs (j i : ℕ) (u : Multiset Cls) :
    u ∈ Vs j i ↔ Multiset.card u = i ∧ ∀ x ∈ u, x ∈ Tj j := by
  classical
  simp only [Vs, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨by simp, fun x hx => ?_⟩
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
    exact y.2
  · rintro ⟨hc, hx⟩
    refine ⟨⟨u.attach.map (fun x => ⟨x.1, hx x.1 x.2⟩), by simp [hc]⟩, ?_⟩
    simp only [Multiset.map_map, Function.comp_def]
    exact Multiset.attach_map_val u

theorem card_Vs (j i : ℕ) : (Vs j i).card = Nat.multichoose (connectedCount j) i := by
  classical
  unfold Vs
  rw [Finset.card_image_of_injective, Finset.card_univ, Sym.card_sym_eq_multichoose,
    Fintype.card_coe, card_Tj]
  intro t t' h
  exact Subtype.ext (Multiset.map_injective Subtype.val_injective h)

noncomputable def U (n j : ℕ) : Finset (Multiset Cls) := by
  classical
  exact (Finset.range (n / j + 1)).biUnion (Vs j)

theorem mem_U (n j : ℕ) (u : Multiset Cls) :
    u ∈ U n j ↔ Multiset.card u ≤ n / j ∧ ∀ x ∈ u, x ∈ Tj j := by
  classical
  simp only [U, Finset.mem_biUnion, Finset.mem_range, mem_Vs]
  constructor
  · rintro ⟨i, hi, rfl, hx⟩; exact ⟨by omega, hx⟩
  · rintro ⟨hc, hx⟩; exact ⟨_, by omega, rfl, hx⟩

noncomputable def P (n : ℕ) : Finset (Fin n → Multiset Cls) := by
  classical
  exact (Fintype.piFinset (fun i : Fin n => U n (i.1 + 1))).filter
    (fun p => ∑ i, (i.1 + 1) * Multiset.card (p i) = n)

theorem mem_P (n : ℕ) (p : Fin n → Multiset Cls) :
    p ∈ P n ↔ (∀ i, p i ∈ U n (i.1 + 1)) ∧ ∑ i, (i.1 + 1) * Multiset.card (p i) = n := by
  classical
  simp [P]

theorem Q_eq (n j : ℕ) :
    ∑ i ∈ Finset.range (n / j + 1), Polynomial.monomial (i * j) ((connectedCount j).multichoose i)
      = ∑ u ∈ U n j, (Polynomial.X : Polynomial ℕ) ^ (j * Multiset.card u) := by
  classical
  unfold U
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_congr rfl (fun u hu => by rw [((mem_Vs j i u).mp hu).1]),
      Finset.sum_const, card_Vs, ← Polynomial.C_mul_X_pow_eq_monomial, nsmul_eq_mul,
      mul_comm j i]
    simp
  · intro i _ i' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu hu'
    exact hne (((mem_Vs j i u).mp hu).1.symm.trans ((mem_Vs j i' u).mp hu').1)

theorem GF1 (n : ℕ) :
    (∏ j ∈ Finset.Ico 1 (n + 1), ∑ i ∈ Finset.range (n / j + 1),
      Polynomial.monomial (i * j) ((connectedCount j).multichoose i)).coeff n = (P n).card := by
  classical
  simp_rw [Q_eq]
  rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel, Finset.prod_range]
  simp_rw [add_comm 1]
  rw [Finset.prod_univ_sum]
  simp_rw [Finset.prod_pow_eq_pow_sum]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  rw [Finset.sum_boole]
  unfold P
  simp only [Nat.cast_id]
  congr 1
  apply Finset.filter_congr
  intro p _
  exact eq_comm


/-! ## assembling the bijection -/

theorem card_image_congr {X Y Z : Type} [DecidableEq Y] [DecidableEq Z] (s : Finset X)
    (f : X → Y) (f' : X → Z) (h : ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ f' a = f' b) :
    (s.image f).card = (s.image f').card := by
  apply Finset.card_bij (fun y hy => f' (Finset.mem_image.mp hy).choose)
  · intro y hy; exact Finset.mem_image_of_mem _ (Finset.mem_image.mp hy).choose_spec.1
  · intro y1 hy1 y2 hy2 heq
    have s1 := (Finset.mem_image.mp hy1).choose_spec
    have s2 := (Finset.mem_image.mp hy2).choose_spec
    rw [← s1.2, ← s2.2]; exact (h _ s1.1 _ s2.1).mpr heq
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    refine ⟨f a, Finset.mem_image_of_mem _ ha, ?_⟩
    have s1 := (Finset.mem_image.mp (Finset.mem_image_of_mem f ha)).choose_spec
    exact (h _ s1.1 _ ha).mp s1.2

theorem exists_graph' (s : Multiset Cls) (hs : ∀ c ∈ s, ValidC c) (N : ℕ)
    (hN : (s.map Sigma.fst).sum = N) : ∃ G : Multiplicity N, RegA G ∧ V G = weighted s := by
  subst hN; exact exists_graph s hs

theorem partC1 (n : ℕ) : (Dset n).card = (P n).card := by
  classical
  have h1 : (Dset n).card =
      (((Finset.univ : Finset (Multiplicity n)).filter Regular).image V).card := by
    unfold Dset
    convert card_image_congr _ orb V _ using 2
    intro a _ b _
    rw [orb_eq_iff_giso]
    exact ⟨V_iso, V_inj_aux _ _ _ a b rfl⟩
  rw [h1]
  symm
  apply Finset.card_bij (fun p _ => weighted (∑ i, p i))
  · intro p hp
    rw [mem_P] at hp
    have hT : ∀ i, ∀ x ∈ p i, x ∈ Tj (i.1 + 1) := fun i x hx => ((mem_U _ _ _).mp (hp.1 i)).2 x hx
    have hw : ∀ i, ∀ x ∈ p i, x.1 = i.1 + 1 := fun i x hx => fst_of_mem_Tj (hT i x hx)
    have hvalid : ∀ c ∈ ∑ i, p i, ValidC c := by
      intro c hc
      obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hc
      rw [validC_iff, hw i c hi]
      exact ⟨by omega, hT i c hi⟩
    obtain ⟨G, hG, hGV⟩ := exists_graph' _ hvalid n (by rw [weight_sum _ n p hw]; exact hp.2)
    rw [Finset.mem_image]
    exact ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (regular_iff G).mpr hG⟩, hGV⟩
  · intro p hp p' hp' heq
    rw [mem_P] at hp hp'
    have hT : ∀ (q : Fin n → Multiset Cls), (∀ i, q i ∈ U n (i.1 + 1)) →
        ∀ i, ∀ x ∈ q i, x ∈ Tj (i.1 + 1) :=
      fun q hq i x hx => ((mem_U _ _ _).mp (hq i)).2 x hx
    have hw : ∀ (q : Fin n → Multiset Cls), (∀ i, q i ∈ U n (i.1 + 1)) →
        ∀ i, ∀ x ∈ q i, x.1 = i.1 + 1 :=
      fun q hq i x hx => fst_of_mem_Tj (hT q hq i x hx)
    have hpos : ∀ (q : Fin n → Multiset Cls), (∀ i, q i ∈ U n (i.1 + 1)) →
        ∀ c ∈ ∑ i, q i, 1 ≤ c.1 := by
      intro q hq c hc
      obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hc
      rw [hw q hq i c hi]; omega
    have hs := weighted_inj (hpos p hp.1) (hpos p' hp'.1) heq
    funext k
    rw [← filter_sum_eq Sigma.fst n p (hw p hp.1) k, ← filter_sum_eq Sigma.fst n p' (hw p' hp'.1) k,
      hs]
  · intro W hW
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hW
    have hG' : RegA G := (regular_iff G).mp (Finset.mem_filter.mp hG).2
    obtain ⟨s, hs, hsV⟩ := exists_decomp_aux _ (Fin n) G rfl hG'
    have hsum : (s.map Sigma.fst).sum = n := by
      have := congrArg Multiset.card hsV
      rw [card_V, Fintype.card_fin, weighted, Multiset.card_bind] at this
      simpa [Function.comp_def] using this
    have hb : ∀ x ∈ s, 1 ≤ x.1 ∧ x.1 ≤ n := by
      intro x hx
      refine ⟨((validC_iff x).mp (hs x hx)).1, ?_⟩
      rw [← hsum]
      exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hx)
    let p : Fin n → Multiset Cls := fun i => s.filter (fun x => x.1 = i.1 + 1)
    have hps : ∑ i, p i = s := sum_filter_eq Sigma.fst n s hb
    have hpw : ∀ i, ∀ x ∈ p i, x.1 = i.1 + 1 := fun i x hx => (Multiset.mem_filter.mp hx).2
    have hwt : ∑ i : Fin n, (i.1 + 1) * Multiset.card (p i) = n := by
      rw [← weight_sum Sigma.fst n p hpw, hps, hsum]
    refine ⟨p, ?_, ?_⟩
    · rw [mem_P]
      refine ⟨fun i => ?_, hwt⟩
      rw [mem_U]
      constructor
      · rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
        have := Finset.single_le_sum (f := fun i : Fin n => (i.1 + 1) * Multiset.card (p i))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        rw [hwt] at this
        exact this
      · intro x hx
        have hx' := Multiset.mem_filter.mp hx
        have := ((validC_iff x).mp (hs x hx'.1)).2
        rwa [hx'.2] at this
    · rw [hps, hsV]

theorem coeff_split (n : ℕ) (hn : 1 ≤ n) :
    (∏ j ∈ Finset.Ico 1 (n + 1), ∑ i ∈ Finset.range (n / j + 1),
      Polynomial.monomial (i * j) ((connectedCount j).multichoose i)).coeff n
    = connectedCount n + (smallerComponents connectedCount n).coeff n := by
  rw [Finset.prod_Ico_succ_top hn, Nat.div_self (by omega)]
  unfold smallerComponents
  set R := ∏ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.range (n / j + 1),
      Polynomial.monomial (i * j) ((connectedCount j).multichoose i)
  have hR0 : R.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_prod]
    apply Finset.prod_eq_one
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      rw [Polynomial.coeff_monomial, if_neg]
      intro h
      have := Nat.mul_eq_zero.mp h
      omega
    · intro h; simp at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, one_mul,
    Nat.multichoose_zero_right, Nat.multichoose_one_right, mul_add, Polynomial.coeff_add]
  have h2 : (R * Polynomial.monomial n (connectedCount n)).coeff n = connectedCount n := by
    have := Polynomial.coeff_mul_monomial R n 0 (connectedCount n)
    rw [zero_add, hR0, one_mul] at this
    exact this
  rw [h2]
  have h3 : (R * Polynomial.monomial 0 1).coeff n = R.coeff n := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_zero, mul_one, map_one, mul_one]
  rw [h3, add_comm]

end OMA.S_mo_413238.Aux

theorem OMA.solution : type_of% @OMA.S_mo_413238.main := by
  intro n hn
  rw [← OMA.S_mo_413238.Aux.coeff_split n hn, OMA.S_mo_413238.Aux.GF1,
    ← OMA.S_mo_413238.Aux.partC1]
  simp only [OMA.S_mo_413238.Aux.fixedCount_eq]
  rw [OMA.S_mo_413238.Aux.partA, mul_comm]
